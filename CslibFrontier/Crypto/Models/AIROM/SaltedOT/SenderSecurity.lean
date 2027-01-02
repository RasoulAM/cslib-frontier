/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Idealized Hidden-Preimage Salted OT RO-Masking Bounds in `BF-ROM` and `AI-ROM`

All bounds in this module concern the idealized hidden-preimage RO-masking game
`saltedOTHiddenPreimageExp` / `saltedOTHiddenPreimageGame` defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs`, NOT `saltedOTSenderRespond` in `AI-ROM`.
The multi-instance parallel hybrid bound lives in
`CslibFrontier.Crypto.Models.AIROM.SaltedOT.Multi`.

The proof reuses the slice-planting, two-sided `k`-indexed averaging, and balanced square-root
helpers from `CslibFrontier.Crypto.Models.AIROM.SaltedSlice` (`plantOracle`, `abs_plant_step_le`,
`sum_evalFlag_le`, `bfrom_slice_avg_diff_le`, `airom_sqrt_of_exp_le`), the presampling theorems
from `CslibFrontier.Crypto.Models.AIROM.Core` (`airom_to_bfrom_distinguish_exp_of_le`,
`airom_to_bfrom_distinguish_of_le`), `PMF.uniformOfFintype_update`, and
`PMF.uniformOfFintype_map_add_left`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedOTHiddenPreimage_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |K|) + 2 * (2 * T + min 1 T) / |K|` for the idealized hidden-preimage RO-masking
  game, valid for all `P, T, mLen : Nat` (evaluating to `0` when `P = 0` and `T = 0`).
* `Cslib.Crypto.AIROM.bfrom_saltedOTHiddenPreimage_le_linear`: linear corollary
  `P / (|Salt| * |K|) + 6 * T / |K|`.
* `Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le`,
  `Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le_linear`,
  `Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le_sqrt`: concrete `(S, T)`-`AI-ROM` bounds
  (general exponential form, linear form, and balanced square-root choice of `P`).
* `Cslib.Crypto.AIROM.negligible_airom_saltedOTHiddenPreimage`: asymptotic `AI-ROM` bound via
  `Filter.Eventually` (including eventually-bounded `hA`) and `negligible eventually`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Single-Instance BF-ROM Proof Helpers -/

section SingleProof

variable {Salt K State : Type} {mLen : ℕ}

private noncomputable def otStage2Real (side : Bool) (a : Salt) (s : K)
    (B : SaltedOTOnline Salt K State mLen) :
    SaltedOTChallenge K State mLen ⊕ Bool →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool
  | .inr guess => pure guess
  | .inl ch => do
    let padKeep ← ProbOracleComp.query (a, ch.secret, ch.choice)
    let padHide ← ProbOracleComp.query (a, s, !ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep padHide
    match ← B (.inr (a, ch.state, ct)) with
    | .inr guess => return guess
    | .inl _ => return false

private noncomputable def otStage2Blind [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) :
    SaltedOTChallenge K State mLen ⊕ Bool →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool
  | .inr guess => pure guess
  | .inl ch =>
    let padKeep := plantOracle a s H f (a, ch.secret, ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep (f (!ch.choice))
    B (.inr (a, ch.state, ct)) >>= fun resp => match resp with
      | .inr guess => pure guess
      | .inl _ => pure false

private noncomputable def otHitNext [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) (s : K) :
    SaltedOTChallenge K State mLen ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl ch =>
    let padKeep := plantOracle a s H f (a, ch.secret, ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep (f (!ch.choice))
    evalFlag H a s false (B (.inr (a, ch.state, ct))) fun _ => pure false

private theorem eval_saltedOTHiddenPreimageExp_eq_avg
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (side : Bool) (B : SaltedOTOnline Salt K State mLen)
    (H : SaltedOTDomain Salt K → BitString mLen) :
    ProbComp.eval ((saltedOTHiddenPreimageExp side B).run fun x => pure (H x)) =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun s =>
        ProbComp.eval ((B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)) := by
  simp only [saltedOTHiddenPreimageExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr guess => simp [otStage2Real, run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl ch =>
    simp only [otStage2Real, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rfl

private theorem bfrom_ot_game_eq
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (side : Bool) (B : SaltedOTOnline Salt K State mLen) :
    Pr[bfromGame O (saltedOTHiddenPreimageExp side) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H,
        (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)] := by
  simp only [bfromGame, evalAgainstOracle, eval_saltedOTHiddenPreimageExp_eq_avg,
    Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun H _ => by ring

private theorem abs_ot_plant_step_le [DecidableEq Salt] [DecidableEq K]
    (side : Bool) (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) (B : SaltedOTOnline Salt K State mLen) :
    |Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (plantOracle a s H f x)] -
      Pr[(B (.inl a) >>= otStage2Blind side a s H f B).run fun x => pure (H x)]| ≤
      Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)] := by
  refine abs_plant_step_le H f a s _ _ _ fun resp => ?_
  cases resp with
  | inr guess => simp [otStage2Real, otStage2Blind, otHitNext]
  | inl ch =>
    have hhide : plantOracle a s H f (a, s, !ch.choice) = f (!ch.choice) := by
      simp [plantOracle]
    have hreal :
        (otStage2Real side a s B (.inl ch)).run (fun x => pure (plantOracle a s H f x)) =
        (B (.inr (a, ch.state,
            saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
              ch.choice (plantOracle a s H f (a, ch.secret, ch.choice)) (f (!ch.choice)))) >>=
          fun r => match r with | .inr g => pure g | .inl _ => pure false).run
          (fun x => pure (plantOracle a s H f x)) := by
      simp [otStage2Real, run_bind, run_query, pure_bind, hhide]
    rw [hreal]
    exact abs_plant_step_le H f a s _ _ (fun _ => pure false) fun r => by
      cases r <;> simp

private theorem sum_otHitNext_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) {B : SaltedOTOnline Salt K State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (resp : SaltedOTChallenge K State mLen ⊕ Bool) :
    ∑ s : K, Pr[otHitNext side a H f B s resp] ≤ (T + min 1 T : ℕ) := by
  cases resp with
  | inr _ =>
    simp only [otHitNext, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, Finset.sum_const_zero]
    positivity
  | inl ch =>
    let ct₀ := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice (H (a, ch.secret, ch.choice)) (f (!ch.choice))
    let ct₁ := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice (f ch.choice) (f (!ch.choice))
    have hself_le_T :
        Pr[evalFlag H a ch.secret false (B (.inr (a, ch.state, ct₁))) fun _ => pure false] ≤
          (T : ℝ) :=
      (Finset.single_le_sum (f := fun s : K =>
        Pr[evalFlag H a s false (B (.inr (a, ch.state, ct₁))) fun _ => pure false])
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ch.secret)).trans <| by
        simpa using sum_evalFlag_le H a (hB (.inr (a, ch.state, ct₁)))
          (fun _ _ => pure false) (C := 0) (by simp)
    have hself : Pr[otHitNext side a H f B ch.secret (.inl ch)] ≤ ((min 1 T : ℕ) : ℝ) := by
      have h1 : Pr[otHitNext side a H f B ch.secret (.inl ch)] ≤ 1 :=
        Probability.PMF.toReal_apply_le_one _ _
      have heq : otHitNext side a H f B ch.secret (.inl ch) =
          evalFlag H a ch.secret false (B (.inr (a, ch.state, ct₁))) fun _ => pure false := by
        simp [otHitNext, plantOracle, ct₁]
      exact (le_min h1 (heq ▸ hself_le_T)).trans_eq (by simp [Nat.cast_min])
    have hrest : ∑ s ∈ Finset.univ.erase ch.secret,
        Pr[otHitNext side a H f B s (.inl ch)] ≤ (T : ℝ) := by
      have hcongr : ∑ s ∈ Finset.univ.erase ch.secret, Pr[otHitNext side a H f B s (.inl ch)] =
          ∑ s ∈ Finset.univ.erase ch.secret,
            Pr[evalFlag H a s false (B (.inr (a, ch.state, ct₀))) fun _ => pure false] :=
        Finset.sum_congr rfl fun s hs => by
          have hne : ch.secret ≠ s := (Finset.ne_of_mem_erase hs).symm
          simp [otHitNext, plantOracle, hne, ct₀]
      rw [hcongr]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans <| by
        simpa using sum_evalFlag_le H a (hB (.inr (a, ch.state, ct₀)))
          (fun _ _ => pure false) (C := 0) (by simp)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ch.secret), Nat.cast_add]
    linarith

private theorem sum_ot_hit_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (side : Bool) (a : Salt) (H : SaltedOTDomain Salt K → BitString mLen)
    (f : Bool → BitString mLen) {B : SaltedOTOnline Salt K State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ s : K, Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)] ≤
      (2 * T + min 1 T : ℕ) := by
  have h := sum_evalFlag_le H a (hB (.inl a)) (otHitNext side a H f B)
    (sum_otHitNext_le side a H f hB)
  refine h.trans_eq ?_
  push_cast
  ring

private theorem blind_stage2_uniform_eq [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (B : SaltedOTOnline Salt K State mLen) (ch : SaltedOTChallenge K State mLen) :
    (uniformOracle Bool (BitString mLen)).bind
        (fun f => ProbComp.eval ((otStage2Blind false a s H f B (.inl ch)).run
          fun x => pure (H x))) =
      (uniformOracle Bool (BitString mLen)).bind
        (fun f => ProbComp.eval ((otStage2Blind true a s H f B (.inl ch)).run
          fun x => pure (H x))) := by
  let runC (f₀ : Bool → BitString mLen) (cH : BitString mLen) : Game :=
    let cKeep := ch.mKeep + plantOracle a s H f₀ (a, ch.secret, ch.choice)
    ProbComp.eval ((B (.inr (a, ch.state, if ch.choice then (cH, cKeep) else (cKeep, cH))) >>=
      fun | .inr g => pure g | .inl _ => pure false).run fun x => pure (H x))
  have hone (side : Bool) :
      (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((otStage2Blind side a s H f B (.inl ch)).run
            fun x => pure (H x))) =
        (uniformOracle Bool (BitString mLen)).bind fun f₀ =>
          (PMF.uniformOfFintype (BitString mLen)).bind (runC f₀) := by
    conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update (!ch.choice)]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun f₀ => ?_)
    have hne : ch.choice ≠ !ch.choice := by cases ch.choice <;> decide
    let mSide := if side then ch.mAlt₁ else ch.mAlt₀
    have hupd (y : BitString mLen) :
        ProbComp.eval ((otStage2Blind side a s H (Function.update f₀ (!ch.choice) y) B
          (.inl ch)).run fun x => pure (H x)) = runC f₀ (mSide + y) := by
      simp [otStage2Blind, plantOracle, saltedOTEncryptPair, hne, runC, mSide]
    simp_rw [hupd]
    change (PMF.uniformOfFintype (BitString mLen)).bind ((runC f₀) ∘ (mSide + ·)) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_add_left mSide]
  rw [hone false, hone true]

private theorem sum_otBlind_eq [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (s : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (B : SaltedOTOnline Salt K State mLen) :
    ∑ f : Bool → BitString mLen,
        (uniformOracle Bool (BitString mLen) f).toReal *
          Pr[(B (.inl a) >>= otStage2Blind false a s H f B).run fun x => pure (H x)] =
      ∑ f : Bool → BitString mLen,
        (uniformOracle Bool (BitString mLen) f).toReal *
          Pr[(B (.inl a) >>= otStage2Blind true a s H f B).run fun x => pure (H x)] := by
  have heq :
      (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((B (.inl a) >>= otStage2Blind false a s H f B).run
            fun x => pure (H x))) =
        (uniformOracle Bool (BitString mLen)).bind
          (fun f => ProbComp.eval ((B (.inl a) >>= otStage2Blind true a s H f B).run
            fun x => pure (H x))) := by
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm, PMF.bind_comm (uniformOracle Bool (BitString mLen))]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr guess => simp [otStage2Blind, PMF.bind_const]
    | inl ch => exact blind_stage2_uniform_eq a s H B ch
  simpa only [Probability.PMF.bind_apply_toReal] using
    congrArg (fun μ : Game => (μ true).toReal) heq

end SingleProof

/-! ### Concrete BF-ROM and AI-ROM Bounds -/

section MainBounds

variable {Salt K State : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): concrete
`(P, T)`-`BF-ROM` bound valid for all `P, T, mLen : Nat` (evaluating to `0` when `P = 0` and
`T = 0`). -/
public theorem bfrom_saltedOTHiddenPreimage_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOTHiddenPreimageExp false) B)
      (bfromGame O (saltedOTHiddenPreimageExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (2 * (2 * T + min 1 T) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_ot_game_eq O false B, bfrom_ot_game_eq O true B, ← mul_sub, ← Finset.sum_sub_distrib]
  have heq : ∑ a : Salt,
      ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real false a s B).run fun x => pure (H x)] -
        (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
          Pr[(B (.inl a) >>= otStage2Real true a s B).run fun x => pure (H x)]) =
      ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ s : K, ∑ H, (O.toPMF H).toReal *
        (Pr[(B (.inl a) >>= otStage2Real false a s B).run fun x => pure (H x)] -
          Pr[(B (.inl a) >>= otStage2Real true a s B).run fun x => pure (H x)]) :=
    Finset.sum_congr rfl fun _ _ => by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm)
  rw [heq]
  simpa only [add_zero] using bfrom_slice_avg_diff_le O
    (fun side a s H => Pr[(B (.inl a) >>= otStage2Real side a s B).run fun x => pure (H x)])
    (fun side a s H f => Pr[(B (.inl a) >>= otStage2Blind side a s H f B).run fun x => pure (H x)])
    (fun side a s H f => Pr[evalFlag H a s false (B (.inl a)) (otHitNext side a H f B s)])
    (budget := (2 * (2 * T + min 1 T) : ℝ)) (err := 0)
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun side a s H f => abs_ot_plant_step_le side a s H f B)
    (fun a H f => by
      rw [Finset.sum_add_distrib]
      have h1 := sum_ot_hit_le false a H f hB
      have h2 := sum_ot_hit_le true a H f hB
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min, Nat.cast_one] at h1 h2 ⊢
      linarith)
    (fun a s H => by rw [sum_otBlind_eq a s H B, sub_self, abs_zero])

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): linear
corollary of `bfrom_saltedOTHiddenPreimage_le`, valid for all `P, T, mLen : Nat`. -/
public theorem bfrom_saltedOTHiddenPreimage_le_linear {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTOnline Salt K State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOTHiddenPreimageExp false) B)
      (bfromGame O (saltedOTHiddenPreimageExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ) := by
  refine (bfrom_saltedOTHiddenPreimage_le O B hB).trans ?_
  have hmin : (2 * (2 * T + min 1 T) : ℝ) ≤ (6 * T : ℝ) := by
    have : 2 * (2 * T + min 1 T) ≤ 6 * T := by omega
    exact_mod_cast this
  gcongr

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): concrete
`(S, T)`-`AI-ROM` bound in exponential form. -/
public theorem airom_saltedOTHiddenPreimage_le {S T P : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTHiddenPreimageGame false A)
      (saltedOTHiddenPreimageGame true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedOTHiddenPreimageExp false)
    (saltedOTHiddenPreimageExp true)
    (fun _ hB => isQueryBounded_saltedOTHiddenPreimageExp false hB)
    (fun _ hB => isQueryBounded_saltedOTHiddenPreimageExp true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedOTHiddenPreimage_le_linear O (A.online σ) (hA.online_bounded σ)

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): concrete
`(S, T)`-`AI-ROM` bound in linear form. -/
public theorem airom_saltedOTHiddenPreimage_le_linear {S T P : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTHiddenPreimageGame false A)
      (saltedOTHiddenPreimageGame true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * T : ℝ) / (Fintype.card K : ℝ)) +
      2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOTHiddenPreimageExp false)
    (saltedOTHiddenPreimageExp true)
    (fun _ hB => isQueryBounded_saltedOTHiddenPreimageExp false hB)
    (fun _ hB => isQueryBounded_saltedOTHiddenPreimageExp true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedOTHiddenPreimage_le_linear O (A.online σ) (hA.online_bounded σ)

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): balanced
square-root `(S, T)`-`AI-ROM` bound obtained via `airom_sqrt_of_exp_le`. -/
public theorem airom_saltedOTHiddenPreimage_le_sqrt {S T : ℕ}
    (A : SaltedOTAdversary Salt K State mLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := ((2 * T + 2 : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedOTHiddenPreimageGame false A)
      (saltedOTHiddenPreimageGame true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (6 * T : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  exact airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedOTHiddenPreimageGame false A)
      (saltedOTHiddenPreimageGame true A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ))
    (rest := (6 * T : ℝ) / (Fintype.card K : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedOTHiddenPreimage_le (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith

end MainBounds

/-! ### Asymptotic AI-ROM Bound -/

section Asymptotic

variable {Salt K State : ℕ → Type} {mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`):
asymptotic `AI-ROM` bound proved via `airom_saltedOTHiddenPreimage_le_sqrt` and
`negligible eventually`. -/
public theorem negligible_airom_saltedOTHiddenPreimage
    (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, SaltedOTAdversary (Salt n) (K n) (State n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedOTHiddenPreimageGame false (A n))
      (saltedOTHiddenPreimageGame true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => 2 * T n + 2
  let poly2 : ℕ → ℕ := fun n => 1 + 6 * T n
  have hpoly1 : PolynomiallyBounded poly1 := ((PolynomiallyBounded.const 2).mul hT).add (.const 2)
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 6).mul hT)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedOTHiddenPreimageGame false (A n))
        (saltedOTHiddenPreimageGame true (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    have hsqrt := airom_saltedOTHiddenPreimage_le_sqrt (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hsqrt
    have hK_ge : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by
      exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt n)))
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrad : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ) := by
      dsimp only [poly1]
      rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
      gcongr
    have ht1 := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have ht2 : 1 / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by
      gcongr
    have ht3 : (6 * T n : ℝ) / (Fintype.card (K n) : ℝ) ≤ (6 * T n : ℝ) / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
    have hpoly : (1 : ℝ) / (2 : ℝ) ^ n + (6 * T n : ℝ) / (2 : ℝ) ^ n =
        (poly2 n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly2]
      push_cast
      ring
    linarith [hsqrt, ht1, ht2, ht3, hpoly]
  negligible eventually hle

end Asymptotic

end Cslib.Crypto.AIROM
