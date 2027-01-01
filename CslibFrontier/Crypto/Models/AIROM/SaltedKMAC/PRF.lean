/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongePRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Domain-Separated Keyed Sponge / KMAC

This module proves adaptive `q`-query PRF distinguishing bounds for the salted keyed sponge / KMAC
construction over `H : Salt × K × KmacInput Ch Block → Ch × Tag` in both `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM`, reusing `Cslib.Crypto.AIROM.bfrom_slice_avg_le` and
`Cslib.Crypto.AIROM.airom_sqrt_of_exp_le` from `CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKMAC.bfrom_saltedKmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + (q * L + 1).choose 2 / |Ch|` for all
  `P, L, q, T : ℕ`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 ≤ P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_le_sqrt`: balanced square-root
  `(S, T)`-`AI-ROM` bound valid for all `S, L, q, T : ℕ` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_zero_le`: junk-free pure-ROM (`S = 0`)
  corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedKMAC.negligible_airom_saltedKmacPRF`: asymptotic `Negligible` PRF
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n ≤ |K n|`, and `2 ^ n ≤ |Ch n|` (no redundant `|Salt n|` lower bound).
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind Simulation and Slice-Planting Helpers -/

section Helpers

variable {Salt K Ch Block Tag State : Type} {L : ℕ}

private abbrev PrfAdv (Salt K Ch Block Tag State : Type) (L : ℕ) :=
  Salt × Option (State × Tag) →
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
      ((KmacMsg Block L × State) ⊕ Bool)

private noncomputable def hitKmacLoop [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × KmacInput Ch Block → Ch × Tag) (g : KmacMsg Block L → Tag)
    (a : Salt) (k : K) (B : PrfAdv Salt K Ch Block Tag State L) :
    ℕ → Option (State × Tag) → ProbComp Bool
  | r, st => evalFlag H a k false (B (a, st)) fun
    | .inr _ => pure false
    | .inl (m, st') => match r with
      | 0 => pure false
      | r' + 1 => hitKmacLoop H g a k B r' (some (st', g m))

private theorem abs_saltedKmacRealLoop_plant_sub_rand_le [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × KmacInput Ch Block → Ch × Tag) (f : KmacInput Ch Block → Ch × Tag)
    (a : Salt) (k : K) (g : KmacMsg Block L → Tag)
    (hg : ∀ m, g m = (f (.inr (absorbList (fun x => (f (.inl x)).1) m.blocks))).2)
    (B : PrfAdv Salt K Ch Block Tag State L) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      |Pr[(saltedKmacRealLoop a k B r st).run fun x => pure (plantOracle a k H f x)] -
        Pr[(saltedKmacRandLoop a g B r st).run fun x => pure (H x)]| ≤
        Pr[hitKmacLoop H g a k B r st]
  | r, st => by
    rw [saltedKmacRealLoop, saltedKmacRandLoop, kmacLoop, kmacLoop, hitKmacLoop]
    refine abs_plant_step_le H f a k _ _ _ ?_
    rintro (⟨m, st'⟩ | b)
    · cases r with
      | zero => simp [run_pure]
      | succ r' =>
        simpa only [run_bind, run_kmacEvalM, kmacEval, plantOracle, and_self, ↓reduceIte,
          pure_bind, ← hg m, saltedKmacRealLoop, saltedKmacRandLoop] using
          abs_saltedKmacRealLoop_plant_sub_rand_le H f a k g hg B r' (some (st', g m))
    · simp [run_pure]

private theorem sum_hitKmacLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : Salt × K × KmacInput Ch Block → Ch × Tag) (g : KmacMsg Block L → Tag) (a : Salt)
    {B : PrfAdv Salt K Ch Block Tag State L} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      ∑ k : K, Pr[hitKmacLoop H g a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | r, st => by
    unfold hitKmacLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := ((r * T : ℕ) : ℝ)) fun resp => ?_).trans_eq ?_
    · cases resp with
      | inr _ =>
        simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, Finset.sum_const_zero, Nat.cast_mul]
        positivity
      | inl p =>
        cases r with
        | zero => simp [ProbComp.eval_pure, PMF.pure_apply]
        | succ r' => exact sum_hitKmacLoop_le H g a hB r' (some (p.2, g p.1))
    · push_cast
      ring

private noncomputable def compileKmacLoop
    (H : Salt × K × KmacInput Ch Block → Ch × Tag) (a : Salt)
    (B : PrfAdv Salt K Ch Block Tag State L) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : KmacMsg Block L => Tag) Bool
  | r, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => return b
    | .inl (m, st') => match r with
      | 0 => return false
      | r' + 1 => ProbOracleComp.query m >>= fun t => compileKmacLoop H a B r' (some (st', t))

private theorem compileKmacLoop_spec
    (H : Salt × K × KmacInput Ch Block → Ch × Tag) (a : Salt)
    (B : PrfAdv Salt K Ch Block Tag State L) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (compileKmacLoop H a B r st).IsQueryBounded r ∧
      ∀ g : KmacMsg Block L → Tag,
        ProbComp.eval ((saltedKmacRandLoop a g B r st).run fun x => pure (H x)) =
          ProbComp.eval ((compileKmacLoop H a B r st).run fun m => pure (g m))
  | r, st => by
    unfold saltedKmacRandLoop kmacLoop compileKmacLoop
    refine ⟨((IsQueryBounded.sample _).bind (m := r) fun resp => ?_).mono (by simp), fun g => ?_⟩
    · match resp, r with
      | .inr b, _ => exact .pure b _
      | .inl _, 0 => exact .pure false 0
      | .inl p, r' + 1 =>
        exact ((IsQueryBounded.query p.1).bind (m := r') fun t =>
          (compileKmacLoop_spec H a B r' (some (p.2, t))).1).mono (Nat.add_comm 1 r').le
    · simp only [run_bind, run_sample, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      match resp, r with
      | .inr _, _ => rfl
      | .inl _, 0 => rfl
      | .inl p, r' + 1 =>
        simpa only [saltedKmacRandLoop, pure_bind, run_bind, run_query, run_pure] using
          (compileKmacLoop_spec H a B r' (some (p.2, g p.1))).2 g

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` PRF Bounds -/

section Bounds

variable {Salt K Ch Block Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
  [Fintype Block] [DecidableEq Block]
  [Fintype Tag] [Nonempty Tag]

/-- **BF-ROM Salted Keyed-Sponge / KMAC PRF Bound.** Holds unconditionally for all
`P, L, q, T : ℕ` (including `P = 0`, `L = 0`, `q = 0`, and `T = 0`), delegating keyed-slice
decoupling to `Cslib.Crypto.AIROM.bfrom_slice_avg_le`. -/
public theorem bfrom_saltedKmacPRF_le {P L q T : ℕ}
    (O : BitFixingOracle (Salt × K × KmacInput Ch Block) (Ch × Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKmacRealExp L q) B)
      (bfromGame O (saltedKmacRandExp L q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  let _ : Fintype (Salt × K × KmacInput Ch Block → Ch × Tag) := Pi.instFintype
  let realRun (a : Salt) (k : K) (H : Salt × K × KmacInput Ch Block → Ch × Tag) :=
    Pr[(saltedKmacRealLoop a k B q none).run fun x => pure (H x)]
  let idealRun (a : Salt) (H : Salt × K × KmacInput Ch Block → Ch × Tag) :=
    ∑ rf : KmacMsg Block L → Tag, (uniformOracle (KmacMsg Block L) Tag rf).toReal *
      Pr[(saltedKmacRandLoop a rf B q none).run fun x => pure (H x)]
  have hreal : (Game.succProbability (bfromGame O (saltedKmacRealExp L q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k,
        ∑ H, (O.toPMF H).toReal * realRun a k H := by
    simp only [Game.coe_succProbability, bfromGame, evalAgainstOracle, saltedKmacRealExp,
      Probability.PMF.bind_apply_toReal, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hideal : (Game.succProbability (bfromGame O (saltedKmacRandExp L q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal * idealRun a H := by
    simp only [Game.coe_succProbability, bfromGame, evalAgainstOracle, saltedKmacRandExp,
      Probability.PMF.bind_apply_toReal, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, idealRun,
      uniformOracle, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := K) :
        (Fintype.card K : ℝ) ≠ 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (O.toPMF _).toReal]
    exact Finset.sum_comm
  rw [show (Game.advantage (bfromGame O (saltedKmacRealExp L q) B)
      (bfromGame O (saltedKmacRandExp L q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k,
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| by
    rw [Game.coe_advantage, hreal, hideal]
    simp only [mul_sub, Finset.sum_sub_distrib]]
  let tagOf (f : KmacInput Ch Block → Ch × Tag) (m : KmacMsg Block L) : Tag :=
    (f (.inr (absorbList (fun x => (f (.inl x)).1) m.blocks))).2
  refine bfrom_slice_avg_le O realRun
    (fun a H f => Pr[(saltedKmacRandLoop a (tagOf f) B q none).run fun x => pure (H x)])
    (fun a k H f => Pr[hitKmacLoop H (tagOf f) a k B q none]) idealRun
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq
        (Probability.PMF.sum_toReal (uniformOracle _ _))⟩)
    (fun a k H f => abs_saltedKmacRealLoop_plant_sub_rand_le H f a k (tagOf f) (fun _ => rfl) B q
      none)
    (fun a H f => sum_hitKmacLoop_le H (tagOf f) a hB q none) fun a H => by
      obtain ⟨hbound, hcomp⟩ := compileKmacLoop_spec H a B q none
      simpa only [idealRun, tagOf, show ∀ g,
          Pr[(saltedKmacRandLoop a g B q none).run fun x => pure (H x)] =
          Pr[(compileKmacLoop H a B q none).run fun m => pure (g m)] from
        fun g => congrArg (fun μ : PMF Bool => (μ true).toReal) (hcomp g)] using
        advantage_kmacBlind_le (compileKmacLoop H a B q none) hbound

/-- **AI-ROM Salted Keyed-Sponge / KMAC PRF Bound.** Valid for all `P ≥ 1` and `slack > 0`. -/
public theorem airom_saltedKmacPRF_le {S L q T P : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKmacRealGame L q A) (saltedKmacRandGame L q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedKmacRealExp L q) (saltedKmacRandExp L q)
    (fun _ hB => isQueryBounded_saltedKmacRealExp hB)
    (fun _ hB => (isQueryBounded_saltedKmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedKmacPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` Salted Keyed-Sponge / KMAC PRF Bound.** Valid for all
`S, L, q, T : ℕ` and `slack > 0`. -/
public theorem airom_saltedKmacPRF_le_sqrt {S L q T : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q * (L + 2) : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedKmacRealGame L q A) (saltedKmacRandGame L q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedKmacRealGame L q A) (saltedKmacRandGame L q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedKmacPRF_le (L := L) (q := q) (P := P) A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ) /
          (P : ℝ) = Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ)) /
          (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

/-- **Pure-ROM (`S = 0`) Salted Keyed-Sponge / KMAC PRF Bound.** Junk-free specialization with
no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedKmacPRF_zero_le {L q T : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) 0
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedKmacRealGame L q A) (saltedKmacRandGame L q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  let v₀ : Salt × K × KmacInput Ch Block → Ch × Tag :=
    fun _ => (Classical.choice ‹Nonempty Ch›, Classical.choice ‹Nonempty Tag›)
  rw [saltedKmacRealGame, saltedKmacRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedKmacPRF_le (P := 0) ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

end Bounds

private theorem prf_asymp_step {S L q T Scard Kcard Ccard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hCh : 2 ^ n ≤ Ccard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Ccard : ℝ) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ)) +
      ((1 + (q + 1) * T + (q * L + 1) * (q * L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * (L + 2) : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q * (L + 2) : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_one]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hch : (q * L + 1).choose 2 ≤ (q * L + 1) * (q * L + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : (((q * L + 1).choose 2 : ℕ) : ℝ) / (Ccard : ℝ) ≤
      (((q * L + 1) * (q * L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hCh))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      (((q * L + 1) * (q * L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((1 + (q + 1) * T + (q * L + 1) * (q * L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n by
    push_cast
    ring]

/-- **Asymptotic `AI-ROM` Salted Keyed-Sponge / KMAC PRF Security.** Holds without any redundant
lower bound on `|Salt n|`; accepts canonical `Salt n = K n = Ch n = Tag n = BitString n` with
`S n ≤ 2 ^ n` and polynomially bounded `(q, T, L)`. -/
public theorem negligible_airom_saltedKmacPRF
    {Salt K Ch Block Tag State : ℕ → Type} {S L q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)] [∀ n, DecidableEq (Ch n)]
    [∀ n, Fintype (Block n)] [∀ n, DecidableEq (Block n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hCh : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Ch n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × KmacInput (Ch n) (Block n)) (Ch n × Tag n) (S n)
      (Salt n × Option (State n × Tag n)) ((KmacMsg (Block n) (L n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedKmacRealGame (L n) (q n) (A n))
      (saltedKmacRandGame (L n) (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 2)
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + (q n * L n + 1) * (q n * L n + 1)
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 2)))
  have hql1 : PolynomiallyBounded (fun n => q n * L n + 1) := (hq.mul hL).add (.const 1)
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hql1.mul hql1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedKmacRealGame (L n) (q n) (A n))
        (saltedKmacRandGame (L n) (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hCh] with n hKn hCn
    exact prf_asymp_step Fintype.card_pos hKn hCn
      (airom_saltedKmacPRF_le_sqrt (L := L n) (q := q n) (A n) (hA n)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedKMAC
