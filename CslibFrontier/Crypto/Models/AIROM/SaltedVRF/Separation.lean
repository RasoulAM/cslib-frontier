/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attack, Concrete Separation, and Non-Vacuity for Salted Public-Key VRFs

This module proves that salting is necessary against large preprocessing advice for public-key
random-oracle VRFs: when `Salt = Unit` and `|Out -> Out| <= 2 ^ S` (with `PK = Out`), a
zero-RO-query preprocessing adversary (`unsaltedVrfTableAdversary`, reusing `tableEmb` from
`CslibFrontier.Crypto.Models.AIROM.SaltedSlice`) precomputes the map
`pk |-> H ((), pk, x0, π(pk, x0))` and breaks the unsalted VRF with exact advantage
`1 - 1 / |Out|` for every key generator `keyGen` and evaluation budget `q`.

Instantiating with the concrete keyed unique-proof specification `keyedBitStringVRFSpec 2` (where
distinct secret keys produce distinct proofs), `S = 8`, and `q = 1` separates the unsalted VRF
(exact advantage `3 / 4 >= 1 / 2`) from the salted VRF (`Salt = BitString 20`, advantage `< 1 / 4`
both unconditionally at `T = 0` and for all `(8, 1)`-`AI-ROM` adversaries with `P = 16384`
`BF-ROM` proof-hitting probability `<= 1 / 16`).

## Main definitions

* `Cslib.Crypto.AIROM.keyedBitStringVRFSpec`: concrete keyed unique-proof VRF specification on
  `BitString k` with `PK = SK = Proof = BitString k`, `X = Bool`, and key-dependent proofs.
* `Cslib.Crypto.AIROM.unsaltedVrfTableAdversary`: zero-RO-query preprocessing lookup-table
  adversary against the unsalted (`Salt = Unit`) public-key VRF.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedVrfTableAdversary`: the adversary makes zero online
  random-oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_eq`: exact unsalted distinguishing
  advantage `1 - 1 / |Out|`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation`: concrete salted-vs-unsalted separation
  witness (`3 / 4` unsalted vs `< 1 / 4` salted at both `T = 0` and `T = 1`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete Keyed Unique-Proof VRF Specification -/

/-- Concrete keyed unique-proof VRF specification on `BitString k` with `PK = SK = Proof =
BitString k` and `X = Bool`: `pkOf sk = sk`, `prove sk x = if x then sk + 1 else sk`, and
`verifyProof pk x π = decide (π = if x then pk + 1 else pk)`. Distinct secret keys yield distinct
proofs. -/
@[expose] public def keyedBitStringVRFSpec (k : ℕ) :
    SaltedVRFSpec (BitString k) (BitString k) Bool (BitString k) where
  pkOf sk := sk
  prove sk x := if x then sk + (fun _ => true) else sk
  verifyProof pk x π := decide (π = if x then pk + (fun _ => true) else pk)
  complete _ _ := by simp
  unique _ _ _ _ h₁ h₂ := by
    simp only [decide_eq_true_eq] at h₁ h₂
    exact h₁.trans h₂.symm

/-! ### Unsalted Zero-RO-Query Preprocessing Lookup-Table Attack -/

private noncomputable def unsaltedVrfTable {SK X Out Proof : Type}
    [Nonempty Out] (spec : SaltedVRFSpec Out SK X Proof) (x0 : X)
    (H : SaltedVRFDomain Unit Out X Proof → Out) : Out → Out :=
  open scoped Classical in
  fun pk =>
    if h : ∃ π : Proof, spec.verifyProof pk x0 π = true then
      H ((), pk, x0, Classical.choose h)
    else Classical.choice ‹Nonempty Out›

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) public-key VRF when
`PK = Out` and `|Out -> Out| <= 2 ^ S`: offline it stores the table
`pk |-> H ((), pk, x0, π(pk, x0))` via `tableEmb`; online it immediately challenges on `x0` and
compares the challenge output `yStar` against the stored entry for `pk`. -/
public noncomputable def unsaltedVrfTableAdversary {SK X Out Proof : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec Out SK X Proof) (x0 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    SaltedVRFAdversary Unit Out X Out Proof Unit S where
  preprocess H := tableEmb hS (unsaltedVrfTable spec x0 H)
  online σ inp :=
    let (_, pk, st) := inp
    match st with
    | none => pure (.challenge x0 ())
    | some ((), .inr yStar) =>
      pure (.guess (decide (yStar = Function.invFun (tableEmb hS) σ pk)))
    | some ((), .inl _) => pure (.guess false)

/-- `unsaltedVrfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedVrfTableAdversary {SK X Out Proof : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec Out SK X Proof) (x0 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (unsaltedVrfTableAdversary spec x0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedVrfTableAdversary]
    rcases inp with ⟨_, _, none | ⟨⟨⟩, _ | _⟩⟩ <;>
      exact OracleComp.IsCostBounded.pure _ 0

section UnsaltedBound

variable {SK X Out Proof : Type}
  [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] [DecidableEq Out]
  [Fintype Proof] [DecidableEq Proof]

private theorem unsaltedVrf_real_eq_one (spec : SaltedVRFSpec Out SK X Proof)
    (keyGen : ProbComp SK) (q : ℕ) (x0 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (Game.succProbability (saltedVrfRealGame (Salt := Unit) spec keyGen q
      (unsaltedVrfTableAdversary spec x0 hS)) : ℝ) = 1 := by
  have hrun (H : SaltedVRFDomain Unit Out X Proof → Out) (sk : SK) :
      (Prod.fst <$> saltedVrfTrackLoop spec true () sk
        ((unsaltedVrfTableAdversary spec x0 hS).online
          ((unsaltedVrfTableAdversary spec x0 hS).preprocess H)) q [] none).run
        (fun d => pure (H d)) = pure true := by
    have htab : unsaltedVrfTable spec x0 H (spec.pkOf sk) =
        H ((), spec.pkOf sk, x0, spec.prove sk x0) := by
      classical
      unfold unsaltedVrfTable
      have hex : ∃ π : Proof, spec.verifyProof (spec.pkOf sk) x0 π = true :=
        ⟨spec.prove sk x0, spec.complete sk x0⟩
      rw [dite_eq_left hex]
      have hπ : Classical.choose hex = spec.prove sk x0 :=
        spec.unique (spec.pkOf sk) x0 _ _ (Classical.choose_spec hex) (spec.complete sk x0)
      rw [hπ]
    have heq : H ((), spec.pkOf sk, x0, spec.prove sk x0) =
        Function.invFun (tableEmb hS)
          (tableEmb hS (unsaltedVrfTable spec x0 H)) (spec.pkOf sk) := by
      rw [Function.leftInverse_invFun (tableEmb hS).injective, htab]
    cases q <;>
      simp [saltedVrfTrackLoop, saltedVrfPostLoop, unsaltedVrfTableAdversary, heq]
  have hgame : saltedVrfRealGame (Salt := Unit) spec keyGen q
      (unsaltedVrfTableAdversary spec x0 hS) = PMF.pure true := by
    simp only [saltedVrfRealGame, airomGame, saltedVrfRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => by
      simp [hrun H sk, ProbComp.eval_pure]).trans (PMF.bind_const _ _)
  simp [hgame, Game.coe_succProbability]

private theorem unsaltedVrf_ideal_eq_inv (spec : SaltedVRFSpec Out SK X Proof)
    (keyGen : ProbComp SK) (q : ℕ) (x0 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (Game.succProbability (saltedVrfIdealGame (Salt := Unit) spec keyGen q
      (unsaltedVrfTableAdversary spec x0 hS)) : ℝ) = 1 / (Fintype.card Out : ℝ) := by
  have hrun (H : SaltedVRFDomain Unit Out X Proof → Out) (sk : SK) :
      ProbComp.eval ((Prod.fst <$> saltedVrfTrackLoop spec false () sk
        ((unsaltedVrfTableAdversary spec x0 hS).online
          ((unsaltedVrfTableAdversary spec x0 hS).preprocess H)) q [] none).run
        (fun d => pure (H d))) true = (Fintype.card Out : ℝ≥0∞)⁻¹ := by
    have hstep : ProbComp.eval ((Prod.fst <$> saltedVrfTrackLoop spec false () sk
        ((unsaltedVrfTableAdversary spec x0 hS).online
          ((unsaltedVrfTableAdversary spec x0 hS).preprocess H)) q [] none).run
        (fun d => pure (H d))) true =
        ∑ yStar : Out, (Fintype.card Out : ℝ≥0∞)⁻¹ *
          if yStar = Function.invFun (tableEmb hS)
              (tableEmb hS (unsaltedVrfTable spec x0 H)) (spec.pkOf sk) then 1 else 0 := by
      cases q <;>
        simp [saltedVrfTrackLoop, saltedVrfPostLoop, unsaltedVrfTableAdversary,
          ProbComp.eval_uniform, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [hstep, Finset.sum_eq_single (Function.invFun (tableEmb hS)
      (tableEmb hS (unsaltedVrfTable spec x0 H)) (spec.pkOf sk))] <;> simp +contextual
  have htrue : saltedVrfIdealGame (Salt := Unit) spec keyGen q
      (unsaltedVrfTableAdversary spec x0 hS) true = (Fintype.card Out : ℝ≥0∞)⁻¹ := by
    simp only [saltedVrfIdealGame, airomGame, saltedVrfIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    have hinner (H : SaltedVRFDomain Unit Out X Proof → Out) :
        (∑' a : Unit, PMF.uniformOfFintype Unit a *
          ∑' sk : SK, ProbComp.eval keyGen sk *
            ProbComp.eval ((Prod.fst <$> saltedVrfTrackLoop spec false a sk
              ((unsaltedVrfTableAdversary spec x0 hS).online
                ((unsaltedVrfTableAdversary spec x0 hS).preprocess H)) q [] none).run
              fun d => pure (H d)) true) = (Fintype.card Out : ℝ≥0∞)⁻¹ := by
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      simp only [PUnit.default_eq_unit, PMF.uniformOfFintype_apply, Fintype.card_unique,
        Nat.cast_one, inv_one, one_mul, hrun H, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, htrue, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Unsalted Public-Key VRF Fixed-Advice Break.** Whenever `PK = Out` and `|Out -> Out| <= 2 ^ S`,
the zero-RO-query `unsaltedVrfTableAdversary` distinguishes the unsalted (`Salt = Unit`) VRF from
random with exact advantage `1 - 1 / |Out|` for every `keyGen` and `q : ℕ`. -/
public theorem advantage_unsaltedVrfTableAdversary_eq (spec : SaltedVRFSpec Out SK X Proof)
    (keyGen : ProbComp SK) (q : ℕ) (x0 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (Game.advantage
      (saltedVrfRealGame (Salt := Unit) spec keyGen q (unsaltedVrfTableAdversary spec x0 hS))
      (saltedVrfIdealGame (Salt := Unit) spec keyGen q
        (unsaltedVrfTableAdversary spec x0 hS)) : ℝ) =
      1 - 1 / (Fintype.card Out : ℝ) := by
  rw [Game.coe_advantage, unsaltedVrf_real_eq_one, unsaltedVrf_ideal_eq_inv]
  have hle : (1 : ℝ) / (Fintype.card Out : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos (α := Out)) (by positivity)
  exact abs_of_nonneg (by linarith)

end UnsaltedBound

/-! ### Concrete Salted-vs-Unsalted Separation and Non-Vacuity Witnesses -/

private theorem vrf_sep_arith {T : ℕ} {ε adv : ℝ} (hT : T ≤ 1) (hε : ε ≤ 1 / 16)
    (h : adv ≤ (16384 : ℝ) /
        ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (BitString 2) : ℝ)) +
      ε + 2 * Real.log 2 * ((8 : ℝ) + 4) * (((1 + 2) * T + (1 + 1) : ℕ) : ℝ) / (16384 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hSK : Fintype.card (BitString 2) = 4 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have hTexp : (((1 + 2) * T + (1 + 1) : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : 3 * T + 2 ≤ 5)
  have hterm : 2 * Real.log 2 * ((8 : ℝ) + 4) * (((1 + 2) * T + (1 + 1) : ℕ) : ℝ) / (16384 : ℝ) ≤
      2 * 1 * (8 + 4) * 5 / 16384 := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    gcongr
  rw [hSalt, hSK, h2pow] at h
  norm_num at h hterm ⊢
  linarith

/-- **Salted vs. Unsalted Public-Key VRF Separation Witness.** On `keyedBitStringVRFSpec 2`
(`PK = SK = Proof = Out = BitString 2`, `X = Bool`), `S = 8`, and `q = 1`:
1. On `Salt = Unit`, `unsaltedVrfTableAdversary` makes `0` RO queries (hence `IsQueryBounded 1`),
   has zero proof-hitting probability, and achieves exact advantage `3 / 4` (`>= 1 / 2`).
2. On `Salt = BitString 20`, every `(8, 0)`-`AI-ROM` adversary has advantage `< 1 / 4`
   unconditionally, and every `(8, 1)`-`AI-ROM` adversary with `P = 16384` `BF-ROM` proof-hitting
   probability `<= 1 / 16` has advantage `< 1 / 4`. -/
public theorem salted_vs_unsalted_vrf_separation :
    let spec := keyedBitStringVRFSpec 2
    (∃ (hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8),
      (unsaltedVrfTableAdversary spec false hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedVrfRealGame (Salt := Unit) spec ($ᵗ BitString 2) 1
          (unsaltedVrfTableAdversary spec false hS))
        (saltedVrfIdealGame (Salt := Unit) spec ($ᵗ BitString 2) 1
          (unsaltedVrfTableAdversary spec false hS)) : ℝ) = 3 / 4) ∧
    (∀ {State : Type}
      (A : SaltedVRFAdversary (BitString 20) (BitString 2) Bool (BitString 2) (BitString 2)
        State 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedVrfRealGame spec ($ᵗ BitString 2) 1 A)
        (saltedVrfIdealGame spec ($ᵗ BitString 2) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedVRFAdversary (BitString 20) (BitString 2) Bool (BitString 2) (BitString 2)
        State 8),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedVRFDomain (BitString 20) (BitString 2) Bool (BitString 2))
          (BitString 2) 16384) (σ : BitString 8),
        (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec ($ᵗ BitString 2) 1)
          (A.online σ)) : ℝ) ≤ 1 / 16) →
      (Game.advantage (saltedVrfRealGame spec ($ᵗ BitString 2) 1 A)
        (saltedVrfIdealGame spec ($ᵗ BitString 2) 1 A) : ℝ) < 1 / 4) := by
  intro spec
  have hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8 := by
    rw [Fintype.card_fun, BitString.card]
    norm_num
  have hinj : Function.Injective spec.pkOf := Function.injective_id
  refine ⟨⟨hS, isQueryBounded_unsaltedVrfTableAdversary spec false hS, ?_⟩,
    fun A hA => vrf_sep_arith (T := 0) (ε := 0) (by omega) (by norm_num) <| by
      simpa only [Nat.cast_ofNat] using airom_saltedVrf_le_of_injective (q := 1) (P := 16384)
        (ε := 0) spec hinj A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedVrfHit_eq_zero_of_zero_queries O spec ($ᵗ BitString 2)
            (hA.online_bounded σ)]
          simp,
    fun A hA hHit => vrf_sep_arith (T := 1) (ε := 1 / 16) le_rfl le_rfl <| by
      simpa only [Nat.cast_ofNat] using airom_saltedVrf_le_of_injective (q := 1) (P := 16384)
        (ε := 1 / 16) spec hinj A hA (by norm_num) (slack := 4) (by norm_num) hHit⟩
  have h := advantage_unsaltedVrfTableAdversary_eq spec ($ᵗ BitString 2) 1 false hS
  rw [BitString.card] at h
  norm_num at h ⊢
  exact h

/-! ### Non-Vacuity Witnesses -/

/-- Simple `1`-RO-query adversary querying `(a, pk, false, pk)` before challenging on `true`,
so its direct RO query never hits the challenge input `xStar = true`. -/
private noncomputable def probeFalseOnline (k : ℕ) {Salt : Type} :
    SaltedVRFOnline Salt (BitString k) Bool (BitString k) (BitString k) Unit :=
  fun inp =>
    match inp.2.2 with
    | none =>
      ProbOracleComp.query (inp.1, inp.2.1, false, inp.2.1) >>= fun _ => pure (.challenge true ())
    | some _ => pure (.guess false)

private theorem probeFalseOnline_isQueryBounded (k : ℕ) {Salt : Type} :
    ∀ c, (probeFalseOnline k (Salt := Salt) c).IsQueryBounded 1 := fun c => by
  rcases c with ⟨a, pk, none | _⟩
  · exact ((IsQueryBounded.query (a, pk, false, pk)).bind (m := 0) fun _ => .pure _ 0).mono
      (by omega)
  · exact .pure _ 1

private theorem succProb_probeFalse_hit_eq_zero {Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {k P : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt (BitString k) Bool (BitString k)) (BitString k) P) :
    Game.succProbability (bfromGame O
      (saltedVrfHitExperiment (keyedBitStringVRFSpec k) ($ᵗ BitString k) 1)
      (probeFalseOnline k)) = 0 := by
  have hgame : bfromGame O
      (saltedVrfHitExperiment (keyedBitStringVRFSpec k) ($ᵗ BitString k) 1)
      (probeFalseOnline k) = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedVrfHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have hne : (a, (keyedBitStringVRFSpec k).pkOf sk, false, (keyedBitStringVRFSpec k).pkOf sk) ≠
        (a, (keyedBitStringVRFSpec k).pkOf sk, true,
          (keyedBitStringVRFSpec k).prove sk true) := by
      intro h
      exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
    have hlog : (((simulateState logHandler
        (saltedVrfTrackLoop (keyedBitStringVRFSpec k) false a sk (probeFalseOnline k) 1 []
          none)).run []).run fun d => pure (H d)) =
        ($ᵗ BitString k) >>= fun _ =>
          pure ((false, some true),
            [((a, (keyedBitStringVRFSpec k).pkOf sk, false, (keyedBitStringVRFSpec k).pkOf sk),
              H (a, (keyedBitStringVRFSpec k).pkOf sk, false,
                (keyedBitStringVRFSpec k).pkOf sk))]) := by
      rw [run_simulateState]
      simp only [saltedVrfTrackLoop, saltedVrfPostLoop, probeFalseOnline, runState_bind,
        runState_query, runState_pure, StateT.run_bind, StateT.run_pure, List.not_mem_nil,
        ↓reduceIte, Bool.false_eq_true, pure_bind]
      simp only [logHandler, run_bind, run_query, run_pure, pure_bind, StateT.run,
        List.nil_append, runState_bind, runState_sample, runState_pure]
      change ((StateT.lift ($ᵗ BitString k) >>= fun _ => pure (false, some true)) :
        StateT _ ProbComp _).run _ = _
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    rw [hlog, ProbComp.eval_bind, PMF.bind_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun _ _ => by simp [ProbComp.eval_pure, hne]).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- Non-vacuity check 1: boundary `P = 0, q = 0, T = 0, Salt = Unit` (`Adv <= 0`). -/
private example :
    let spec := keyedBitStringVRFSpec 4
    let O : BitFixingOracle (SaltedVRFDomain Unit (BitString 4) Bool (BitString 4))
        (BitString 4) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    let B : SaltedVRFOnline Unit (BitString 4) Bool (BitString 4) (BitString 4) Unit :=
      fun _ => pure (.guess false)
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec ($ᵗ BitString 4) 0) B)
      (bfromGame O (saltedVrfIdealExperiment spec ($ᵗ BitString 4) 0) B) : ℝ) ≤ 0 := by
  intro spec O B
  refine (bfrom_saltedVrf_le O spec ($ᵗ BitString 4) B).trans_eq ?_
  rw [succProbability_saltedVrfHit_eq_zero_of_zero_queries O spec ($ᵗ BitString 4)
    fun _ => .pure _ 0]
  simp

/-- Non-vacuity check 2: concrete `BF-ROM` bound strictly `< 1` with `P = 2, q = 1, T = 1`. -/
private example :
    let spec := keyedBitStringVRFSpec 4
    let O : BitFixingOracle (SaltedVRFDomain (BitString 8) (BitString 4) Bool (BitString 4))
        (BitString 4) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ _ => false }
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec ($ᵗ BitString 4) 1)
        (probeFalseOnline 4))
      (bfromGame O (saltedVrfIdealExperiment spec ($ᵗ BitString 4) 1)
        (probeFalseOnline 4)) : ℝ) < 1 / 16 := by
  intro spec O
  have h := bfrom_saltedVrf_le_of_injective O spec Function.injective_id (q := 1)
    (probeFalseOnline 4)
  rw [succProb_probeFalse_hit_eq_zero O, NNReal.coe_zero, BitString.card, BitString.card] at h
  norm_num at h ⊢
  linarith

/-- Non-vacuity check 3: concrete `AI-ROM` bound strictly `< 1` with `S = 4 > 0, q = 1, T = 1`. -/
private example :
    let spec := keyedBitStringVRFSpec 2
    let A : SaltedVRFAdversary (BitString 20) (BitString 2) Bool (BitString 2) (BitString 2)
        Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeFalseOnline 2 }
    (Game.advantage (saltedVrfRealGame spec ($ᵗ BitString 2) 1 A)
      (saltedVrfIdealGame spec ($ᵗ BitString 2) 1 A) : ℝ) < 1 / 4 := by
  intro spec A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => probeFalseOnline_isQueryBounded 2
  have hb := airom_saltedVrf_le_of_injective (q := 1) (P := 16384) (ε := 0) spec
    Function.injective_id A hA (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      rw [succProb_probeFalse_hit_eq_zero O]
      simp
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hSK : Fintype.card (BitString 2) = 4 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hSK, h2pow] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity check 4: closed asymptotic `AI-ROM` instantiation with `S n = n + 1 > 0`,
`q n = 1`, `T n = 1`, and `Salt n = SK n = BitString n`. -/
private example :
    let A : ∀ n, SaltedVRFAdversary (BitString n) (BitString n) Bool (BitString n) (BitString n)
        Unit (n + 1) := fun n =>
      { preprocess := fun _ _ => false, online := fun _ => probeFalseOnline n }
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (keyedBitStringVRFSpec n) ($ᵗ BitString n) 1 (A n))
        (saltedVrfIdealGame (keyedBitStringVRFSpec n) ($ᵗ BitString n) 1 (A n)) := by
  intro A
  have hA (n : ℕ) : (A n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => probeFalseOnline_isQueryBounded n
  refine negligible_airom_saltedVrf_of_injective keyedBitStringVRFSpec
    (fun _ => Function.injective_id) (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1)
    ?_ (ε := fun _ _ => 0) (fun _ => by negligible) A (.of_forall hA)
    fun _ => .of_forall fun n O _ => by
      rw [succProb_probeFalse_hit_eq_zero O]
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0)) ≤
      ((n + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
  negligible using hle

/-- Non-vacuity check 5: distinct secret keys produce distinct proofs under
`keyedBitStringVRFSpec 2`, and honest outputs verify using only the public key. -/
private example (H : SaltedVRFDomain (BitString 4) (BitString 2) Bool (BitString 2) → BitString 2)
    (a : BitString 4) :
    let spec := keyedBitStringVRFSpec 2
    let sk₁ : BitString 2 := fun _ => false
    let sk₂ : BitString 2 := fun _ => true
    spec.prove sk₁ false ≠ spec.prove sk₂ false ∧
      saltedVrfVerify spec (spec.pkOf sk₁) a H true
        (saltedVrfEval spec a sk₁ H true).1 (saltedVrfEval spec a sk₁ H true).2 = true := by
  intro spec sk₁ sk₂
  refine ⟨fun h => ?_, saltedVrfVerify_eval spec a sk₁ H true⟩
  have h0 := congrFun h 0
  simp [spec, keyedBitStringVRFSpec, sk₁, sk₂] at h0

end Cslib.Crypto.AIROM
