/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Security
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Tightness Bounds for Bulletproofs IPA

Concrete finite-control (`ControlTime.ControlProfile`) security transfers, explicit slack terms,
asymptotic recovery, and unconditional/complexity-theoretic tightness witnesses for
`CslibFrontier/Crypto/Computational/BulletproofIPA/Security.lean` over any
`F : PrimeOrderGroupFamily`:

1. **Concrete slack quantities (`ipaStepSlack`, `ipaRound1Slack`):**
   * `ipaStepSlack n m k = ((len * (len + 3) / 2 + 1) / m + 3 * len / 2 ^ n)` where
     `len = 2 * 2 ^ (k n + 1) + 1` (strictly below `1` when `m` is large compared to `len^2` and
     `2 ^ n` is large compared to `len`).
   * `ipaRound1Slack n m = 12 / (m - 1) + 4 / 2 ^ n` (strictly below `1` in concrete regimes such
     as `25 ≤ m` and `4 ≤ n`).
2. **Finite-control admissibility and single-step reduction (`WithinIPAStepControl`,
   `ipaStepSound_succWithin_of_control`, `negligible_ipaStepSound_of_controlWithin`):**
   Lifts any finite-control `WithinIPAStepControl` step adversary through `ipaStepToDLAdversary`
   via `exists_withinControlProfile_vectorRelationToDLAdversary` to obtain a
   concrete `Game.SuccWithin` transfer from `WithinDiscreteLogControl` and recover asymptotic
   `Negligible` soundness (`negligible_ipaStepSound_of_controlWithin`).
3. **Finite-control 1-round (`2 → 1`) tree-forking extraction (`IPARound1ControlProfile`,
   `WithinIPARound1Control`, `exists_withinIPAStepControl_proverToStepAdversary`,
   `ipaTreeExtractFail_succWithin_of_control`, `pow_four_ipaRound1AcceptOn_le_of_control`,
   `pow_four_ipaRound1Accept_le_of_control`):**
   Composes `P.commit`, four fair-coin nonzero challenge samples, and four forked calls to
   `P.respond` with fixed finite-control overheads, yielding explicit target-predicated and
   unpredicated 4th-power concrete extraction bounds and asymptotic recovery.
4. **Sharpness and impossibility witnesses:**
   * `zeroGensStepAdversary`, `succProbability_ipaStepSoundGame_zeroGensStepAdversary_eq_zero`:
     under without-replacement non-identity generator sampling, the degenerate zero-generator
     transcript attack always fails (`succProbability = 0` on every setup).
   * `smallOrderStepAdversary`, `succProbability_ipaStepSoundGame_smallOrderStepAdversary`,
     `not_ipaStepSound_succWithin_const`: uniform strict-PPT bounded-order discrete-log attack
     winning `ipaStepSoundGame` with probability `1` on every setup with prime orders in `[11, M]`,
     refuting any constant soundness budget `ε < 1` over bounded-order setups even with nonzero,
     pairwise distinct generators.
   * `ipaExtractSuccGame_eq_zero_of_order_le_seven`,
     `ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`: unconditional impossibility showing that
     for every setup producing groups of order at most `7`, no prover ever succeeds in
     `ipaExtractSuccGame` / `ipaTreeExtractSuccGame` with `ipaTreeExtract` (since at most `3`
     nonzero squares exist modulo `q ≤ 7`), witnessing sharpness of the `12 / (m - 1)` term in
     `pow_four_succProbability_ipaRound1AcceptGameOn_le` /
     `pow_four_succProbability_ipaRound1AcceptGame_le`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepSlack`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1Slack`: concrete slack terms in `ℝ≥0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPAStepControl`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1ControlProfile`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinIPARound1Control`: finite-control resource predicates.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaStepToDLSteps`,
  `ipaStepToDLControlProfile`, `proverToStepSteps`, `proverToStepControlProfile`,
  `ipaTreeExtractControlProfile`: lifted finite-control profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.zeroGensStepAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.smallOrderStepAdversary`: rejected degenerate-generator
  witness and bounded-order discrete-log witness.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_ipaStepToDLAdversary`,
  `.ipaStepSound_succWithin_of_control`, `.negligible_ipaStepSound_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinIPAStepControl_proverToStepAdversary`,
  `.ipaTreeExtractFail_succWithin_of_control`, `.pow_four_ipaRound1AcceptOn_le_of_control`,
  `.pow_four_ipaRound1Accept_le_of_control`,
  `.succProbability_ipaRound1AcceptOn_pow_four_of_controlWithin`,
  `.succProbability_ipaRound1Accept_pow_four_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily`:
  `succProbability_ipaStepSoundGame_zeroGensStepAdversary_eq_zero`,
  `succProbability_ipaStepSoundGame_smallOrderStepAdversary`,
  `.not_ipaStepSound_succWithin_const`, `.ipaExtractSuccGame_eq_zero_of_order_le_seven`,
  `.ipaTreeExtractSuccGame_eq_zero_of_order_le_seven`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

/-! ## Concrete slack definitions -/

/-- Concrete single-step 4-transcript IPA soundness slack
`((len * (len + 3) / 2 + 1) / m + 3 * len / 2 ^ n)` (where `len = 2 * 2 ^ (k n + 1) + 1`) against
group-order lower bound `m`. -/
@[expose] noncomputable def ipaStepSlack (n m : ℕ) (k : ℕ → ℕ) : ℝ≥0 :=
  let len := 2 * 2 ^ (k n + 1) + 1
  ((len * (len + 3) / 2 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0) + 3 * (len : ℝ≥0) / 2 ^ n

/-- Concrete 1-round (`2 → 1`) tree-forking challenge-collision slack
`12 / (m - 1) + 4 / 2 ^ n` against group-order lower bound `m`. -/
@[expose] noncomputable def ipaRound1Slack (n m : ℕ) : ℝ≥0 :=
  (12 : ℝ≥0) / ((m - 1 : ℕ) : ℝ≥0) + (4 : ℝ≥0) / 2 ^ n

variable (F : PrimeOrderGroupFamily)

/-! ## Finite-control admissibility predicates -/

/-- A single-step 4-transcript IPA adversary over `F` runs within finite-control profile `B`. -/
abbrev WithinIPAStepControl (n : ℕ) (B : ControlProfile)
    (adversary : F.IPAStepAdversary) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
    encIPAStepTranscriptWord n B fun p => adversary p.1 p.2

/-- Every uniform strict-PPT single-step IPA adversary admits a fixed polynomially bounded
finite-control profile across all security parameters `n`. -/
theorem IPAStepAdversary.IsPPT.exists_withinIPAStepControl {F : PrimeOrderGroupFamily}
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n, F.WithinIPAStepControl n B A :=
  exists_withinControlProfile_of_isPPTOn hA

/-- Joint finite-control profile for a two-stage 1-round (`2 → 1`) prover `(commit, respond)`. -/
@[ext] structure IPARound1ControlProfile where
  /-- Finite-control profile for `commit`. -/
  commit : ControlProfile
  /-- Finite-control profile for `respond`. -/
  respond : ControlProfile

/-- A two-stage 1-round (`2 → 1`) IPA prover over `F` runs within finite-control profile `B`. -/
abbrev WithinIPARound1Control (n : ℕ) (B : IPARound1ControlProfile)
    (P : F.IPARound1Prover) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)) n B.commit
      (fun ⟨m, inp⟩ => P.commit m inp) ∧
    WithinControlProfile
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat))
      encIPAWitnessWord n B.respond (fun ⟨⟨m, inp⟩, ⟨st, x⟩⟩ => P.respond m inp st x)

/-- Every uniform strict-PPT 1-round IPA prover admits fixed polynomially bounded finite-control
profiles for `commit` and `respond` across all `n`. -/
theorem IPARound1Prover.IsPPT.exists_withinIPARound1Control {F : PrimeOrderGroupFamily}
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ B : IPARound1ControlProfile,
      PolynomiallyBounded B.commit.profile ∧
      PolynomiallyBounded B.respond.profile ∧
      ∀ n, F.WithinIPARound1Control n B P := by
  obtain ⟨Bc, hcB, hcW⟩ := exists_withinControlProfile_of_isPPTOn hP.1
  obtain ⟨Br, hrB, hrW⟩ := exists_withinControlProfile_of_isPPTOn hP.2
  exact ⟨⟨Bc, Br⟩, hcB, hrB, fun n => ⟨hcW n, hrW n⟩⟩

/-! ## Finite-control single-step 4-transcript soundness -/

/-- Combined step schedule lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  vectorRelControlSteps c d (keepPrepPostSteps c d t)

/-- Combined profile lifting `WithinIPAStepControl` through `ipaStepToDLAdversary`. -/
@[expose] def ipaStepToDLControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ipaStepToDLSteps c d B.profile

private theorem vectorRelControlSteps_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (vectorRelControlSteps c d t) :=
  seqTime_mono
    (seqTime_mono (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h))
      ((gluePoly_mono_right c d).add (prepareSteps_mono c d t)))
    (gluePoly_mono_right c d)

private theorem vectorRelControlSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    vectorRelControlSteps c d t m ≤ vectorRelControlSteps c' d' t' m :=
  seqTime_le
    (seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
      (fun _ => Nat.add_le_add (gluePoly_mono hc hd le_rfl) (prepareSteps_le hc hd ht _))
      ((gluePoly_mono_right c' d').add (prepareSteps_mono c' d' t')))
    (fun _ => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c' d') m

/-- `ipaStepToDLSteps` is monotone. -/
theorem ipaStepToDLSteps_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (ipaStepToDLSteps c d t) :=
  vectorRelControlSteps_mono c d (keepPrepPostSteps c d t)

/-- Pointwise dominance of `ipaStepToDLSteps` in `(c, d)` and `t`. -/
theorem ipaStepToDLSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : ipaStepToDLSteps c d t m ≤ ipaStepToDLSteps c' d' t' m :=
  vectorRelControlSteps_le hc hd (keepPrepPostSteps_le hc hd ht) m

/-- `ipaStepToDLSteps` preserves polynomial boundedness. -/
theorem polynomiallyBounded_ipaStepToDLSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) :
    Cslib.PolynomiallyBounded (ipaStepToDLSteps c d t) :=
  polynomiallyBounded_vectorRelControlSteps (polynomiallyBounded_keepPrepPostSteps ht)

private noncomputable def ipaStepVecAdapter (k : ℕ → ℕ) (A : F.IPAStepAdversary) :
    F.VectorRelAdversary := fun n inp => do
  let gw := ipaGensFromList (2 ^ (k n + 1)) inp.2
  let tr ← A n (inp.1, gw)
  return (F.ipaExtractStepWord inp.1
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
    ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩

private theorem ipaStepVecAdapter_prep {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × F.Desc × List (List Bool) =>
        (p.1, (p.2.1, ipaGensFromList (2 ^ (k p.1 + 1)) p.2.2)))
      (encProd encUnary (encProd F.encDesc (encList encBits)))
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  realize_ppt [ipaGensFromList]

private theorem ipaStepVecAdapter_post :
    ComputableInPolyTime
      (fun r : F.Desc × IPAStepTranscriptWord =>
        (F.ipaExtractStepWord r.1
          (r.2.challenges.getD 0 0) (r.2.challenges.getD 1 0)
          (r.2.challenges.getD 2 0) (r.2.challenges.getD 3 0)
          (r.2.witnesses.getD 0 ⟨[], []⟩) (r.2.witnesses.getD 1 ⟨[], []⟩)
          (r.2.witnesses.getD 2 ⟨[], []⟩) (r.2.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
          ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩)
      (encProd F.encDesc encIPAStepTranscriptWord) encVectorRelWord := by
  have _ := F.computableInPolyTime_ipaExtractStepWord
    (enc := encProd F.encDesc encIPAStepTranscriptWord)
    (d := fun r => r.1) (x0 := fun r => r.2.challenges.getD 0 0)
    (x1 := fun r => r.2.challenges.getD 1 0) (x2 := fun r => r.2.challenges.getD 2 0)
    (x3 := fun r => r.2.challenges.getD 3 0)
    (w0 := fun r => r.2.witnesses.getD 0 ⟨[], []⟩)
    (w1 := fun r => r.2.witnesses.getD 1 ⟨[], []⟩)
    (w2 := fun r => r.2.witnesses.getD 2 ⟨[], []⟩)
    (w3 := fun r => r.2.witnesses.getD 3 ⟨[], []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem exists_withinVectorRelControl_ipaStepVecAdapter {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kVec sVec c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinVectorRelControl n (keepPrepPostControlProfile kVec sVec c d B)
          (F.ipaStepVecAdapter k A) := by
  have hkeep : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
      (encProd encUnary (encProd F.encDesc (encList encBits))) F.encDesc := by realize_ppt
  obtain ⟨kVec, sVec, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_keepPrepPost hkeep (F.ipaStepVecAdapter_prep hk)
      F.ipaStepVecAdapter_post
  refine ⟨kVec, sVec, c, d, hc, hd, fun n B A hA => (hlift n B _ hA).congr fun p => ?_⟩
  simp only [ipaStepVecAdapter, ProbComp.eval_bind, ProbComp.eval_pure]

/-- **Finite-control single-step IPA reduction.** Fixed reduction overheads `(kGlue, sGlue, c, d)`
independent of `A`, `B`, and `n` lift any `WithinIPAStepControl` bound on `A` through
`F.ipaStepToDLAdversary k A`. -/
theorem exists_withinDiscreteLogControl_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.IPAStepAdversary),
        F.WithinIPAStepControl n B A →
        F.WithinDiscreteLogControl n (ipaStepToDLControlProfile kGlue sGlue c d B)
          (F.ipaStepToDLAdversary k A) := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  have hlen : ComputableInPolyTime (fun n => 2 * 2 ^ (k n + 1) + 1) encUnary encUnary := by
    polytime
  obtain ⟨kVec, sVec, cv, dv, hcv, hdv, hvec⟩ :=
    F.exists_withinVectorRelControl_ipaStepVecAdapter hk
  obtain ⟨kDL, sDL, cd, dd, hcd, hdd, hdl⟩ :=
    F.exists_withinControlProfile_vectorRelationToDLAdversary hlen
  let c := cv + cd
  let d := dv + dd
  refine ⟨kVec + kDL, sVec + sDL, c, d, by omega, by omega, fun n B A hA => ?_⟩
  refine ((hdl n _ _ (hvec n B A hA)).mono
    (by dsimp [ipaStepToDLControlProfile, vectorRelControlProfile, keepPrepPostControlProfile]
        omega)
    (by dsimp [ipaStepToDLControlProfile, vectorRelControlProfile, keepPrepPostControlProfile]
        omega)
    fun _ => vectorRelControlSteps_le (by omega) (by omega)
      (keepPrepPostSteps_le (by omega) (by omega) (fun _ => le_rfl)) _).congr fun p => ?_
  exact (F.eval_ipaStepToDLAdversary k A p.1 p.2).symm

/-- **Concrete single-step 4-transcript soundness transfer.** Any `Game.SuccWithin` bound on
`discreteLogGame` with error surface `εDL` transfers concretely to `ipaStepSoundGame` with
lifted finite-control profile `ipaStepToDLControlProfile` and slack `ipaStepSlack n (m n) k`. -/
theorem ipaStepSound_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {k m : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.ipaStepSoundGame setup k) (WithinIPAStepControl F)
        fun n B => εDL n (ipaStepToDLControlProfile kGlue sGlue c d B) +
          ipaStepSlack n (m n) k := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    F.exists_withinDiscreteLogControl_ipaStepToDLAdversary hk
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hbd := F.succProbability_ipaStepSoundGame_le setup k A n (m n) (hm0 n) (hm n)
  have hdl := NNReal.coe_le_coe.mpr (hdlog n _ (F.ipaStepToDLAdversary k A) (hlift n B A hA))
  rw [← NNReal.coe_le_coe]
  have hslack : (ipaStepSlack n (m n) k : ℝ) =
      (((2 * 2 ^ (k n + 1) + 1) * (2 * 2 ^ (k n + 1) + 4) / 2 + 1 : ℕ) : ℝ) / (m n : ℝ) +
        3 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n := by
    have hadd : 2 * 2 ^ (k n + 1) + 1 + 3 = 2 * 2 ^ (k n + 1) + 4 := by omega
    simp only [ipaStepSlack, hadd]
    push_cast
    rfl
  rw [NNReal.coe_add, hslack]
  linarith

/-- Recover asymptotic single-step 4-transcript soundness from `WithinDiscreteLogControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem negligible_ipaStepSound_of_controlWithin {setup : ℕ → PMF F.Desc}
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) :=
  (F.discreteLog_of_controlWithin hdlog hneg).negligible_ipaStepSoundGame hk hA

/-! ## Finite-control 1-round (`2 → 1`) tree-forking extraction -/

/-- Step schedule lifting a 1-round prover profile `(tc, tr)` through `proverToStepAdversary`. -/
@[expose] def proverToStepSteps (c d : ℕ) (tc tr : ℕ → ℕ) : ℕ → ℕ :=
  let step := keepPrepPostSteps c d tr
  seqTime (keepPrepSteps c d tc)
    (seqTime (gluePoly c d) (seqTime (seqTime step (seqTime step (seqTime step step)))
      (gluePoly c d)))

/-- Finite-control profile lifted from `IPARound1ControlProfile` through `proverToStepAdversary`. -/
@[expose] def proverToStepControlProfile (kGlue sGlue c d : ℕ)
    (B : IPARound1ControlProfile) : ControlProfile where
  tapes := B.commit.tapes + 4 * B.respond.tapes + kGlue
  states := B.commit.states + 4 * B.respond.states + sGlue
  profile := proverToStepSteps c d B.commit.profile B.respond.profile

/-- Combined finite-control profile lifted from `IPARound1ControlProfile` through
`ipaStepToDLAdversary ∘ proverToStepAdversary`. -/
@[expose] def ipaTreeExtractControlProfile (kGlue sGlue c d : ℕ)
    (B : IPARound1ControlProfile) : ControlProfile where
  tapes := B.commit.tapes + 4 * B.respond.tapes + kGlue
  states := B.commit.states + 4 * B.respond.states + sGlue
  profile := ipaStepToDLSteps c d (proverToStepSteps c d B.commit.profile B.respond.profile)

/-- Monotonicity of `proverToStepSteps c d tc tr`. -/
theorem proverToStepSteps_mono (c d : ℕ) (tc tr : ℕ → ℕ) :
    Monotone (proverToStepSteps c d tc tr) :=
  let hs := keepPrepPostSteps_mono c d tr
  seqTime_mono (keepPrepSteps_mono c d tc)
    (seqTime_mono (gluePoly_mono_right c d)
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs)))
        (gluePoly_mono_right c d)))

/-- Pointwise dominance of `proverToStepSteps` in `(c, d)` and `(tc, tr)`. -/
theorem proverToStepSteps_le {c d c' d' : ℕ} {tc tr tc' tr' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (htc : ∀ m, tc m ≤ tc' m) (htr : ∀ m, tr m ≤ tr' m) (m : ℕ) :
    proverToStepSteps c d tc tr m ≤ proverToStepSteps c' d' tc' tr' m :=
  let hs := keepPrepPostSteps_mono c' d' tr'
  let hsl := keepPrepPostSteps_le hc hd htr
  let hg := gluePoly_mono_right c' d'
  let hgl := fun k => gluePoly_mono hc hd (le_refl k)
  seqTime_le (keepPrepSteps_le hc hd htc)
    (seqTime_le hgl
      (seqTime_le (seqTime_le hsl (seqTime_le hsl (seqTime_le hsl hsl hs) (seqTime_mono hs hs))
        (seqTime_mono hs (seqTime_mono hs hs))) hgl hg)
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs))) hg))
    (seqTime_mono hg
      (seqTime_mono (seqTime_mono hs (seqTime_mono hs (seqTime_mono hs hs))) hg)) m

/-- `proverToStepSteps` preserves polynomial boundedness whenever `tc` and `tr` are polynomially
bounded. -/
theorem polynomiallyBounded_proverToStepSteps {c d : ℕ} {tc tr : ℕ → ℕ}
    (htc : Cslib.PolynomiallyBounded tc) (htr : Cslib.PolynomiallyBounded tr) :
    Cslib.PolynomiallyBounded (proverToStepSteps c d tc tr) :=
  let hs := polynomiallyBounded_keepPrepPostSteps (c := c) (d := d) htr
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime (polynomiallyBounded_keepPrepSteps htc)
    (polynomiallyBounded_seqTime hg
      (polynomiallyBounded_seqTime
        (polynomiallyBounded_seqTime hs (polynomiallyBounded_seqTime hs
          (polynomiallyBounded_seqTime hs hs)))
        hg))

private abbrev Round1ForkState (F : PrimeOrderGroupFamily) :=
  ((ℕ × F.Desc × IPAGensWord) × (List Bool × IPARoundWord × List Bool)) ×
    (List ℕ × List IPAWitnessWord)

private def encRound1ForkState (F : PrimeOrderGroupFamily) :
    Round1ForkState F ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)))
    (encProd (encList encNat) (encList encIPAWitnessWord))

private noncomputable def forkRespondStep (P : F.IPARound1Prover)
    (st : Round1ForkState F) : ProbComp (Round1ForkState F) := do
  let w ← P.respond st.1.1.1 st.1.1.2 st.1.2.2.2 (st.2.1.getD st.2.2.length 0)
  return (st.1, st.2.1, st.2.2 ++ [w])

private theorem proverToStep_respond_prep :
    ComputableInPolyTime
      (fun st : Round1ForkState F =>
        (st.1.1, (st.1.2.2.2, st.2.1.getD st.2.2.length 0)))
      (encRound1ForkState F)
      (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) (encProd encBits encNat)) := by
  dsimp only [encRound1ForkState]; realize_ppt

private theorem proverToStep_respond_post :
    ComputableInPolyTime
      (fun p : Round1ForkState F × IPAWitnessWord => (p.1.1, p.1.2.1, p.1.2.2 ++ [p.2]))
      (encProd (encRound1ForkState F) encIPAWitnessWord) (encRound1ForkState F) := by
  dsimp only [encRound1ForkState]; realize_ppt

/-- **Finite-control 1-round (`2 → 1`) prover-forking lift.** Fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `P`, `B`, and `n` lift any `WithinIPARound1Control` prover
profile through `F.proverToStepAdversary P`. -/
theorem exists_withinIPAStepControl_proverToStepAdversary :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        F.WithinIPAStepControl n (proverToStepControlProfile kGlue sGlue c d B)
          (F.proverToStepAdversary P) := by
  let EIn := encProd encUnary (encProd F.encDesc encIPAGensWord)
  let EC := encProd EIn (encProd encBits (encProd encIPARoundWord encBits))
  obtain ⟨kc, sc, cc, dc, _, _, hc⟩ := ControlTime.exists_keepPrep_controlTime
    (ComputableInPolyTime.of_eq (f := id) (encIn := EIn) fun _ => rfl)
    (ComputableInPolyTime.of_eq (f := id) (encIn := EIn) fun _ => rfl)
  have hsamp : IsPPTOn EC (encRound1ForkState F) (fun z =>
      let q := F.order z.1.2.1
      (fun xs => (z, [xs.getD 0 0 % q, xs.getD 1 0 % q,
        xs.getD 2 0 % q, xs.getD 3 0 % q], ([] : List IPAWitnessWord))) <$>
        OracleComp.replicate 4 (F.sampleNonzeroExp z.1.1 z.1.2.1)) := by
    dsimp only [EC, encRound1ForkState]; realize_ppt
  obtain ⟨ks, ss, cs, ds, _, _, hs⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  obtain ⟨kr, sr, cr, dr, _, _, hr⟩ := ControlTime.exists_keepPrepPost_controlTime
    (ComputableInPolyTime.of_eq (f := id) (encIn := encRound1ForkState F) fun _ => rfl)
    F.proverToStep_respond_prep F.proverToStep_respond_post
  have hfin : ComputableInPolyTime
      (fun st : Round1ForkState F =>
        (⟨st.1.2.1, st.1.2.2.1, st.2.1, st.2.2⟩ : IPAStepTranscriptWord))
      (encRound1ForkState F) encIPAStepTranscriptWord := by
    dsimp only [encRound1ForkState]; realize_ppt
  obtain ⟨kf, sf, cf, df, _, _, hfinC⟩ := exists_pure_controlTime hfin
  let c := cc + cs + cr + cf
  let d := dc + ds + dr + df
  refine ⟨kf + ((kr + kr + kr + kr + 6) + (ks + kc + 2) + 2) + 2,
    sc + ss + (sr + sr + sr + sr + 3 * compOverheadStates) + sf + 3 * compOverheadStates,
    c, d, by omega, by omega, fun n B P hP => ?_⟩
  let step := keepPrepPostSteps c d B.respond.profile
  have hstep : Monotone step := keepPrepPostSteps_mono c d B.respond.profile
  have hr1 : ComputesInControlTimeOn (encRound1ForkState F) (encRound1ForkState F)
      (B.respond.tapes + kr) (B.respond.states + sr)
      (fun st => step (encRound1ForkState F st).length) (F.forkRespondStep P) :=
    ((hr hP.2).mono le_rfl le_rfl fun _ =>
      keepPrepPostSteps_le (by omega) (by omega) (fun _ => le_rfl) _).congr fun _ => rfl
  have h4 := (hr1.bind_seqTime hstep hr1)
  have h4' := hr1.bind_seqTime (seqTime_mono hstep (seqTime_mono hstep hstep))
    (hr1.bind_seqTime (seqTime_mono hstep hstep) h4)
  have hfin' : ComputesInControlTimeOn (encRound1ForkState F) encIPAStepTranscriptWord kf sf
      (fun st => gluePoly c d (encRound1ForkState F st).length) _ :=
    hfinC.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hF := h4'.bind_seqTime (gluePoly_mono_right c d) hfin'
  have hs' : ComputesInControlTimeOn EC (encRound1ForkState F) ks ss
      (fun z => gluePoly c d (EC z).length) _ :=
    hs.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have hmF := seqTime_mono (seqTime_mono hstep (seqTime_mono hstep (seqTime_mono hstep hstep)))
    (gluePoly_mono_right c d)
  have hc' : ComputesInControlTimeOn EIn EC (B.commit.tapes + kc) (B.commit.states + sc)
      (fun x => keepPrepSteps c d B.commit.profile (EIn x).length) _ :=
    (hc hP.1).mono le_rfl le_rfl fun _ => keepPrepSteps_le (by omega) (by omega) (fun _ => le_rfl) _
  have hcsF := hc'.bind_seqTime (seqTime_mono (gluePoly_mono_right c d) hmF)
    (hs'.bind_seqTime hmF hF)
  refine (hcsF.mono (by dsimp [proverToStepControlProfile]; omega)
    (by dsimp [proverToStepControlProfile]; omega) fun _ => by
      dsimp only [proverToStepControlProfile, proverToStepSteps, step]; exact le_rfl).congr
    fun _ => ?_
  simp only [proverToStepAdversary, forkRespondStep, pmf_norm, Function.comp_def, id_eq,
    List.length_nil, List.length_cons, List.getD_cons_zero, List.getD_cons_succ,
    List.nil_append, List.cons_append]

/-- **Concrete 1-round tree-extraction failure bound.** Any `Game.SuccWithin` bound on
`discreteLogGame` transfers concretely to `ipaTreeExtractFailGame` at
`ipaTreeExtractControlProfile` with slack `ipaStepSlack n (m n) (fun _ => 0)`. -/
theorem ipaTreeExtractFail_succWithin_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (F.ipaTreeExtractFailGame setup) (WithinIPARound1Control F)
        fun n B => εDL n (ipaTreeExtractControlProfile kGlue sGlue c d B) +
          ipaStepSlack n (m n) (fun _ => 0) := by
  obtain ⟨kDL, sDL, cDL, dDL, _, _, hstepDL⟩ :=
    F.exists_withinDiscreteLogControl_ipaStepToDLAdversary (k := fun _ => 0) (.const 1)
  obtain ⟨kP, sP, cP, dP, _, _, hprov⟩ := F.exists_withinIPAStepControl_proverToStepAdversary
  let c := cDL + cP
  let d := dDL + dP
  refine ⟨kP + kDL, sP + sDL, c, d, by omega, by omega, fun n B P hP => ?_⟩
  rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  have hdlCtrl : F.WithinDiscreteLogControl n
      (ipaTreeExtractControlProfile (kP + kDL) (sP + sDL) c d B)
      (F.ipaStepToDLAdversary (fun _ => 0) (F.proverToStepAdversary P)) :=
    (hstepDL n _ _ (hprov n B P hP)).mono
      (by
        dsimp [ipaTreeExtractControlProfile, ipaStepToDLControlProfile, proverToStepControlProfile]
        omega)
      (by
        dsimp [ipaTreeExtractControlProfile, ipaStepToDLControlProfile, proverToStepControlProfile]
        omega)
      fun _ => ipaStepToDLSteps_le (by omega) (by omega)
        (proverToStepSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl)) _
  have hbd := F.succProbability_ipaStepSoundGame_le setup (fun _ => 0)
    (F.proverToStepAdversary P) n (m n) (hm0 n) (hm n)
  have hdl := NNReal.coe_le_coe.mpr (hdlog n _ _ hdlCtrl)
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  have hslack : (ipaStepSlack n (m n) (fun _ => 0) : ℝ) =
      (21 : ℝ) / (m n : ℝ) + 15 / (2 : ℝ) ^ n := by
    simp only [ipaStepSlack]
    norm_num
  have hpow :
      (((2 * 2 ^ (0 + 1) + 1) * (2 * 2 ^ (0 + 1) + 4) / 2 + 1 : ℕ) : ℝ) / (m n : ℝ) +
        3 * (2 * (2 : ℝ) ^ (0 + 1) + 1) / (2 : ℝ) ^ n =
      (21 : ℝ) / (m n : ℝ) + 15 / (2 : ℝ) ^ n := by
    norm_num
  rw [hslack]
  linarith

/-- **Concrete target-predicated 1-round (`2 → 1`) finite-control knowledge extraction bound.**
For any `Game.SuccWithin` discrete-log bound `εDL` and target predicate `Q`, every finite-control
prover `P` under `B` satisfies `(ε_accept n)^4 ≤ succProb(ipaExtractSuccGame) + εDL(n, B_DL) +
ipaStepSlack(n, m, 0) + ipaRound1Slack(n, m)`. -/
theorem pow_four_ipaRound1AcceptOn_le_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ Bmap : IPARound1ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.commit.profile → PolynomiallyBounded B.respond.profile →
        PolynomiallyBounded (Bmap B).profile) ∧
      ∀ (Q : F.Desc → IPAGensWord → List Bool → Prop)
        (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤
          Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) +
            εDL n (Bmap B) + ipaStepSlack n (m n) (fun _ => 0) + ipaRound1Slack n (m n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hfail⟩ :=
    F.ipaTreeExtractFail_succWithin_of_control (fun n => lt_trans Nat.zero_lt_one (hm1 n)) hm hdlog
  refine ⟨ipaTreeExtractControlProfile kGlue sGlue c d, fun B hc hr => ?_, fun Q n B P hP => ?_⟩
  · exact polynomiallyBounded_ipaStepToDLSteps (polynomiallyBounded_proverToStepSteps hc hr)
  · have h4 :=
      F.pow_four_succProbability_ipaRound1AcceptGameOn_le setup Q P n (m n) (hm1 n) (hm n)
    have hf := NNReal.coe_le_coe.mpr (hfail n B P hP)
    have hm_sub : (((m n - 1 : ℕ) : ℝ≥0) : ℝ) = (m n : ℝ) - 1 := by
      have := hm1 n
      rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have hrslack : (ipaRound1Slack n (m n) : ℝ) =
        12 / ((m n : ℝ) - 1) + 4 / (2 : ℝ) ^ n := by
      simp only [ipaRound1Slack, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow,
        hm_sub]
    rw [NNReal.coe_add] at hf
    rw [hrslack]
    linarith

/-- **Concrete 1-round (`2 → 1`) finite-control knowledge extraction bound.** For any
`Game.SuccWithin` discrete-log bound `εDL`, every finite-control prover `P` under `B` satisfies
`(ε_accept n)^4 ≤ succProb(ipaTreeExtractSuccGame n) + εDL(n, B_DL) + ipaStepSlack(n, m, 0) +
ipaRound1Slack(n, m)`. -/
theorem pow_four_ipaRound1Accept_le_of_control {setup : ℕ → PMF F.Desc}
    {m : ℕ → ℕ} (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL) :
    ∃ Bmap : IPARound1ControlProfile → ControlProfile,
      (∀ B, PolynomiallyBounded B.commit.profile → PolynomiallyBounded B.respond.profile →
        PolynomiallyBounded (Bmap B).profile) ∧
      ∀ (n : ℕ) (B : IPARound1ControlProfile) (P : F.IPARound1Prover),
        F.WithinIPARound1Control n B P →
        (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
          Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
            εDL n (Bmap B) + ipaStepSlack n (m n) (fun _ => 0) + ipaRound1Slack n (m n) := by
  obtain ⟨Bmap, hpoly, hbd⟩ := F.pow_four_ipaRound1AcceptOn_le_of_control hm1 hm hdlog
  exact ⟨Bmap, hpoly, fun n B P hP => hbd (fun _ _ _ => True) n B P hP⟩

/-- Recover asymptotic target-predicated 1-round (`2 → 1`) knowledge extraction under
finite-control `DiscreteLog`. -/
theorem succProbability_ipaRound1AcceptOn_pow_four_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    (Q : F.Desc → IPAGensWord → List Bool → Prop)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) + ν n :=
  (F.discreteLog_of_controlWithin hdlog hneg).succProbability_ipaRound1AcceptGameOn_pow_four_le Q hP

/-- Recover asymptotic 1-round (`2 → 1`) knowledge extraction under finite-control `DiscreteLog`. -/
theorem succProbability_ipaRound1Accept_pow_four_of_controlWithin {setup : ℕ → PMF F.Desc}
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n :=
  F.succProbability_ipaRound1AcceptOn_pow_four_of_controlWithin hdlog hneg (fun _ _ _ => True) hP

/-! ## Sharpness and impossibility witnesses -/

/-- Unconditional single-step adversary emitting `P = 0`, `(L, R) = (0, 0)`, challenges
`[1, 2, 3, 4]`, and witnesses `([1], [0]), ([2], [0]), ([3], [0]), ([0], [0])`. -/
@[expose] def zeroGensStepAdversary (_ : ℕ) (input : F.Desc × IPAGensWord) :
    ProbComp IPAStepTranscriptWord :=
  let zero := F.encode input.1 0
  return ⟨zero, ⟨zero, zero⟩, [1, 2, 3, 4],
    [⟨[1], [0]⟩, ⟨[2], [0]⟩, ⟨[3], [0]⟩, ⟨[0], [0]⟩]⟩

/-- `F.zeroGensStepAdversary` is uniform strict PPT. -/
theorem isPPT_zeroGensStepAdversary : IPAStepAdversary.IsPPT F F.zeroGensStepAdversary := by
  dsimp only [IPAStepAdversary.IsPPT, zeroGensStepAdversary]
  realize_ppt

private def zeroGensStepChallenges (q : ℕ) [Fact q.Prime] (hq11 : 11 ≤ q) :
    Fin 4 → (ZMod q)ˣ :=
  fun j => Units.mk0 ((j.val + 1 : ℕ) : ZMod q) fun h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (Nat.succ_pos j.val) h
    omega

private lemma zeroGensStep_sq_pairwise {q : ℕ} [Fact q.Prime] (hq11 : 11 ≤ q) :
    Pairwise (fun i j =>
      (zeroGensStepChallenges q hq11 i).val ^ 2 ≠
        (zeroGensStepChallenges q hq11 j).val ^ 2) := by
  intro i j hij heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · have hq := Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub (j.val + 1 : ℤ)
      (i.val + 1 : ℤ) q).mp (by simpa [zeroGensStepChallenges] using h.symm))
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hq; omega
  · have h0 : ((i.val + j.val + 2 : ℕ) : ZMod q) = 0 := by
      have := congrArg (· + ((j.val + 1 : ℕ) : ZMod q)) h
      simp only [zeroGensStepChallenges, Units.val_mk0, neg_add_cancel] at this
      rw [show ((i.val + j.val + 2 : ℕ) : ZMod q) =
        (((i.val + 1 : ℕ) : ZMod q) + ((j.val + 1 : ℕ) : ZMod q)) by push_cast; ring, this]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0; omega

/-- Under without-replacement non-identity generator sampling, `F.zeroGensStepAdversary` never
wins `ipaStepSoundGame` (`succProbability = 0` on every setup and every security parameter `n`). -/
theorem succProbability_ipaStepSoundGame_zeroGensStepAdversary_eq_zero (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0) F.zeroGensStepAdversary n) = 0 := by
  classical
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ipaStepSoundGame, zeroGensStepAdversary] with ⟨d, _, gw, hgw, rfl⟩
  rw [decide_eq_false_iff_not]
  rintro ⟨gens, hgens, ⟨P, rnd, x, hx, hP, hR, _, _, hch, _, hver⟩, _⟩
  by_cases h11 : 11 ≤ F.order d
  · have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    obtain ⟨gens', hgens', hg, _⟩ := F.mem_support_ipaSampleGensWord n d 2 (by omega) hgw
    obtain rfl : gens = gens' := F.toWord_injective d 2 (hgens.trans hgens')
    have hP0 : P = 0 := (F.encode_injective d hP).symm
    have hL0 : rnd.L = 0 := (F.encode_injective d (congrArg IPARoundWord.leftCommit hR)).symm
    have hR0 : rnd.R = 0 := (F.encode_injective d (congrArg IPARoundWord.rightCommit hR)).symm
    have hx0 : ((x 0 : (ZMod (F.order d))ˣ) : ZMod (F.order d)) = 1 := by
      simpa using (hch 0).symm
    have hx1 : ((x 1 : (ZMod (F.order d))ˣ) : ZMod (F.order d)) = 2 := by
      simpa using (hch 1).symm
    have h2nz : (2 : ZMod (F.order d)) ≠ 0 := by
      simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) h11 1).ne_zero
    have h3nz : (3 : ZMod (F.order d)) ≠ 0 := by
      simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) h11 2).ne_zero
    have heq0 : gens.g 0 + gens.g 1 = 0 := by
      simpa [ipaCommit, dotProduct, Fin.sum_univ_one, ipaFoldGenerators, ipaFoldTarget, hP0, hL0,
        hR0, leftHalf, rightHalf, leftIdx, rightIdx, wordToWitness, Units.val_inv_eq_inv_val,
        hx0] using hver 0
    have heq1 : gens.g 0 + (4 : ZMod (F.order d)) • gens.g 1 = 0 := by
      have h1' : (2 : ZMod (F.order d)) • ((2 : ZMod (F.order d))⁻¹ • gens.g 0 +
          (2 : ZMod (F.order d)) • gens.g 1) = 0 := by
        simpa [ipaCommit, dotProduct, Fin.sum_univ_one, ipaFoldGenerators, ipaFoldTarget, hP0, hL0,
          hR0, leftHalf, rightHalf, leftIdx, rightIdx, wordToWitness, Units.val_inv_eq_inv_val,
          hx1] using hver 1
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h2nz, one_smul] at h1'
      simpa [show (2 : ZMod (F.order d)) * 2 = 4 by norm_num] using h1'
    have h3g1 : (3 : ZMod (F.order d)) • gens.g 1 = 0 := by
      have hsub := congrArg₂ (· - ·) heq1 heq0
      rw [sub_self, add_sub_add_left_eq_sub] at hsub
      have hsub' : ((4 : ZMod (F.order d)) - 1) • gens.g 1 = 0 := by
        rwa [sub_smul, one_smul]
      simpa [show (4 : ZMod (F.order d)) - 1 = 3 by norm_num] using hsub'
    exact (hg 1).1 (by
      have h := congrArg ((3 : ZMod (F.order d))⁻¹ • ·) h3g1
      rwa [smul_smul, inv_mul_cancel₀ h3nz, one_smul, smul_zero] at h)
  · have hle7 : F.order d ≤ 7 := by
      by_contra hgt
      have hp := F.prime_order d
      rcases (by omega : F.order d = 8 ∨ F.order d = 9 ∨ F.order d = 10) with h | h | h <;>
        exact absurd (h ▸ hp) (by decide)
    exact four_distinct_sq_false_of_prime_le_seven (F.prime_order d) hle7 x hx

private def smallOrderA3 (q η υ : ℕ) : ℕ :=
  if (η + υ) % q = 0 then 2 else 1

private def smallOrderB3 (d : F.Desc) (γ η υ : ℕ) : ℕ :=
  let q := F.order d
  if (η + υ) % q = 0 then ((q - (2 * γ) % q) * invModNat q υ) % q
  else ((q - γ) * invModNat q ((η + υ) % q)) % q

private def smallOrderStepTranscript (M : ℕ) (d : F.Desc) (gw : IPAGensWord) :
    IPAStepTranscriptWord :=
  let q := F.order d
  let eg0 := ofBits (F.findExpAux d (gw.g.getD 0 []) M)
  let eg1 := ofBits (F.findExpAux d (gw.g.getD 1 []) M)
  let eh0 := ofBits (F.findExpAux d (gw.h.getD 0 []) M)
  let eh1 := ofBits (F.findExpAux d (gw.h.getD 1 []) M)
  let eu := ofBits (F.findExpAux d gw.u M)
  let γ := (invModNat q 4 * eg0 + 4 * eg1) % q
  let η := (4 * eh0 + invModNat q 4 * eh1) % q
  let υ := eu % q
  let zero := F.encode d 0
  ⟨zero, ⟨zero, zero⟩, [1, 2, 3, 4],
    [⟨[0], [0]⟩, ⟨[0], [0]⟩, ⟨[0], [0]⟩, ⟨[smallOrderA3 q η υ], [F.smallOrderB3 d γ η υ]⟩]⟩

/-- Bounded-order single-step IPA soundness adversary: recovers discrete logarithms of the sampled
generators up to order `M` and forges an inconsistent 4-transcript fork on `(P, L, R) = (0, 0, 0)`
with challenges `[1, 2, 3, 4]`. -/
def smallOrderStepAdversary (M : ℕ) (_ : ℕ) (input : F.Desc × IPAGensWord) :
    ProbComp IPAStepTranscriptWord :=
  return F.smallOrderStepTranscript M input.1 input.2

/-- `F.smallOrderStepAdversary M` is uniform strict PPT for every fixed bound `M : ℕ`. -/
theorem isPPT_smallOrderStepAdversary (M : ℕ) :
    IPAStepAdversary.IsPPT F (F.smallOrderStepAdversary M) := by
  let EIn := encProd encUnary (encProd F.encDesc encIPAGensWord)
  have hd : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => p.2.1) EIn F.encDesc := by
    dsimp only [EIn]
    realize_ppt
  have ha3 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => smallOrderA3 x.1 x.2.1 x.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
    realize_ppt [smallOrderA3]
  have hb3 : ComputableInPolyTime
      (fun x : F.Desc × ℕ × ℕ × ℕ => F.smallOrderB3 x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd F.encDesc (encProd encNat (encProd encNat encNat))) encNat := by
    realize_ppt [smallOrderB3]
  have hγ : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
      (invModNat (F.order p.2.1) 4 * ofBits (F.findExpAux p.2.1 (p.2.2.g.getD 0 []) M) +
        4 * ofBits (F.findExpAux p.2.1 (p.2.2.g.getD 1 []) M)) % F.order p.2.1) EIn encNat := by
    dsimp only [EIn]
    realize_ppt
  have hη : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
      (4 * ofBits (F.findExpAux p.2.1 (p.2.2.h.getD 0 []) M) +
        invModNat (F.order p.2.1) 4 * ofBits (F.findExpAux p.2.1 (p.2.2.h.getD 1 []) M)) %
        F.order p.2.1) EIn encNat := by
    dsimp only [EIn]
    realize_ppt
  have hυ : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
      ofBits (F.findExpAux p.2.1 p.2.2.u M) % F.order p.2.1) EIn encNat := by
    dsimp only [EIn]
    realize_ppt
  have _ := ha3.comp ((by dsimp only [EIn]; realize_ppt : ComputableInPolyTime
    (fun p : ℕ × F.Desc × IPAGensWord => F.order p.2.1) EIn encNat).prod (hη.prod hυ))
  have _ := hb3.comp (hd.prod (hγ.prod (hη.prod hυ)))
  dsimp only [IPAStepAdversary.IsPPT, smallOrderStepAdversary, smallOrderStepTranscript]
  realize_ppt

private lemma smallOrderStep_verifies (d : F.Desc) {M : ℕ} (hq11 : 11 ≤ F.order d)
    (hM : F.order d ≤ M) (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (hu : gens.u ≠ 0) :
    let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let trW := F.smallOrderStepTranscript M d (gens.toWord F d)
    ((wordToWitness (F.order d) 1 (trW.witnesses.getD 3 ⟨[], []⟩)).a 0 ≠ 0) ∧
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators (k := 0) gens (zeroGensStepChallenges (F.order d) hq11 j))
        (wordToWitness (F.order d) 1 (trW.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget (0 : F.Carrier d) ⟨0, 0⟩ (zeroGensStepChallenges (F.order d) hq11 j) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let f (w : List Bool) := ofBits (F.findExpAux d w M)
  set gw := gens.toWord F d
  have hget (i : Fin 2) : gw.g.getD i.val [] = F.encode d (gens.g i) ∧
      gw.h.getD i.val [] = F.encode d (gens.h i) := by fin_cases i <;> simp [gw, IPAGens.toWord]
  have hdl (x) : (f (F.encode d x) : ZMod (F.order d)) • F.generator d = x := by
    obtain ⟨α, rfl⟩ := F.smul_generator_surjective d x
    rw [F.ofBits_findExpAux_eq d α M (le_trans (ZMod.val_lt α).le hM)]
  have hinv4 : (invModNat (F.order d) 4 : ZMod (F.order d)) = (4 : ZMod (F.order d))⁻¹ := by
    simpa only [Nat.cast_ofNat] using invModNat_cast (q := F.order d) (x := 4)
      (by simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) hq11 3).ne_zero)
  have huυ : ((f gw.u % F.order d : ℕ) : ZMod (F.order d)) ≠ 0 := fun h =>
    hu ((hdl _).symm.trans (by simpa [gw, IPAGens.toWord] using congrArg (· • F.generator d) h))
  refine ⟨?_, fun j => ?_⟩
  · simp only [smallOrderStepTranscript, wordToWitness, smallOrderA3, Fin.val_zero,
      List.getD_cons_succ, List.getD_cons_zero]
    split_ifs
    · simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) hq11 1).ne_zero
    · simp
  · rcases eq_or_ne j 3 with rfl | hj
    · simp only [smallOrderStepTranscript, ipaCommit, dotProduct, Fin.sum_univ_one,
        ipaFoldGenerators, leftHalf, rightHalf, leftIdx, rightIdx, wordToWitness, ipaFoldTarget,
        Fin.val_zero, show (3 : Fin 4).val = 3 from rfl, Nat.pow_zero, zeroGensStepChallenges,
        Units.val_inv_eq_inv_val, Units.val_mk0, smul_zero, add_zero, Fin.mk_zero, Fin.mk_one,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [← hdl (gens.g 0), ← hdl (gens.g 1), ← hdl (gens.h 0), ← hdl (gens.h 1), ← hdl gens.u,
        ← (hget 0).1, ← (hget 1).1, ← (hget 0).2, ← (hget 1).2]
      simp only [smul_smul, ← add_smul]
      refine (zero_smul (ZMod (F.order d)) (F.generator d)) ▸ congrArg (· • F.generator d) ?_
      set γ := (invModNat (F.order d) 4 * f (gw.g.getD 0 []) + 4 * f (gw.g.getD 1 [])) % F.order d
      set η := (4 * f (gw.h.getD 0 []) + invModNat (F.order d) 4 * f (gw.h.getD 1 [])) % F.order d
      set υ := f gw.u % F.order d
      have hcast : (γ : ZMod (F.order d)) = (4 : ZMod (F.order d))⁻¹ * f (gw.g.getD 0 []) +
            4 * f (gw.g.getD 1 []) ∧
          (η : ZMod (F.order d)) = 4 * f (gw.h.getD 0 []) +
            (4 : ZMod (F.order d))⁻¹ * f (gw.h.getD 1 []) ∧
          (υ : ZMod (F.order d)) = f (F.encode d gens.u) := by
        simp [γ, η, υ, gw, IPAGens.toWord, ZMod.natCast_mod, hinv4]
      rw [show ((3 + 1 : ℕ) : ZMod (F.order d)) = 4 by norm_num, Fin.val_zero, Fin.val_one,
        ← hcast.1, ← hcast.2.1, ← hcast.2.2]
      dsimp only [smallOrderA3, smallOrderB3]
      split_ifs with hsum0
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _
            (F.prime_order d).pos).le, ZMod.natCast_self, zero_sub, invModNat_cast huυ,
          Nat.cast_ofNat, eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, ← ZMod.natCast_mod,
            hsum0, Nat.cast_zero] : (η : ZMod (F.order d)) + υ = 0)]
        field_simp [huυ]
        ring
      · have hηυ : (((η + υ) % F.order d : ℕ) : ZMod (F.order d)) ≠ 0 := fun h => hsum0
          (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (ZMod.natCast_mod _ _ ▸ h)))
        simp only [ZMod.natCast_mod, Nat.cast_mul,
          Nat.cast_sub (m := γ) (Nat.mod_lt _ (F.prime_order d).pos).le, ZMod.natCast_self,
          zero_sub, invModNat_cast hηυ, Nat.cast_add, Nat.cast_one]
        field_simp [show (η : ZMod (F.order d)) + υ ≠ 0 by simpa [ZMod.natCast_mod] using hηυ]
        ring
    · fin_cases j <;> first | exact absurd rfl hj | simp only [smallOrderStepTranscript, ipaCommit,
        dotProduct, Nat.pow_zero, Fin.sum_univ_one, wordToWitness, ipaFoldTarget, Fin.val_zero,
        List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, zero_smul, smul_zero, add_zero,
        mul_zero]

/-- **Bounded-order single-step IPA attack:** on any setup generating prime orders in `[11, M]`,
`F.smallOrderStepAdversary M` wins `F.ipaStepSoundGame setup (fun _ => 0)` with probability `1`
even over without-replacement nonzero distinct generators. -/
theorem succProbability_ipaStepSoundGame_smallOrderStepAdversary (setup : ℕ → PMF F.Desc) (M : ℕ)
    {n : ℕ} (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability (F.ipaStepSoundGame setup (fun _ => 0)
      (F.smallOrderStepAdversary M) n) = 1 := by
  classical
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [ipaStepSoundGame, smallOrderStepAdversary] with ⟨d, hd, gw, hgw, rfl⟩
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨gens, rfl, _, _, hu, _⟩ :=
    F.mem_support_ipaSampleGensWord n d 2 (Nat.le_trans (by decide) (hq11 d hd)) hgw
  obtain ⟨ha3, hver⟩ := F.smallOrderStep_verifies d (hq11 d hd) (hM d hd) gens hu
  set trW := F.smallOrderStepTranscript M d (gens.toWord F d)
  have hch (j : Fin 4) : (trW.challenges.getD j.val 0 : ZMod (F.order d)) =
      (zeroGensStepChallenges (F.order d) (hq11 d hd) j).val := by
    fin_cases j <;> simp [trW, smallOrderStepTranscript, zeroGensStepChallenges]
  have hws (j : Fin 4) : (trW.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ 0 ∧
      (trW.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ 0 := by
    fin_cases j <;> simp [trW, smallOrderStepTranscript]
  refine decide_eq_true ⟨gens, rfl, ⟨0, ⟨0, 0⟩, zeroGensStepChallenges (F.order d) (hq11 d hd),
    zeroGensStep_sq_pairwise (hq11 d hd), rfl, rfl, rfl, rfl, hch, hws, hver⟩, ?_⟩
  rw [F.ipaStepSound_relation_iff_not_exists_witness d gens 0 ⟨0, 0⟩ _
    (zeroGensStep_sq_pairwise (hq11 d hd)) trW hch hws hver]
  rintro ⟨w, _, hw⟩
  have hnz (j : Fin 4) : ((j.val + 1 : ℕ) : ZMod (F.order d)) ≠ 0 := by
    simpa [zeroGensStepChallenges] using (zeroGensStepChallenges (F.order d) (hq11 d hd) j).ne_zero
  have heq (j : Fin 4) : ((j.val + 1 : ℕ) : ZMod (F.order d)) ^ 2 * w.a 0 + w.a 1 =
      ((j.val + 1 : ℕ) : ZMod (F.order d)) *
        (wordToWitness (F.order d) 1 (trW.witnesses.getD j.val ⟨[], []⟩)).a 0 := by
    have hj := congrArg (fun u => ((j.val + 1 : ℕ) : ZMod (F.order d)) * u.a 0) (hw j).symm
    simp only [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx, zeroGensStepChallenges,
      Units.val_inv_eq_inv_val, Units.val_mk0, Fin.val_zero, Nat.pow_zero, add_zero, Fin.mk_zero,
      Fin.mk_one, mul_add, ← mul_assoc, mul_inv_cancel₀ (hnz j), one_mul] at hj
    linear_combination hj
  obtain ⟨h0, h1, h3⟩ : _ ∧ _ ∧ _ := ⟨heq 0, heq 1, heq 3⟩
  simp only [trW, smallOrderStepTranscript, wordToWitness, Fin.val_zero, Fin.val_one,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.cast_zero, mul_zero] at h0 h1
  simp only [show (3 : Fin 4).val = 3 from rfl] at h3
  have ha0 : w.a 0 = 0 := (mul_eq_zero.mp (by linear_combination h1 - h0 :
    (3 : ZMod (F.order d)) * w.a 0 = 0)).resolve_left (by simpa using hnz 2)
  exact ha3 ((mul_eq_zero.mp (by linear_combination -h3 + h0 + 15 * ha0 :
    (4 : ZMod (F.order d)) * _ = 0)).resolve_left (by simpa using hnz 3))

/-- **Constant-budget refutation for single-step IPA soundness:** over any setup whose supported
groups have prime order in `[11, M]`, `ipaStepSoundGame` cannot satisfy
`Game.SuccWithin ... (fun _ _ => ε)` for any `ε < 1`. -/
theorem not_ipaStepSound_succWithin_const (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hq11 : ∀ d ∈ (setup n).support, 11 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) {ε : ℝ≥0} (hlt : ε < 1) :
    ¬ Game.SuccWithin (F.ipaStepSoundGame setup (fun _ => 0)) (WithinIPAStepControl F)
        (fun _ _ => ε) := by
  intro hsucc
  obtain ⟨B, _, hB⟩ := (F.isPPT_smallOrderStepAdversary M).exists_withinIPAStepControl
  have h1 := F.succProbability_ipaStepSoundGame_smallOrderStepAdversary setup M hq11 hM
  exact hsucc.not_of_lt n B (F.smallOrderStepAdversary M) (hB n) (h1 ▸ hlt)

/-- **Unconditional small-order target-predicated 1-round impossibility:** whenever every supported
group at `n` has prime order `q ≤ 7`, at most `3` nonzero squares exist modulo `q`, so no 1-round
prover ever triggers successful 4-fork extraction in `ipaExtractSuccGame` with `ipaTreeExtract`. -/
theorem ipaExtractSuccGame_eq_zero_of_order_le_seven (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop)
    (P : F.IPARound1Prover) (n : ℕ) (h7 : ∀ d ∈ (setup n).support, F.order d ≤ 7) :
    Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ipaExtractSuccGame] with ⟨d, hd, gw, _, res, hres, rfl⟩
  cases res with
  | none => simp
  | some _ =>
    obtain ⟨x, hx⟩ := F.exists_four_distinct_sq_of_mem_support_ipaTreeExtract P n d gw hres
    exact (four_distinct_sq_false_of_prime_le_seven (F.prime_order d) (h7 d hd) x hx).elim

/-- **Unconditional small-order 1-round impossibility:** whenever every supported group at `n` has
prime order `q ≤ 7`, at most `3` nonzero squares exist modulo `q`, so no 1-round prover ever
triggers successful 4-fork extraction (`ipaTreeExtractSuccGame` succeeds with probability `0`). -/
theorem ipaTreeExtractSuccGame_eq_zero_of_order_le_seven (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) (h7 : ∀ d ∈ (setup n).support, F.order d ≤ 7) :
    Game.succProbability (F.ipaTreeExtractSuccGame setup P n) = 0 :=
  F.ipaExtractSuccGame_eq_zero_of_order_le_seven setup (fun _ _ _ => True) P n h7

end Cslib.Crypto.PrimeOrderGroupFamily

end
