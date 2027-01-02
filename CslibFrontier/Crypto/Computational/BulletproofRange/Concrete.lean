/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofRange.Scheme.TreeExtract
public import CslibFrontier.Crypto.Computational.DiscreteLog.VectorRelation
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Transcript-Tree Security, Finite-Control Reductions, and Lower Bounds for Range Proofs

Concrete transcript-tree soundness and tree-extraction bounds, explicit finite-control
`ControlProfile` lifts to discrete logarithms, honest `k = 0` prover completeness, and
bounded-order collision witnesses over without-replacement nonzero distinct generators for
word-level Bulletproofs range proofs
(`CslibFrontier/Crypto/Computational/BulletproofRange/Scheme/TreeExtract.lean`,
[BunzBootleBonehPoelstraWuilleMaxwell2018]):

1. **Transcript-tree soundness and extraction games (`RangeTreeAdversary`,
   `rangeTreeAcceptGame`, `rangeTreeSoundGame`, `rangeTreeExtractSuccGame`):**
   Over generators sampled by `F.vectorSampleGensWord n d (2 * 2 ^ (k n) + 2)`, any adversary
   producing an accepting range-proof `RangeIPATreeWord` either extracts a valid in-range Pedersen
   opening `(v, γ)` with `v < 2 ^ 2 ^ (k n)` and `V = v • g + γ • h` (`rangeTreeExtractSuccGame`)
   or triggers a `VectorRelWord` failure (`rangeTreeSoundGame`), giving
   `succProbability_rangeTreeAcceptGame_le`.
2. **Concrete finite-control reduction and bounds under `DiscreteLog` (`rangeTreeToDLAdversary`,
   `WithinRangeTreeControl`, `succWithin_rangeTreeSoundGame_of_discreteLog_controlWithin`,
   `succProbability_rangeTreeAcceptGame_of_discreteLog_controlWithin`):**
   Routing `rangeExtractIPAWord` failures through `VectorRelation.vectorRelationToDLAdversary`
   lifts both uniform strict PPT (`isPPTOn_rangeTreeToDLAdversary`) and finite-control
   `ControlProfile` admissibility (`exists_withinControlProfile_rangeTreeToDLAdversary`) with fixed
   additive tape/state and polynomial-step overhead (`rangeTreeToVectorRelControlProfile`,
   `vectorRelControlProfile`), yielding concrete error `ε_dl n (vectorRelControlProfile ...)` plus
   `((len * (len + 3) / 2 + 1) / m n + 3 * len / 2 ^ n)` (where `len = 2 * 2 ^ (k n) + 2`) and
   asymptotic recovery under `PrimeOrderGroupFamily.DiscreteLog`.
3. **Out-of-range collision barrier, honest completeness, and bounded-order collision witness
   (`rangeOutOfRangeRelationWord`, `honestRangeTreeAdversary`, `rangeZeroHCollisionAdversary`,
   `rangeSmallOrderCollisionAdversary`):**
   Every accepting tree for `V = v • g + γ • h` with `2 ^ (2 ^ k) ≤ v < F.order d` yields an
   `IsVectorRelation` via the explicit extractor `rangeOutOfRangeRelationWord`
   (`rangeExtractIPAWord_outOfRange_yields_relation`); at `k = 0` (`6 ≤ q`),
   `honestRangeTreeAdversary` achieves `rangeTreeAcceptGame = 1`, `rangeTreeSoundGame = 0`, and
   `rangeTreeExtractSuccGame = 1`. Under without-replacement non-identity generator sampling,
   `rangeZeroHCollisionAdversary` always fails (`succProbability = 0`), whereas the bounded-order
   discrete-log attacker `rangeSmallOrderCollisionAdversary M` wins `rangeTreeSoundGame` with
   probability `1` whenever all supported groups have order in `[6, M]`.

## Scope

This module formalizes concrete transcript-tree soundness, extraction, and boundary lower bounds
over `PrimeOrderGroupFamily` with finite-control `ControlProfile` budgets; multi-round rewinding
schedulers and witness-extended emulation (`#13446`), together with Fiat–Shamir random-oracle
non-interactive proofs, are outside this model.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.RangeTreeAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.RangeTreeAdversary.IsPPT`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinRangeTreeControl`: word-level range-proof tree
  adversaries, uniform strict-PPT admissibility, and finite-control `ControlProfile` predicates.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeAcceptProp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeAcceptGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeSoundGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeExtractSuccGame`: transcript-tree acceptance,
  relation-failure, and extracted in-range opening games.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeToVectorRelAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeToVectorRelSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeToVectorRelControlProfile`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeTreeToDLAdversary`: word-level reductions to
  `vectorRelationGame` and `discreteLogGame` with explicit finite-control profile map.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeOutOfRangeRelationWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.honestRangeTreeAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeZeroHCollisionAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeSmallOrderCollisionAdversary`: explicit out-of-range
  collision extractor, `k = 0` honest prover, rejected `h = 0` attacker, and bounded-order
  discrete-log collision attacker.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_rangeTreeAcceptGame_le`: concrete splitting
  bound `succProb(accept) ≤ succProb(extractSucc) + succProb(sound)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_rangeTreeToDLAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.polynomiallyBounded_rangeTreeToVectorRelSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_rangeTreeToDLAdversary`:
  strict-PPT and explicit finite-control reduction lifts.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_rangeTreeSoundGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_rangeTreeSoundGame_of_discreteLog_controlWithin`,
  `.succProbability_rangeTreeAcceptGame_of_discreteLog_controlWithin`:
  concrete `Game.SuccWithin` transcript-tree soundness and extraction bounds under discrete-log
  control profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_rangeTreeSoundGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.succProbability_rangeTreeAcceptGame_le`:
  asymptotic transcript-tree soundness and extraction under `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_outOfRange_yields_relation`,
  `Cslib.Crypto.PrimeOrderGroupFamily.honestRangeTree_completeness`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_rangeTreeSoundGame_zeroHCollision_eq_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_rangeTreeSoundGame_smallOrderCollision`:
  out-of-range relation extraction, honest completeness, zero-generator rejection, and
  bounded-order collision witness.

## References

* [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*][BunzBootleBonehPoelstraWuilleMaxwell2018].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open Protocols.BulletproofIPA Protocols.BulletproofRange
open scoped ENNReal NNReal BigOperators

section TreeGames

variable (F : PrimeOrderGroupFamily)

/-- A word-level Bulletproofs range-proof transcript-tree adversary: given `(n, d, gw)` where
`gw` encodes `2 * 2 ^ (k n) + 2` generators `(gVec, hVec, h, u)`, outputs an encoded Pedersen
commitment word `VWord` and a range-proof `RangeIPATreeWord`. -/
abbrev RangeTreeAdversary : Type :=
  ℕ → F.Desc × List (List Bool) → ProbComp (List Bool × RangeIPATreeWord)

/-- Uniform strict PPT predicate for a `RangeTreeAdversary`. -/
@[expose] def RangeTreeAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : F.RangeTreeAdversary) :
    Prop :=
  IsPPTOn F.encVectorChallengeInput (encProd encBits encRangeIPATreeWord)
    (fun input => A input.1 input.2)

/-- Finite-control `ControlProfile` admissibility for a `RangeTreeAdversary`. -/
abbrev WithinRangeTreeControl (n : ℕ) (B : ControlProfile) (A : F.RangeTreeAdversary) :
    Prop :=
  WithinControlProfile F.encVectorChallengeInput (encProd encBits encRangeIPATreeWord) n B
    (fun input => A input.1 input.2)

/-- Verification predicate asserting that `(VWord, treeWord)` encodes a commitment `V` and an
accepting `k`-round Bulletproofs range-proof transcript tree relative to `rangeParamsOfVec`. -/
@[expose] def rangeTreeAcceptProp (d : F.Desc) (k : ℕ)
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (VWord : List Bool) (treeWord : RangeIPATreeWord) :
    Prop :=
  ∃ (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k (IPALeaf (ZMod (F.order d)) (F.Carrier d) k)),
    VWord = F.encode d V ∧ treeWord = t.toWord F d ∧
      t.Accepts (F.rangeParamsOfVec d k gens) V (F.rangeParamsOfVec d k gens).IPALeafAccepts

/-- Transcript-tree acceptance game: draw `d ← setup n`, sample `2 * 2 ^ (k n) + 2` generators with
`vectorSampleGensWord`, run `A`, and accept when `(VWord, treeWord)` satisfies
`rangeTreeAcceptProp`. -/
@[expose] noncomputable def rangeTreeAcceptGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← ProbComp.eval (F.vectorSampleGensWord n d (2 * 2 ^ (k n) + 2))
  let res ← ProbComp.eval (A n (d, gw))
  return open Classical in
    decide (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier d,
      (List.ofFn fun j => F.encode d (gens j)) = gw ∧
      F.rangeTreeAcceptProp d (k n) gens res.1 res.2)

/-- Transcript-tree soundness-failure game: accepts when `A` produces an accepting
`rangeTreeAcceptProp` transcript tree for which `rangeExtractIPAWord` fails to extract an opening
and outputs `.relation`. -/
@[expose] noncomputable def rangeTreeSoundGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← ProbComp.eval (F.vectorSampleGensWord n d (2 * 2 ^ (k n) + 2))
  let res ← ProbComp.eval (A n (d, gw))
  return open Classical in
    decide (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier d,
      (List.ofFn fun j => F.encode d (gens j)) = gw ∧
      F.rangeTreeAcceptProp d (k n) gens res.1 res.2 ∧
      (F.rangeExtractIPAWord d res.2).relation?.isSome)

open Classical in
/-- Transcript-tree extraction-success game: accepts when `A` produces an accepting transcript tree
and `rangeExtractIPAWord` outputs `.opening v γ` witnessing `v < 2 ^ 2 ^ (k n)`, `γ < F.order d`,
and `V = v • g + γ • h`. -/
@[expose] noncomputable def rangeTreeExtractSuccGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← ProbComp.eval (F.vectorSampleGensWord n d (2 * 2 ^ (k n) + 2))
  let res ← ProbComp.eval (A n (d, gw))
  return decide (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier d,
    (List.ofFn fun j => F.encode d (gens j)) = gw ∧
    F.rangeTreeAcceptProp d (k n) gens res.1 res.2 ∧
    ∃ (V : F.Carrier d) (v γ : ℕ),
      res.1 = F.encode d V ∧ v < 2 ^ 2 ^ (k n) ∧ γ < F.order d ∧
      V = (v : ZMod (F.order d)) • F.generator d +
        (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d (k n) gens).h ∧
      (F.rangeExtractIPAWord d res.2).opening? = some (v, γ))

/-- Every accepting range-proof transcript tree either yields a valid in-range opening in
`rangeTreeExtractSuccGame` or triggers a linear relation failure in `rangeTreeSoundGame`. -/
theorem succProbability_rangeTreeAcceptGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n : ℕ) :
    Game.succProbability (F.rangeTreeAcceptGame setup k A n) ≤
      Game.succProbability (F.rangeTreeExtractSuccGame setup k A n) +
        Game.succProbability (F.rangeTreeSoundGame setup k A n) := by
  classical
  let μ : PMF (F.Desc × List (List Bool) × List Bool × RangeIPATreeWord) := do
    let d ← setup n
    let gw ← ProbComp.eval (F.vectorSampleGensWord n d (2 * 2 ^ (k n) + 2))
    let res ← ProbComp.eval (A n (d, gw))
    return (d, gw, res.1, res.2)
  have hacc : F.rangeTreeAcceptGame setup k A n = μ.bind fun p => PMF.pure (decide
      (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier p.1,
        (List.ofFn fun j => F.encode p.1 (gens j)) = p.2.1 ∧
        F.rangeTreeAcceptProp p.1 (k n) gens p.2.2.1 p.2.2.2)) := by
    simp [rangeTreeAcceptGame, μ, pmf_norm]
  have hext : F.rangeTreeExtractSuccGame setup k A n = μ.bind fun p => PMF.pure (decide
      (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier p.1,
        (List.ofFn fun j => F.encode p.1 (gens j)) = p.2.1 ∧
        F.rangeTreeAcceptProp p.1 (k n) gens p.2.2.1 p.2.2.2 ∧
        ∃ (V : F.Carrier p.1) (v γ : ℕ),
          p.2.2.1 = F.encode p.1 V ∧ v < 2 ^ 2 ^ (k n) ∧ γ < F.order p.1 ∧
          V = (v : ZMod (F.order p.1)) • F.generator p.1 +
            (γ : ZMod (F.order p.1)) • (F.rangeParamsOfVec p.1 (k n) gens).h ∧
          (F.rangeExtractIPAWord p.1 p.2.2.2).opening? = some (v, γ))) := by
    simp [rangeTreeExtractSuccGame, μ, pmf_norm]
  have hsnd : F.rangeTreeSoundGame setup k A n = μ.bind fun p => PMF.pure (decide
      (∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier p.1,
        (List.ofFn fun j => F.encode p.1 (gens j)) = p.2.1 ∧
        F.rangeTreeAcceptProp p.1 (k n) gens p.2.2.1 p.2.2.2 ∧
        (F.rangeExtractIPAWord p.1 p.2.2.2).relation?.isSome)) := by
    simp [rangeTreeSoundGame, μ, pmf_norm]
  rw [hacc, hext, hsnd]
  refine Game.succProbability_bind_pure_le_add μ ?_
  rintro ⟨d, gw, VWord, treeWord⟩ _ htr
  simp only [decide_eq_true_eq] at htr ⊢
  obtain ⟨gens, hgw, ⟨V, t, hV, rfl, ht⟩⟩ := htr
  cases hres : F.rangeExtractIPAWord d (t.toWord F d) with
  | opening v γ =>
    obtain ⟨hv, hγ, hopen⟩ := F.rangeExtractIPAWord_opening_spec d gens V t ht hres
    left
    refine ⟨gens, hgw, ⟨V, t, hV, rfl, ht⟩, V, v, γ, hV, hv, hγ, ?_, ?_⟩
    · simpa [rangeParamsOfVec] using hopen
    · simp [RangeExtractResultWord.opening?]
  | relation relWord =>
    right
    exact ⟨gens, hgw, ⟨V, t, hV, rfl, ht⟩, by simp [RangeExtractResultWord.relation?]⟩

end TreeGames

section Reduction

variable (F : PrimeOrderGroupFamily)

/-- Lift a range-proof transcript-tree adversary `A` to a `VectorRelAdversary` by running
`rangeExtractIPAWord` on the output tree and returning its extracted `VectorRelWord` when
present. -/
noncomputable def rangeTreeToVectorRelAdversary (A : F.RangeTreeAdversary) :
    F.VectorRelAdversary := fun n input => do
  let res ← A n input
  return (F.rangeExtractIPAWord input.1 res.2).relation?.getD ⟨0, []⟩

/-- `rangeTreeToVectorRelAdversary A` is uniform strict PPT whenever `A` is. -/
theorem isPPTOn_rangeTreeToVectorRelAdversary {A : F.RangeTreeAdversary} (hA : A.IsPPT) :
    (F.rangeTreeToVectorRelAdversary A).IsPPT := by
  have _ : IsPPTOn F.encVectorChallengeInput (encProd encBits encRangeIPATreeWord)
      (fun input => A input.1 input.2) := hA
  realize_ppt [VectorRelAdversary.IsPPT, rangeTreeToVectorRelAdversary]

/-- Step schedule of `rangeTreeToVectorRelAdversary` over a `WithinRangeTreeControl` subroutine
with step profile `t` and glue constants `(c, d)`. -/
@[expose] def rangeTreeToVectorRelSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => gluePoly c d m + stepEnvelope t m) (gluePoly c d)

/-- Finite-control profile lifted across `rangeTreeToVectorRelAdversary` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def rangeTreeToVectorRelControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := rangeTreeToVectorRelSteps c d B.profile

/-- Polynomial closure of `rangeTreeToVectorRelSteps`. -/
theorem polynomiallyBounded_rangeTreeToVectorRelSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (rangeTreeToVectorRelSteps c d t) :=
  polynomiallyBounded_seqTime
    ((polynomiallyBounded_gluePoly c d).add (polynomiallyBounded_stepEnvelope ht))
    (polynomiallyBounded_gluePoly c d)

/-- Lift any finite-control `ControlProfile` bound on `A` across `rangeTreeToVectorRelAdversary A`
with fixed additive tape/state and polynomial-step overhead independent of `n`, `B`, and `A`. -/
theorem exists_withinControlProfile_rangeTreeToVectorRelAdversary :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.RangeTreeAdversary),
        F.WithinRangeTreeControl n B A →
        F.WithinVectorRelControl n (rangeTreeToVectorRelControlProfile kGlue sGlue c d B)
          (F.rangeTreeToVectorRelAdversary A) := by
  let EO := encProd encBits encRangeIPATreeWord
  have hkeep : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
      F.encVectorChallengeInput F.encDesc := by realize_ppt
  obtain ⟨tk, sk, ck, dk, hck, hdk, hkeepCT⟩ := exists_keep_controlTime hkeep
  have hpost : ComputableInPolyTime
      (fun w : F.Desc × (List Bool × RangeIPATreeWord) =>
        (F.rangeExtractIPAWord w.1 w.2.2).relation?.getD ⟨0, []⟩)
      (encProd F.encDesc EO) encVectorRelWord := by realize_ppt [EO]
  obtain ⟨tpost, spost, cpost, dpost, hcp, hdp, hpure⟩ := exists_pure_controlTime hpost
  let c := max ck cpost
  let d := max dk dpost
  refine ⟨tpost + tk + 2, sk + spost + compOverheadStates, c, d,
    le_trans hck (le_max_left _ _), le_trans hdk (le_max_left _ _), fun n B A hA => ?_⟩
  have hstage1 := (hkeepCT hA).mono le_rfl le_rfl
    (t₂ := fun p => gluePoly c d (F.encVectorChallengeInput p).length +
      stepEnvelope B.profile (F.encVectorChallengeInput p).length)
    fun p => Nat.add_le_add (gluePoly_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
      (le_stepEnvelope B.profile le_rfl)
  have hstage2 := hpure.mono le_rfl le_rfl
    (t₂ := fun w => gluePoly c d ((encProd F.encDesc EO) w).length)
    fun _ => gluePoly_mono (le_max_right _ _) (le_max_right _ _) le_rfl
  refine ((ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => gluePoly c d m + stepEnvelope B.profile m)
    (t₂ := gluePoly c d) (gluePoly_mono_right c d) hstage1 hstage2).mono
    (by dsimp only [rangeTreeToVectorRelControlProfile]; omega)
    (by dsimp only [rangeTreeToVectorRelControlProfile]; omega) fun _ => le_rfl).congr fun p => ?_
  simp [rangeTreeToVectorRelAdversary, ProbComp.eval_map]

/-- Discrete-logarithm adversary constructed from a range-proof tree adversary `A`: embeds a
discrete-log challenge into `2 * 2 ^ (k n) + 2` generators via `vectorRelationToDLAdversary` and
solves the `VectorRelWord` extracted by `rangeExtractIPAWord`. -/
@[expose] noncomputable def rangeTreeToDLAdversary (k : ℕ → ℕ) (A : F.RangeTreeAdversary)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n) + 2)
    (F.rangeTreeToVectorRelAdversary A) n input

private lemma computableInPolyTime_rangeVecLen {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime (fun n => 2 * 2 ^ (k n) + 2) encUnary encUnary := by
  polytime

/-- `rangeTreeToDLAdversary k A` is uniform strict PPT whenever `n ↦ 2 ^ (k n)` is computable in
unary polynomial time and `A` is uniform strict PPT. -/
theorem isPPTOn_rangeTreeToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.RangeTreeAdversary} (hA : A.IsPPT) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.rangeTreeToDLAdversary k A input.1 input.2) :=
  F.isPPTOn_vectorRelationToDLAdversary (computableInPolyTime_rangeVecLen hk)
    (F.isPPTOn_rangeTreeToVectorRelAdversary hA)

/-- Lift any finite-control `ControlProfile` bound on `A` across `rangeTreeToDLAdversary k A` with
fixed additive tape/state and polynomial-step overhead independent of `n`, `B`, and `A`. -/
theorem exists_withinControlProfile_rangeTreeToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.RangeTreeAdversary),
        F.WithinRangeTreeControl n B A →
        F.WithinDiscreteLogControl n
          (vectorRelControlProfile k₂ s₂ c₂ d₂ (rangeTreeToVectorRelControlProfile k₁ s₁ c₁ d₁ B))
          (F.rangeTreeToDLAdversary k A) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hlift₁⟩ :=
    F.exists_withinControlProfile_rangeTreeToVectorRelAdversary
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hlift₂⟩ :=
    F.exists_withinControlProfile_vectorRelationToDLAdversary (computableInPolyTime_rangeVecLen hk)
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun n B A hA => hlift₂ n _ _ (hlift₁ n B A hA)⟩

/-- `rangeTreeSoundGame` reduces pointwise to `vectorRelationGame` at length `2 * 2 ^ (k n) + 2`. -/
theorem rangeTreeSoundGame_le_vectorRelationGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n : ℕ) :
    Game.succProbability (F.rangeTreeSoundGame setup k A n) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n) + 2)
        (F.rangeTreeToVectorRelAdversary A) n) := by
  classical
  refine ENNReal.coe_le_coe.mp ?_
  simp only [Game.coe_succProbability_ennreal, rangeTreeSoundGame, vectorRelationGame,
    rangeTreeToVectorRelAdversary, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun gw _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  by_cases hwin : ∃ gens : Fin (2 * 2 ^ (k n) + 2) → F.Carrier d,
      (List.ofFn fun j => F.encode d (gens j)) = gw ∧
      F.rangeTreeAcceptProp d (k n) gens res.1 res.2 ∧
      (F.rangeExtractIPAWord d res.2).relation?.isSome
  · obtain ⟨gens, hgw, ⟨V, t, _, hword, ht⟩, hrel⟩ := hwin
    rw [hword] at hrel
    cases hext : F.rangeExtractIPAWord d (t.toWord F d) with
    | opening _ _ => simp [hext, RangeExtractResultWord.relation?] at hrel
    | relation relWord =>
      have hvec := F.rangeExtractIPAWord_relation_spec d gens V t ht hext
      exact (PMF.coe_le_one _ true).trans_eq (by
        rw [decide_eq_true ⟨gens, hgw, by
          simpa [hword, hext, RangeExtractResultWord.relation?] using hvec⟩,
          PMF.pure_apply_self])
  · rw [decide_eq_false hwin]
    simp

/-- **Per-adversary concrete range-proof soundness bound**: `succProbability` of
`rangeTreeSoundGame setup k A n` is at most the discrete-log success probability of
`rangeTreeToDLAdversary k A` plus `((len * (len + 3) / 2 + 1) / m + 3 * len / 2 ^ n)` (where
`len = 2 * 2 ^ (k n) + 2`) whenever every supported group at `n` has order at least `m > 0`. -/
theorem succProbability_rangeTreeSoundGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.RangeTreeAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.rangeTreeSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (F.rangeTreeToDLAdversary k A) n) +
        (((2 * 2 ^ (k n) + 2) * (2 * 2 ^ (k n) + 5) / 2 + 1 : ℕ) : ℝ) / m +
        3 * (2 * 2 ^ (k n) + 2 : ℝ) / 2 ^ n := by
  have h1 : (Game.succProbability (F.rangeTreeSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n) + 2)
        (F.rangeTreeToVectorRelAdversary A) n) :=
    NNReal.coe_le_coe.mpr (F.rangeTreeSoundGame_le_vectorRelationGame setup k A n)
  have h2 := F.succProbability_vectorRelationGame_le setup (fun n => 2 * 2 ^ (k n) + 2)
    (F.rangeTreeToVectorRelAdversary A) n m hm0 hm
  have hdl : F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n) + 2)
      (F.rangeTreeToVectorRelAdversary A) = F.rangeTreeToDLAdversary k A := rfl
  have hadd : 2 * 2 ^ (k n) + 2 + 3 = 2 * 2 ^ (k n) + 5 := by omega
  rw [hdl, hadd] at h2
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1.trans h2

/-- **Concrete `Game.SuccWithin` transcript-tree soundness bound under discrete-log control
profiles**: there exist reduction overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` depending only on
`(F, k)` (independent of `setup`, `ε_dl`, `hdl`, `m`, `n`, `B`, and `A`) such that any
`WithinDiscreteLogControl` bound `ε_dl` lifts to `rangeTreeSoundGame setup k` under
`WithinRangeTreeControl` with the explicit profile shapes `rangeTreeToVectorRelControlProfile` and
`vectorRelControlProfile`. -/
theorem succWithin_rangeTreeSoundGame_of_discreteLog_controlWithin
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε_dl : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε_dl →
        ∀ {m : ℕ → ℕ}, (∀ n, 0 < m n) → (∀ n, ∀ desc ∈ (setup n).support, m n ≤ F.order desc) →
        Game.SuccWithin (F.rangeTreeSoundGame setup k) (F.WithinRangeTreeControl)
          (fun n B =>
            ε_dl n (vectorRelControlProfile k₂ s₂ c₂ d₂
              (rangeTreeToVectorRelControlProfile k₁ s₁ c₁ d₁ B)) +
            (((2 * 2 ^ (k n) + 2) * (2 * 2 ^ (k n) + 5) / 2 + 1 : ℕ) : ℝ≥0) / (m n : ℝ≥0) +
            3 * (2 * 2 ^ (k n) + 2 : ℝ≥0) / 2 ^ n) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hvec⟩ :=
    F.exists_withinControlProfile_rangeTreeToVectorRelAdversary
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hvr⟩ :=
    F.succWithin_vectorRelationGame_of_discreteLog_controlWithin
      (computableInPolyTime_rangeVecLen hk)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun setup ε_dl hdl m hm0 hm n B A hA => ?_⟩
  have hadd : 2 * 2 ^ (k n) + 2 + 3 = 2 * 2 ^ (k n) + 5 := by omega
  have hle := (F.rangeTreeSoundGame_le_vectorRelationGame setup k A n).trans
    (hvr setup hdl hm0 hm n _ _ (hvec n B A hA))
  dsimp only at hle
  rw [hadd] at hle
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hle

/-- **Concrete transcript-tree extraction bound under discrete-log control profiles**: there exist
reduction overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` depending only on `(F, k)` (independent of
`setup`, `ε_dl`, `hdl`, `m`, `n`, `B`, and `A`) such that for every `WithinRangeTreeControl`
adversary `A`, single-tree acceptance probability is bounded by extracted-opening success
probability plus `ε_dl n (...)` and `((len * (len + 3) / 2 + 1) / m n + 3 * len / 2 ^ n)` (where
`len = 2 * 2 ^ (k n) + 2`). -/
theorem succProbability_rangeTreeAcceptGame_of_discreteLog_controlWithin
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε_dl : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε_dl →
        ∀ {m : ℕ → ℕ}, (∀ n, 0 < m n) → (∀ n, ∀ desc ∈ (setup n).support, m n ≤ F.order desc) →
        ∀ n B A, F.WithinRangeTreeControl n B A →
          Game.succProbability (F.rangeTreeAcceptGame setup k A n) ≤
            Game.succProbability (F.rangeTreeExtractSuccGame setup k A n) +
              (ε_dl n (vectorRelControlProfile k₂ s₂ c₂ d₂
                (rangeTreeToVectorRelControlProfile k₁ s₁ c₁ d₁ B)) +
                (((2 * 2 ^ (k n) + 2) * (2 * 2 ^ (k n) + 5) / 2 + 1 : ℕ) : ℝ≥0) / (m n : ℝ≥0) +
                3 * (2 * 2 ^ (k n) + 2 : ℝ≥0) / 2 ^ n) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hsnd⟩ :=
    F.succWithin_rangeTreeSoundGame_of_discreteLog_controlWithin hk
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun setup ε_dl hdl m hm0 hm n B A hA =>
      (F.succProbability_rangeTreeAcceptGame_le setup k A n).trans
        (add_le_add le_rfl (hsnd setup hdl hm0 hm n B A hA))⟩

/-- **Asymptotic range-proof transcript-tree soundness under `DiscreteLog`**: when `n ↦ 2 ^ (k n)`
is computable in unary polynomial time, every uniform strict-PPT `RangeTreeAdversary` succeeds in
`rangeTreeSoundGame` with negligible probability under `F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_rangeTreeSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.RangeTreeAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.rangeTreeSoundGame setup k A n) := by
  have hneg := hDL.negligible_vectorRelationGame (computableInPolyTime_rangeVecLen hk)
    (F.isPPTOn_rangeTreeToVectorRelAdversary hA)
  negligible using fun n =>
    NNReal.coe_le_coe.mpr (F.rangeTreeSoundGame_le_vectorRelationGame setup k A n)

/-- **Asymptotic range-proof transcript-tree extraction under `DiscreteLog`**: under
`F.DiscreteLog setup`, for every uniform strict-PPT `A`, there exists a negligible slack `ν` such
that acceptance probability is at most extracted in-range opening probability plus `ν n`. -/
theorem DiscreteLog.succProbability_rangeTreeAcceptGame_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.RangeTreeAdversary} (hA : A.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      Game.succProbability (F.rangeTreeAcceptGame setup k A n) ≤
        Game.succProbability (F.rangeTreeExtractSuccGame setup k A n) + ν n :=
  ⟨fun n => Game.succProbability (F.rangeTreeSoundGame setup k A n),
    DiscreteLog.negligible_rangeTreeSoundGame hDL hk hA,
    fun n => F.succProbability_rangeTreeAcceptGame_le setup k A n⟩

/-- Explicit word-level relation extractor for out-of-range commitments `V = v • g + γ • h`:
returns the `.relation` word from `rangeExtractIPAWord`, or when extraction yields an in-range
opening `(v', γ')`, forms the Pedersen commitment collision word with `(v, γ)`. -/
@[expose] def rangeOutOfRangeRelationWord (d : F.Desc) (k v γ : ℕ)
    (treeWord : RangeIPATreeWord) : VectorRelWord :=
  match F.rangeExtractIPAWord d treeWord with
  | .relation relWord => relWord
  | .opening v' γ' =>
    ⟨((v' : ZMod (F.order d)) - (v : ZMod (F.order d))).val,
      List.replicate (2 * 2 ^ k) 0 ++
        [((γ' : ZMod (F.order d)) - (γ : ZMod (F.order d))).val, 0]⟩

/-- Out-of-range collision barrier: on any commitment `V = v • pp.g + γ • pp.h` with
`2 ^ (2 ^ k) ≤ v < F.order d`, any accepting `RangeIPATreeWord` explicitly yields an
`IsVectorRelation d gens` via `F.rangeOutOfRangeRelationWord d k v γ (t.toWord F d)` (even if
`rangeExtractIPAWord` returns `.opening`, that extracted opening differs modulo `F.order d` and
yields a Pedersen commitment collision). -/
theorem rangeExtractIPAWord_outOfRange_yields_relation (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) {v γ : ℕ}
    (hvLo : 2 ^ 2 ^ k ≤ v) (hvHi : v < F.order d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens)
      ((v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
        (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h)
      (F.rangeParamsOfVec d k gens).IPALeafAccepts) :
    F.IsVectorRelation d gens (F.rangeOutOfRangeRelationWord d k v γ (t.toWord F d)) := by
  let pp := F.rangeParamsOfVec d k gens
  let V := (v : ZMod (F.order d)) • pp.g + (γ : ZMod (F.order d)) • pp.h
  dsimp only [rangeOutOfRangeRelationWord]
  cases hext : F.rangeExtractIPAWord d (t.toWord F d) with
  | relation relWord => exact F.rangeExtractIPAWord_relation_spec d gens V t ht hext
  | opening v' γ' =>
    obtain ⟨hv', _, hopen⟩ := F.rangeExtractIPAWord_opening_spec d gens V t ht hext
    have hne : ((v' : ZMod (F.order d)), (γ' : ZMod (F.order d))) ≠
        ((v : ZMod (F.order d)), (γ : ZMod (F.order d))) := by
      intro hpair
      have hval := congrArg ZMod.val (Prod.mk.inj hpair).1
      rw [ZMod.val_natCast_of_lt (hv'.trans (hvLo.trans_lt hvHi)),
        ZMod.val_natCast_of_lt hvHi] at hval
      omega
    exact F.isVectorRelation_of_collision d gens hne hopen rfl

end Reduction

section CompletenessAndSharpness

variable (F : PrimeOrderGroupFamily)

/-- Shared deterministic `k = 0` range-proof transcript tree using zero masking coins (`c = 0`),
scalar value bit `bit ∈ {false, true}`, challenges `y = 1`, `z ∈ {1, 2, 3}`, `x ∈ {1, 2, 3}`, and
middle-branch blinding `γm1` at `z = 2`. -/
private def rangeZeroCoinsTreeWord (d : F.Desc) (gw : List (List Bool)) (bit : Bool)
    (γm1 : ℕ) : RangeIPATreeWord :=
  let q := F.order d
  let g0Word := gw.getD 0 (F.encode d 0)
  let h0Word := gw.getD 1 (F.encode d 0)
  let A := if bit then g0Word else F.smul (d, q - 1, h0Word)
  let zNodes := [0, 1, 2].map fun m =>
    let lNat := subModNat q (if bit then 1 else 0) (m + 1)
    let rNat := ((m + 1) * (m + 1) + (m + 1) - if bit then 0 else 1) % q
    let τx := if m = 1 then (4 * γm1) % q else 0
    let tHat := (lNat * rNat) % q
    let leafTree : IPATreeWord := ⟨[], [⟨[lNat], [rNat]⟩]⟩
    let lf : RangeIPALeafWord := ⟨τx, 0, tHat, 1, 2, leafTree, leafTree⟩
    ⟨F.encode d 0, F.encode d 0, [1, 2, 3], [lf, lf, lf]⟩
  ⟨A, F.encode d 0, [1], [⟨[1, 2, 3], zNodes⟩]⟩

/-- Honest `k = 0` word-level range-proof tree prover for bit `bit : Bool` (`v = 0` or `1`,
blinding `γ = 0`). -/
def honestRangeTreeAdversary (bit : Bool) : F.RangeTreeAdversary :=
  fun _ input =>
    pure (if bit then F.encode input.1 (F.generator input.1) else F.encode input.1 0,
      rangeZeroCoinsTreeWord F input.1 input.2 bit 0)

/-- `h = 0` Pedersen-collision range-proof tree attacker at `k = 0`: sets `V = 0` and flips the
blinding scalar between `z = 1` (`γ = 0`) and `z = 2` (`γ = 1`). -/
def rangeZeroHCollisionAdversary : F.RangeTreeAdversary :=
  fun _ input => pure (F.encode input.1 0, rangeZeroCoinsTreeWord F input.1 input.2 false 1)

private theorem computableInPolyTime_rangeZeroCoinsTreeWord (bit : Bool) (γm1 : ℕ) :
    ComputableInPolyTime
      (fun input : ℕ × F.Desc × List (List Bool) =>
        rangeZeroCoinsTreeWord F input.2.1 input.2.2 bit γm1)
      (encProd encUnary (encProd F.encDesc (encList encBits))) encRangeIPATreeWord := by
  have hm (m : ℕ) : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) =>
        let q := F.order a.2.1
        let lNat := subModNat q (if bit then 1 else 0) (m + 1)
        let rNat := ((m + 1) * (m + 1) + (m + 1) - if bit then 0 else 1) % q
        let τx := if m = 1 then (4 * γm1) % q else 0
        let tHat := (lNat * rNat) % q
        let leafTree : IPATreeWord := ⟨[], [⟨[lNat], [rNat]⟩]⟩
        let lf : RangeIPALeafWord := ⟨τx, 0, tHat, 1, 2, leafTree, leafTree⟩
        (⟨F.encode a.2.1 0, F.encode a.2.1 0, [1, 2, 3], [lf, lf, lf]⟩ :
          RangeIPAZNodeWord))
      (encProd encUnary (encProd F.encDesc (encList encBits))) encRangeIPAZNodeWord := by
    have _ : ComputableInPolyTime
        (fun a : ℕ × F.Desc × List (List Bool) =>
          if m = 1 then (4 * γm1) % F.order a.2.1 else 0)
        (encProd encUnary (encProd F.encDesc (encList encBits))) encNat := by
      by_cases hm1 : m = 1
      · simp only [hm1, ↓reduceIte]
        realize_ppt
      · simp only [hm1, ↓reduceIte]
        exact .const 0
    realize_ppt
  have hzNodes := ComputableInPolyTime.mapConst [0, 1, 2] fun m _ => hm m
  have hget (idx : ℕ) : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) => a.2.2.getD idx (F.encode a.2.1 0))
      (encProd encUnary (encProd F.encDesc (encList encBits))) encBits :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (.const idx) (by realize_ppt)
  have hA : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) =>
        if bit then a.2.2.getD 0 (F.encode a.2.1 0)
        else F.smul (a.2.1, F.order a.2.1 - 1, a.2.2.getD 1 (F.encode a.2.1 0)))
      (encProd encUnary (encProd F.encDesc (encList encBits))) encBits := by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have _ := hget 1
      realize_ppt
    · simp only [↓reduceIte]
      exact hget 0
  realize_ppt [rangeZeroCoinsTreeWord]

/-- `honestRangeTreeAdversary bit` is uniform strict PPT. -/
theorem isPPT_honestRangeTreeAdversary (bit : Bool) :
    (F.honestRangeTreeAdversary bit).IsPPT := by
  have htree := F.computableInPolyTime_rangeZeroCoinsTreeWord bit 0
  have hV : ComputableInPolyTime
      (fun input : ℕ × F.Desc × List (List Bool) =>
        if bit then F.encode input.2.1 (F.generator input.2.1) else F.encode input.2.1 0)
      (encProd encUnary (encProd F.encDesc (encList encBits))) encBits := by
    cases bit <;> realize_ppt
  dsimp only [RangeTreeAdversary.IsPPT, honestRangeTreeAdversary]
  exact (hV.prod htree).isPPTOn

/-- `rangeZeroHCollisionAdversary` is uniform strict PPT. -/
theorem isPPT_rangeZeroHCollisionAdversary :
    F.rangeZeroHCollisionAdversary.IsPPT := by
  have htree := F.computableInPolyTime_rangeZeroCoinsTreeWord false 1
  have hV : ComputableInPolyTime
      (fun input : ℕ × F.Desc × List (List Bool) => F.encode input.2.1 0)
      (encProd encUnary (encProd F.encDesc (encList encBits))) encBits := by
    realize_ppt
  dsimp only [RangeTreeAdversary.IsPPT, rangeZeroHCollisionAdversary]
  exact (hV.prod htree).isPPTOn

private def z3Units (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) : Fin 3 → (ZMod q)ˣ := fun m =>
  Units.mk0 ((m.val + 1 : ℕ) : ZMod q) fun h => by
    have hv := congrArg ZMod.val h
    have hm : m.val + 1 < q := by omega
    rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv
    omega

private lemma z3Units_val (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) (m : Fin 3) :
    ((z3Units q h5 m : ZMod q)) = (m.val + 1 : ℕ) := rfl

private lemma z3Units_val_val (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) (m : Fin 3) :
    (z3Units q h5 m).val.val = m.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma z3Units_injective (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) :
    Function.Injective (z3Units q h5) := by
  intro a b hab
  have hv := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) hab
  simp only [z3Units_val, ZMod.val_natCast_of_lt (show a.val + 1 < q by omega),
    ZMod.val_natCast_of_lt (show b.val + 1 < q by omega)] at hv
  exact Fin.ext (by omega)

private lemma z3Units_zero_ne_one (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) :
    z3Units q h5 0 ≠ z3Units q h5 1 :=
  (z3Units_injective q h5).ne (by decide)

private noncomputable def rangeZeroCoinsTree (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (bit : Bool) (γm1 : ℕ) (h5 : 5 ≤ F.order d) :
    Tree (ZMod (F.order d)) (F.Carrier d) 0 (IPALeaf (ZMod (F.order d)) (F.Carrier d) 0) :=
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let pp := F.rangeParamsOfVec d 0 gens
  let z3 := z3Units (F.order d) h5
  let y1 : Fin (2 ^ 0) → (ZMod (F.order d))ˣ := fun _ => z3 0
  let w2 : Fin 2 → (ZMod (F.order d))ˣ := fun i => z3 ⟨i.val, by omega⟩
  let c : Coins (ZMod (F.order d)) 0 := ⟨0, 0, 0, 0, 0, 0⟩
  let pf (m s : Fin 3) := prove pp (if bit then 1 else 0)
    (if m = 1 then (γm1 : ZMod (F.order d)) else 0) c ⟨y1 0, z3 m, z3 s, w2 0, Fin.elim0⟩
  { A := if bit then pp.gVec 0 else -pp.hVec 0
    S := 0
    y := y1
    y_injective := fun a b _ => Fin.ext (by omega)
    z := fun _ => z3
    z_injective := fun _ => z3Units_injective (F.order d) h5
    T₁ := fun _ _ => 0
    T₂ := fun _ _ => 0
    x := fun _ _ s => (z3 s : ZMod (F.order d))
    x_injective := fun _ _ a b h => z3Units_injective (F.order d) h5 (Units.ext h)
    leaf := fun _ m s =>
      { τx := (pf m s).τx
        μ := 0
        tHat := (pf m s).tHat
        vec := ⟨w2, z3Units_zero_ne_one (F.order d) h5,
          fun _ => .leaf (pf m s).ipa.finalA (pf m s).ipa.finalB⟩ } }

private lemma rangeZeroCoinsTree_lVal (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) (bit : Bool)
    (m s : Fin 3) :
    let z3 := z3Units q h5
    (lVec (bits 1 (if bit then 1 else 0)) 0 (z3 m : ZMod q) (z3 s : ZMod q) 0).val =
      subModNat q (if bit then 1 else 0) (m.val + 1) := by
  have hl : lVec (bits 1 (if bit then 1 else 0)) 0 (z3Units q h5 m : ZMod q)
      (z3Units q h5 s : ZMod q) 0 =
      (((if bit then 1 else 0 : ℕ) : ZMod q) - ((m.val + 1 : ℕ) : ZMod q)) := by
    cases bit <;> simp [lVec, bits, z3Units_val]
  dsimp only
  rw [hl, ← subModNat_cast]
  have hm1 : (((m.val : ZMod q) + 1 : ZMod q)).val = m.val + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  cases bit <;>
    simp [hm1, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]

private lemma rangeZeroCoinsTree_rVal (q : ℕ) [Fact q.Prime] (h5 : 5 ≤ q) (bit : Bool)
    (m s : Fin 3) :
    let z3 := z3Units q h5
    (rVec ((bits 1 (if bit then 1 else 0) : Fin 1 → ZMod q) - 1) 0 (z3 0 : ZMod q)
      (z3 m : ZMod q) (z3 s : ZMod q) 0).val =
      ((m.val + 1) * (m.val + 1) + (m.val + 1) - if bit then 0 else 1) % q := by
  have hr : rVec ((bits 1 (if bit then 1 else 0) : Fin 1 → ZMod q) - 1) 0
      (z3Units q h5 0 : ZMod q) (z3Units q h5 m : ZMod q) (z3Units q h5 s : ZMod q) 0 =
      (((m.val + 1) * (m.val + 1) + (m.val + 1) - if bit then 0 else 1 : ℕ) : ZMod q) := by
    cases bit
    · have hsub : ((m.val + 1) * (m.val + 1) + (m.val + 1) - 1 : ℕ) =
          (m.val + 1) * (m.val + 1) + m.val := by omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsub]
      simp [rVec, bits, z3Units_val]
      ring
    · simp [rVec, bits, z3Units_val]
      ring
  dsimp only
  rw [hr, ZMod.val_natCast]

private lemma rangeZeroCoinsTree_toWord (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (bit : Bool) (γm1 : ℕ) (h5 : 5 ≤ F.order d) :
    rangeZeroCoinsTreeWord F d (List.ofFn fun j => F.encode d (gens j)) bit γm1 =
      (F.rangeZeroCoinsTree d gens bit γm1 h5).toWord F d := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h2v : (2 : ZMod (F.order d)).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)]
  have h4v : ((2 : ZMod (F.order d)) ^ 2).val = 4 := by
    rw [show (2 : ZMod (F.order d)) ^ 2 = ((4 : ℕ) : ZMod (F.order d)) by norm_num,
      ZMod.val_natCast_of_lt (by omega)]
  have hppg : (F.rangeParamsOfVec d 0 gens).gVec 0 = gens 0 := rfl
  have hpph : (F.rangeParamsOfVec d 0 gens).hVec 0 = gens 1 := rfl
  have hA : (if bit then (List.ofFn fun j => F.encode d (gens j)).getD 0 (F.encode d 0)
      else F.smul (d, F.order d - 1,
        (List.ofFn fun j => F.encode d (gens j)).getD 1 (F.encode d 0))) =
      F.encode d (F.rangeZeroCoinsTree d gens bit γm1 h5).A := by
    cases bit
    · have hget1 : (List.ofFn fun j => F.encode d (gens j)).getD 1 (F.encode d 0) =
          F.encode d (gens 1) := by
        simp [List.getD_eq_getElem?_getD]
      simp only [Bool.false_eq_true, ↓reduceIte, hget1, F.smul_encode, rangeZeroCoinsTree, hpph]
      have h1q : 1 ≤ F.order d := by omega
      rw [Nat.cast_sub h1q, ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_smul]
    · simp [rangeZeroCoinsTree, hppg, List.getD_eq_getElem?_getD]
  have hy : ([1] : List ℕ) = List.ofFn fun j =>
      ((F.rangeZeroCoinsTree d gens bit γm1 h5).y j).val.val := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [rangeZeroCoinsTree, z3Units_val_val]
  have hz : [1, 2, 3] = List.ofFn fun m =>
      ((F.rangeZeroCoinsTree d gens bit γm1 h5).z 0 m).val.val := by
    simp [rangeZeroCoinsTree, List.ofFn_succ, z3Units_val_val]
  have hx : [1, 2, 3] = List.ofFn fun s =>
      ((F.rangeZeroCoinsTree d gens bit γm1 h5).x 0 0 s).val := by
    simp [rangeZeroCoinsTree, List.ofFn_succ, z3Units_val_val]
  dsimp only [rangeZeroCoinsTreeWord, Tree.toWord]
  rw [hA]
  refine RangeIPATreeWord.ext rfl (by simp [rangeZeroCoinsTree]) hy ?_
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue]
  refine List.cons_eq_cons.mpr ⟨RangeIPAYNodeWord.ext hz ?_, rfl⟩
  refine List.ext_getElem (by simp) fun m hm _ => ?_
  have hm3 : m < 3 := by simpa using hm
  rcases m with _ | _ | _ | m <;> try omega
  all_goals
    refine RangeIPAZNodeWord.ext (by simp [rangeZeroCoinsTree]) (by simp [rangeZeroCoinsTree]) hx ?_
    refine List.ext_getElem (by simp) fun s hs _ => ?_
    have hs3 : s < 3 := by simpa using hs
    rcases s with _ | _ | _ | s <;> try omega
    all_goals
      simp only [rangeZeroCoinsTree, prove, IPATree.toWord, ipaProve, dotProduct,
        List.getElem_map, List.getElem_cons_zero, List.getElem_cons_succ,
        Nat.pow_zero, Fin.sum_univ_one, Fin.isValue]
      simp only [ZMod.val_mul, rangeZeroCoinsTree_lVal, rangeZeroCoinsTree_rVal, Nat.mul_mod_mod]
      simp [z3Units_val, ZMod.val_mul, Nat.mul_mod_mod, ZMod.val_one, h2v, h4v]

private lemma rangeZeroCoinsTree_accepts (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (bit : Bool) (γm1 : ℕ) (h5 : 5 ≤ F.order d)
    (hγ : γm1 = 0 ∨ (bit = false ∧ (F.rangeParamsOfVec d 0 gens).h = 0)) :
    (F.rangeZeroCoinsTree d gens bit γm1 h5).Accepts (F.rangeParamsOfVec d 0 gens)
      ((if bit then (1 : ZMod (F.order d)) else 0) • F.generator d)
      (F.rangeParamsOfVec d 0 gens).IPALeafAccepts := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let pp := F.rangeParamsOfVec d 0 gens
  have hA : (F.rangeZeroCoinsTree d gens bit γm1 h5).A =
      ∑ i, (bits (F := ZMod (F.order d)) (2 ^ 0) (if bit then 1 else 0)) i • pp.gVec i +
        ∑ i, ((bits (F := ZMod (F.order d)) (2 ^ 0) (if bit then 1 else 0)) - 1) i •
          pp.hVec i + (0 : ZMod (F.order d)) • pp.h := by
    cases bit <;> simp [rangeZeroCoinsTree, pp, bits]
  intro j m s
  have hj : j = 0 := Fin.ext (by omega)
  subst hj
  let c : Coins (ZMod (F.order d)) 0 := ⟨0, 0, 0, 0, 0, 0⟩
  let z3 := z3Units (F.order d) h5
  let γm : ZMod (F.order d) := if m = 1 then γm1 else 0
  have hv (b : Fin 2) := verifies_prove pp (v := if bit then 1 else 0)
    (by cases bit <;> decide) γm c
    ⟨z3 0, z3 m, z3 s, z3 ⟨b.val, by omega⟩, Fin.elim0⟩
  have hV : ((if bit then (1 : ℕ) else 0 : ℕ) : ZMod (F.order d)) • pp.g + γm • pp.h =
      (if bit then (1 : ZMod (F.order d)) else 0) • F.generator d := by
    rcases hγ with rfl | ⟨rfl, hh⟩
    · cases bit <;> simp [γm, pp, rangeParamsOfVec]
    · have hh' : pp.h = 0 := hh
      simp [hh']
  refine ⟨?_, fun b => ?_⟩
  · have hp := (hv 0).1
    rw [hV] at hp
    simpa [rangeZeroCoinsTree, prove, c, γm, z3, pp, t1, t2] using hp
  · have hipa := (hv b).2
    cases bit <;> simpa [rangeZeroCoinsTree, prove, c, γm, z3, hA, pp, IPATree.Accepts, IPAVerifies,
      ipaProve, ipaFinalGens, ipaFinalTarget, Params.hPrime, bits] using hipa

private lemma rangeZeroCoinsTree_asOpening (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (bit : Bool) (γm1 : ℕ) (h5 : 5 ≤ F.order d) :
    let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let t := F.rangeZeroCoinsTree d gens bit γm1 h5
    let vec : Fin (2 ^ 0) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ 0) :=
      fun _ m _ => ⟨![lVec (bits (2 ^ 0) (if bit then 1 else 0)) 0
          (z3Units (F.order d) h5 m : ZMod (F.order d))
          (z3Units (F.order d) h5 0 : ZMod (F.order d)) 0],
        ![rVec ((bits (2 ^ 0) (if bit then 1 else 0) : Fin (2 ^ 0) → ZMod (F.order d)) - 1) 0
          (z3Units (F.order d) h5 0 : ZMod (F.order d))
          (z3Units (F.order d) h5 m : ZMod (F.order d))
          (z3Units (F.order d) h5 0 : ZMod (F.order d)) 0]⟩
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) 0 (IPAWitness (ZMod (F.order d)) (2 ^ 0)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    tC.asOpening = ⟨bits (2 ^ 0) (if bit then 1 else 0),
      (bits (2 ^ 0) (if bit then 1 else 0) : Fin (2 ^ 0) → ZMod (F.order d)) - 1, 0, 0, 0, 0⟩ := by
  intro _ t vec tC
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hy1 : z3Units (F.order d) h5 0 = 1 := Units.ext (by simp [z3Units_val])
  dsimp only [Tree.asOpening, openingOfTwo, tC, t, vec, rangeZeroCoinsTree]
  congr 1
  · funext i; rw [Fin.eq_zero i]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      sub_self, Pi.zero_apply, mul_zero, lVec, z3Units_val, Fin.val_zero]
    ring
  · funext i; rw [Fin.eq_zero i]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_self, smul_zero, Pi.zero_apply,
      hy1, inv_one, Units.val_one, one_pow, mul_one, rVec, z3Units_val, Fin.val_zero]
    ring
  · funext i; simp only [sub_self, smul_zero, Pi.zero_apply]
  · funext i; simp only [sub_self, smul_zero, Pi.zero_apply]
  · simp only [sub_self, mul_zero]
  · simp only [sub_self, mul_zero]

private lemma rangeZeroCoinsTree_clear_facts (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (bit : Bool) (γm1 : ℕ) (h5 : 5 ≤ F.order d) :
    let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let t := F.rangeZeroCoinsTree d gens bit γm1 h5
    let vec : Fin (2 ^ 0) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ 0) :=
      fun _ m _ => ⟨![lVec (bits (2 ^ 0) (if bit then 1 else 0)) 0
          (z3Units (F.order d) h5 m : ZMod (F.order d))
          (z3Units (F.order d) h5 0 : ZMod (F.order d)) 0],
        ![rVec ((bits (2 ^ 0) (if bit then 1 else 0) : Fin (2 ^ 0) → ZMod (F.order d)) - 1) 0
          (z3Units (F.order d) h5 0 : ZMod (F.order d))
          (z3Units (F.order d) h5 m : ZMod (F.order d))
          (z3Units (F.order d) h5 0 : ZMod (F.order d)) 0]⟩
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) 0 (IPAWitness (ZMod (F.order d)) (2 ^ 0)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    (∀ (j : Fin (2 ^ 0)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ 0) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord) ∧
    (∀ j m s, tC.discAt j m s = ⟨0, 0, 0⟩) ∧
    (∀ j m, tC.vAt j m = if bit then 1 else 0) ∧
    (∀ j m, tC.γAt j m = if m = 1 then γm1 else 0) := by
  intro _ t vec tC
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h0 := F.rangeZeroCoinsTree_asOpening d gens bit γm1 h5
  refine ⟨fun j m s => ?_, fun j m s => ?_, fun j m => ?_, fun j m => ?_⟩
  · have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hex := F.rangeExtractLeafWord_zero_round_eq_inl d (t.y 0) ((t.leaf 0 m s).vec.w 0)
      ((t.leaf 0 m s).vec.w 1) (τx := (t.leaf 0 m s).τx.val) (μ := (t.leaf 0 m s).μ.val)
      ((vec 0 m 0).a 0) ((vec 0 m 0).b 0)
    simpa [t, vec, rangeZeroCoinsTree, prove, IPATree.toWord, ipaProve, IPAWitness.toWord,
      Nat.pow_zero, Fin.sum_univ_one, dotProduct, lVec, rVec] using hex
  · rw [Tree.discAt, h0]
    refine IPABasisDecomp.ext ?_ ?_ ?_
    · funext i; rw [Fin.eq_zero i]
      dsimp only [disc, tC, t, vec, rangeZeroCoinsTree]
      simp only [Matrix.cons_val_zero, lVec, Pi.sub_apply, Pi.zero_apply]
      ring
    · funext i; rw [Fin.eq_zero i]
      dsimp only [disc, tC, t, vec, rangeZeroCoinsTree]
      simp only [Matrix.cons_val_zero, rVec, Pi.sub_apply, Pi.zero_apply]
      ring
    · dsimp only [disc, tC, t, vec, rangeZeroCoinsTree]
      ring
  · rw [Tree.vAt, h0]
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hbd := isBitDecomp_bits (F := ZMod (F.order d)) (n := 2 ^ 0) (v := 0) (by decide)
      rw [t0_eq_of_isBitDecomp hbd]
      simp [tC, t, rangeZeroCoinsTree]
    · have hbd := isBitDecomp_bits (F := ZMod (F.order d)) (n := 2 ^ 0) (v := 1) (by decide)
      rw [t0_eq_of_isBitDecomp hbd]
      simp [tC]
  · have hlag : ∑ s : Fin 3, lagrange (t.x j m) s = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using (lagrange_sums (t.x_injective j m)).1
    have hτ (s : Fin 3) : (t.leaf j m s).τx =
        (t.z j m : ZMod (F.order d)) ^ 2 * (if m = 1 then (γm1 : ZMod (F.order d)) else 0) := by
      simp [t, rangeZeroCoinsTree, prove]
    simp only [Tree.γAt, tC, hτ, ← Finset.sum_mul, hlag, one_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 (t.z j m).ne_zero)]
    split_ifs <;> simp

private lemma honestRangeTree_pointwise (d : F.Desc) (bit : Bool) (h5 : 5 ≤ F.order d)
    (gens : Fin 4 → F.Carrier d) :
    let gw := List.ofFn fun j => F.encode d (gens j)
    let res := (if bit then F.encode d (F.generator d) else F.encode d 0,
      rangeZeroCoinsTreeWord F d gw bit 0)
    (F.rangeTreeAcceptProp d 0 gens res.1 res.2) ∧
    (∀ gens' : Fin 4 → F.Carrier d, (List.ofFn fun j => F.encode d (gens' j)) = gw →
      ¬ (F.rangeTreeAcceptProp d 0 gens' res.1 res.2 ∧
        (F.rangeExtractIPAWord d res.2).relation?.isSome)) ∧
    (∃ (V : F.Carrier d) (v γ : ℕ),
      res.1 = F.encode d V ∧ v < 2 ^ 2 ^ 0 ∧ γ < F.order d ∧
      V = (v : ZMod (F.order d)) • F.generator d +
        (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d 0 gens).h ∧
      (F.rangeExtractIPAWord d res.2).opening? = some (v, γ)) := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro gw res
  let t := F.rangeZeroCoinsTree d gens bit 0 h5
  have hacc := F.rangeZeroCoinsTree_accepts d gens bit 0 h5 (.inl rfl)
  have hword := F.rangeZeroCoinsTree_toWord d gens bit 0 h5
  obtain ⟨hleaf, hdisc, hvAt, hγAt⟩ := F.rangeZeroCoinsTree_clear_facts d gens bit 0 h5
  have hγ0 := fun j m =>
    (hγAt j m).trans (by simp : ((if m = 1 then (0 : ℕ) else 0 : ℕ) : ZMod (F.order d)) = 0)
  have hext : F.rangeExtractIPAWord d (t.toWord F d) = .opening (if bit then 1 else 0) 0 := by
    rw [F.rangeExtractIPAWord_eq_opening_of_clear d t _ hleaf hdisc
      (fun j m => Prod.ext ((hvAt j m).trans (hvAt ⟨0, Nat.two_pow_pos 0⟩ 0).symm)
        ((hγ0 j m).trans (hγ0 ⟨0, Nat.two_pow_pos 0⟩ 0).symm)),
      hγ0 ⟨0, Nat.two_pow_pos 0⟩ 0]
    simp only [ZMod.val_zero]
    congr 1
    rw [F.rangeZeroCoinsTree_asOpening d gens bit 0 h5]
    cases bit <;> simp [natOfBits, bits]
  have hVeq : (if bit then F.encode d (F.generator d) else F.encode d 0) =
      F.encode d ((if bit then (1 : ZMod (F.order d)) else 0) • F.generator d) := by
    cases bit <;> simp
  have htprop : F.rangeTreeAcceptProp d 0 gens res.1 res.2 := ⟨_, t, hVeq, hword, hacc⟩
  have hword' : rangeZeroCoinsTreeWord F d gw bit 0 = t.toWord F d := hword
  refine ⟨htprop, fun _ _ ⟨_, hrel⟩ => ?_,
    (if bit then (1 : ZMod (F.order d)) else 0) • F.generator d, if bit then 1 else 0, 0, hVeq,
    by cases bit <;> decide, (F.prime_order d).pos, ?_, ?_⟩
  · dsimp only [res] at hrel
    rw [hword', hext] at hrel
    simp [RangeExtractResultWord.relation?] at hrel
  · cases bit <;> simp
  · dsimp only [res]
    rw [hword', hext]
    rfl

/-- Honest `k = 0` completeness: whenever every supported group has order `≥ 6`,
`honestRangeTreeAdversary bit` achieves acceptance `1`, soundness failure `0`, and extracted
in-range opening probability `1`. -/
theorem honestRangeTree_completeness (setup : ℕ → PMF F.Desc) (bit : Bool) (n : ℕ)
    (h6 : ∀ d ∈ (setup n).support, 6 ≤ F.order d) :
    Game.succProbability (F.rangeTreeAcceptGame setup (fun _ => 0)
        (F.honestRangeTreeAdversary bit) n) = 1 ∧
      Game.succProbability (F.rangeTreeSoundGame setup (fun _ => 0)
        (F.honestRangeTreeAdversary bit) n) = 0 ∧
      Game.succProbability (F.rangeTreeExtractSuccGame setup (fun _ => 0)
        (F.honestRangeTreeAdversary bit) n) = 1 := by
  classical
  refine ⟨Game.succProbability_eq_one_of_support fun b hb => ?_,
    Game.succProbability_eq_zero_of_support fun b hb => ?_,
    Game.succProbability_eq_one_of_support fun b hb => ?_⟩
  · supp_cases hb [rangeTreeAcceptGame, honestRangeTreeAdversary] with ⟨d, hd, gw, hgw, rfl⟩
    obtain ⟨gens, rfl, _⟩ := F.mem_support_vectorSampleGensWord n d 4 (h6 d hd) hgw
    exact decide_eq_true
      ⟨gens, rfl, (F.honestRangeTree_pointwise d bit (Nat.le_of_succ_le (h6 d hd)) gens).1⟩
  · supp_cases hb [rangeTreeSoundGame, honestRangeTreeAdversary] with ⟨d, hd, gw, hgw, rfl⟩
    obtain ⟨gens, rfl, _⟩ := F.mem_support_vectorSampleGensWord n d 4 (h6 d hd) hgw
    exact decide_eq_false fun ⟨gens', hg', hbad⟩ =>
      (F.honestRangeTree_pointwise d bit (Nat.le_of_succ_le (h6 d hd)) gens).2.1 gens' hg' hbad
  · supp_cases hb [rangeTreeExtractSuccGame, honestRangeTreeAdversary] with ⟨d, hd, gw, hgw, rfl⟩
    obtain ⟨gens, rfl, _⟩ := F.mem_support_vectorSampleGensWord n d 4 (h6 d hd) hgw
    have hp := F.honestRangeTree_pointwise d bit (Nat.le_of_succ_le (h6 d hd)) gens
    exact decide_eq_true ⟨gens, rfl, hp.1, hp.2.2⟩

/-- Under without-replacement non-identity generator sampling, `rangeZeroHCollisionAdversary` never
wins `rangeTreeSoundGame` (`succProbability = 0` on every setup and every `n`). -/
theorem succProbability_rangeTreeSoundGame_zeroHCollision_eq_zero (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    Game.succProbability (F.rangeTreeSoundGame setup (fun _ => 0)
      F.rangeZeroHCollisionAdversary n) = 0 := by
  classical
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [rangeTreeSoundGame, rangeZeroHCollisionAdversary] with ⟨d, _, gw, hgw, rfl⟩
  rw [decide_eq_false_iff_not]
  rintro ⟨gens, hgwEq, ⟨V, t, hV, htWord, htAcc⟩, _⟩
  by_cases h6 : 6 ≤ F.order d
  · have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    obtain ⟨gens', hgens', hnz, _⟩ := F.mem_support_vectorSampleGensWord n d 4 h6 hgw
    obtain rfl : gens = gens' := F.ofFn_encode_injective d 4 (hgwEq.trans hgens')
    have hV0 : V = 0 := (F.encode_injective d hV).symm
    have hpc := (htAcc 0 1 0).1
    simp only [rangeZeroCoinsTreeWord, Tree.toWord, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, Fin.isValue, Fin.succ_zero_eq_one, RangeIPATreeWord.mk.injEq, List.cons.injEq,
      RangeIPAYNodeWord.mk.injEq, RangeIPAZNodeWord.mk.injEq, RangeIPALeafWord.mk.injEq,
      Bool.false_eq_true, ↓reduceIte, mul_one] at htWord
    have hy : (t.y 0 : ZMod (F.order d)) = 1 := by
      rw [← ZMod.natCast_zmod_val (t.y 0 : ZMod (F.order d)), ← htWord.2.2.1.1, Nat.cast_one]
    have hyn := htWord.2.2.2.1
    have hz : (t.z 0 1 : ZMod (F.order d)) = 2 := by
      rw [← ZMod.natCast_zmod_val (t.z 0 1 : ZMod (F.order d)), ← hyn.1.2.1, Nat.cast_ofNat]
    have hzn1 := hyn.2.2.1
    have hT1 : t.T₁ 0 1 = 0 := (F.encode_injective d hzn1.1).symm
    have hT2 : t.T₂ 0 1 = 0 := (F.encode_injective d hzn1.2.1).symm
    have hlf := hzn1.2.2.2.1
    have hτx : (t.leaf 0 1 0).τx = 4 := by
      rw [← ZMod.natCast_zmod_val (t.leaf 0 1 0).τx, ← hlf.1, ZMod.natCast_mod, Nat.cast_ofNat]
    have htHat : (t.leaf 0 1 0).tHat = -10 := by
      rw [← ZMod.natCast_zmod_val (t.leaf 0 1 0).tHat, ← hlf.2.2.1, ZMod.natCast_mod, Nat.cast_mul,
        subModNat, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 2 < F.order d), Nat.zero_add,
        ZMod.natCast_mod, Nat.cast_sub (by omega : 2 ≤ F.order d), ZMod.natCast_self,
        ZMod.natCast_mod]
      norm_num
    have hdel : delta (2 ^ 0) (1 : ZMod (F.order d)) 2 = -10 := by
      simp [delta, powVec]
      norm_num
    simp only [Params.PolyCheck, hV0, hy, hz, hT1, hT2, hτx, htHat, hdel, smul_zero, add_zero,
      zero_add] at hpc
    have h4h : (4 : ZMod (F.order d)) • (F.rangeParamsOfVec d 0 gens).h = 0 := by
      simpa only [add_eq_left] using hpc
    have h4nz : (4 : ZMod (F.order d)) ≠ 0 := fun h => by
      rw [show (4 : ZMod (F.order d)) = ((4 : ℕ) : ZMod (F.order d)) by norm_num,
        ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
    exact hnz 2 (by
      simpa [rangeParamsOfVec, smul_smul, inv_mul_cancel₀ h4nz] using
        congrArg ((4 : ZMod (F.order d))⁻¹ • ·) h4h)
  · rw [F.vectorSampleGensWord_of_lt n d (by omega), ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hgw
    subst hgw
    have hlen := congrArg List.length hgwEq
    simp at hlen

private def rangeSmallOrderTreeWord (M : ℕ) (d : F.Desc) (gw : List (List Bool)) :
    RangeIPATreeWord :=
  let q := F.order d
  let eg := ofBits (F.findExpAux d (gw.getD 0 (F.encode d 0)) M)
  let eh := ofBits (F.findExpAux d (gw.getD 1 (F.encode d 0)) M)
  let e := ofBits (F.findExpAux d (gw.getD 2 (F.encode d 0)) M)
  let invE := invModNat q e
  let α₁ := ((q - (eg + eh) % q) * invE) % q
  let A := F.smul (d, q - 1, gw.getD 1 (F.encode d 0))
  let zNodes := [0, 1, 2].map fun m =>
    let lNat := subModNat q (if m = 1 then 1 else 0) (m + 1)
    let rNat := ((m + 1) * (m + 1) + (m + 1) - if m = 1 then 0 else 1) % q
    let τx := if m = 1 then 0 else ((m + 1) * (m + 1) * invE) % q
    let μ := if m = 1 then α₁ else 0
    let tHat := (lNat * rNat) % q
    let leafTree : IPATreeWord := ⟨[], [⟨[lNat], [rNat]⟩]⟩
    let lf : RangeIPALeafWord := ⟨τx, μ, tHat, 1, 2, leafTree, leafTree⟩
    ⟨F.encode d 0, F.encode d 0, [1, 2, 3], [lf, lf, lf]⟩
  ⟨A, F.encode d 0, [1], [⟨[1, 2, 3], zNodes⟩]⟩

/-- Bounded-order `k = 0` range-proof collision attacker: solves discrete logs of the sampled
generators up to order `M` and forges a Pedersen commitment collision on `V = F.generator d`
(opening as `(0, e⁻¹)` at `z = 1, 3` and `(1, 0)` at `z = 2`, where `h = e • g`). -/
def rangeSmallOrderCollisionAdversary (M : ℕ) : F.RangeTreeAdversary :=
  fun _ input => pure (F.encode input.1 (F.generator input.1),
    F.rangeSmallOrderTreeWord M input.1 input.2)

/-- `rangeSmallOrderCollisionAdversary M` is uniform strict PPT for every fixed bound `M : ℕ`. -/
theorem isPPT_rangeSmallOrderCollisionAdversary (M : ℕ) :
    (F.rangeSmallOrderCollisionAdversary M).IsPPT := by
  let EIn := encProd encUnary (encProd F.encDesc (encList encBits))
  have hget (idx : ℕ) : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) => a.2.2.getD idx (F.encode a.2.1 0)) EIn encBits :=
    ComputableInPolyTime.listGetD_dyn (by dsimp only [EIn]; realize_ppt) (.const idx)
      (by dsimp only [EIn]; realize_ppt)
  have _ := hget 0
  have _ := hget 1
  have _ := hget 2
  have hm (m : ℕ) : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) =>
        let q := F.order a.2.1
        let eg := ofBits (F.findExpAux a.2.1 (a.2.2.getD 0 (F.encode a.2.1 0)) M)
        let eh := ofBits (F.findExpAux a.2.1 (a.2.2.getD 1 (F.encode a.2.1 0)) M)
        let e := ofBits (F.findExpAux a.2.1 (a.2.2.getD 2 (F.encode a.2.1 0)) M)
        let invE := invModNat q e
        let α₁ := ((q - (eg + eh) % q) * invE) % q
        let lNat := subModNat q (if m = 1 then 1 else 0) (m + 1)
        let rNat := ((m + 1) * (m + 1) + (m + 1) - if m = 1 then 0 else 1) % q
        let τx := if m = 1 then 0 else ((m + 1) * (m + 1) * invE) % q
        let μ := if m = 1 then α₁ else 0
        let tHat := (lNat * rNat) % q
        let leafTree : IPATreeWord := ⟨[], [⟨[lNat], [rNat]⟩]⟩
        let lf : RangeIPALeafWord := ⟨τx, μ, tHat, 1, 2, leafTree, leafTree⟩
        (⟨F.encode a.2.1 0, F.encode a.2.1 0, [1, 2, 3], [lf, lf, lf]⟩ : RangeIPAZNodeWord))
      EIn encRangeIPAZNodeWord := by
    by_cases hm1 : m = 1
    · simp only [hm1, ↓reduceIte]
      dsimp only [EIn]
      realize_ppt
    · simp only [hm1, ↓reduceIte]
      dsimp only [EIn]
      realize_ppt
  have hzNodes := ComputableInPolyTime.mapConst [0, 1, 2] fun m _ => hm m
  have htree : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) => F.rangeSmallOrderTreeWord M a.2.1 a.2.2)
      EIn encRangeIPATreeWord := by
    dsimp only [EIn]
    realize_ppt [rangeSmallOrderTreeWord]
  have hV : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List (List Bool) => F.encode a.2.1 (F.generator a.2.1))
      EIn encBits := by
    dsimp only [EIn]
    realize_ppt
  dsimp only [RangeTreeAdversary.IsPPT, rangeSmallOrderCollisionAdversary]
  exact (hV.prod htree).isPPTOn

private noncomputable def rangeSmallOrderTree (d : F.Desc) {M : ℕ}
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (h6 : 6 ≤ F.order d) :
    Tree (ZMod (F.order d)) (F.Carrier d) 0 (IPALeaf (ZMod (F.order d)) (F.Carrier d) 0) :=
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let pp := F.rangeParamsOfVec d 0 gens
  let z3 := z3Units q (by omega)
  let y1 : Fin (2 ^ 0) → (ZMod q)ˣ := fun _ => z3 0
  let w2 : Fin 2 → (ZMod q)ˣ := fun i => z3 ⟨i.val, by omega⟩
  let eg := (ofBits (F.findExpAux d (F.encode d (gens 0)) M) : ZMod q)
  let eh := (ofBits (F.findExpAux d (F.encode d (gens 1)) M) : ZMod q)
  let e := (ofBits (F.findExpAux d (F.encode d (gens 2)) M) : ZMod q)
  let c (m : Fin 3) : Coins (ZMod q) 0 := ⟨if m = 1 then -(eg + eh) * e⁻¹ else 0, 0, 0, 0, 0, 0⟩
  let pf (m s : Fin 3) := prove pp (if m = 1 then 1 else 0) (if m = 1 then 0 else e⁻¹)
    (c m) ⟨y1 0, z3 m, z3 s, w2 0, Fin.elim0⟩
  { A := -pp.hVec 0
    S := 0
    y := y1
    y_injective := fun a b _ => Fin.ext (by omega)
    z := fun _ => z3
    z_injective := fun _ => z3Units_injective q (by omega)
    T₁ := fun _ _ => 0
    T₂ := fun _ _ => 0
    x := fun _ _ s => (z3 s : ZMod q)
    x_injective := fun _ _ a b h => z3Units_injective q (by omega) (Units.ext h)
    leaf := fun _ m s =>
      { τx := (pf m s).τx
        μ := (pf m s).μ
        tHat := (pf m s).tHat
        vec := ⟨w2, z3Units_zero_ne_one q (by omega),
          fun _ => .leaf (pf m s).ipa.finalA (pf m s).ipa.finalB⟩ } }

private lemma rangeSmallOrderTree_toWord (d : F.Desc) {M : ℕ}
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (h6 : 6 ≤ F.order d) :
    F.rangeSmallOrderTreeWord M d (List.ofFn fun j => F.encode d (gens j)) =
      (F.rangeSmallOrderTree (M := M) d gens h6).toWord F d := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  set q := F.order d
  let f (w : List Bool) := ofBits (F.findExpAux d w M)
  let e := f (F.encode d (gens 2))
  have hinvE : (invModNat q e : ZMod q) = (e : ZMod q)⁻¹ := by
    by_cases he : (e : ZMod q) = 0
    · simp [invModNat, ZMod.natCast_mod, he, zero_pow (by omega : q - 2 ≠ 0)]
    · exact invModNat_cast he
  have hmodVal {x : ℕ} {z : ZMod q} (h : (x : ZMod q) = z) : x % q = z.val := by
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt x (F.prime_order d).pos), ZMod.natCast_mod, h]
  simp only [rangeSmallOrderTreeWord, Tree.toWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    show 0 < 2 * 2 ^ 0 + 2 by decide, show 1 < 2 * 2 ^ 0 + 2 by decide, show 2 < 2 * 2 ^ 0 + 2 by
      decide, ↓reduceDIte, Option.getD_some, Fin.mk_zero, Fin.mk_one, show (⟨2, by decide⟩ : Fin
      (2 * 2 ^ 0 + 2)) = 2 from rfl, F.smul_encode, Nat.cast_sub (F.prime_order d).one_lt.le,
    ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_smul]
  refine RangeIPATreeWord.ext rfl (by simp [rangeSmallOrderTree])
    (by simp [List.ofFn_succ, rangeSmallOrderTree, z3Units_val_val]) ?_
  rw [List.ofFn_succ, List.ofFn_zero]
  refine List.cons_eq_cons.mpr ⟨RangeIPAYNodeWord.ext
    (by simp [List.ofFn_succ, rangeSmallOrderTree, z3Units_val_val])
    (List.ext_getElem (by simp) fun m hm _ => ?_), rfl⟩
  have hm3 : m < 3 := by simpa using hm
  have hm' : [0, 1, 2][m]'hm3 = m := by rcases m with _ | _ | _ | m <;> first | rfl | omega
  simp only [List.getElem_map, List.getElem_ofFn, hm']
  refine RangeIPAZNodeWord.ext (by simp [rangeSmallOrderTree]) (by simp [rangeSmallOrderTree])
    (by simp [List.ofFn_succ, rangeSmallOrderTree, z3Units_val_val])
    (List.ext_getElem (by simp) fun s hs _ => ?_)
  have h3 : s < 3 := by simpa using hs
  have hs' (x : RangeIPALeafWord) : [x, x, x][s]'h3 = x := by
    rcases s with _ | _ | _ | s <;> first | rfl | omega
  simp only [hs', List.getElem_ofFn, rangeSmallOrderTree, prove, IPATree.toWord, ipaProve,
    dotProduct, Nat.pow_zero, Fin.sum_univ_one, Fin.isValue, RangeIPALeafWord.mk.injEq,
    IPATreeWord.mk.injEq, IPAWitnessWord.mk.injEq, List.cons.injEq, z3Units_val_val, zero_mul,
    zero_add, add_zero]
  have hl := rangeZeroCoinsTree_lVal q (by omega) (decide (m = 1)) ⟨m, hm3⟩ ⟨s, h3⟩
  have hr := rangeZeroCoinsTree_rVal q (by omega) (decide (m = 1)) ⟨m, hm3⟩ ⟨s, h3⟩
  rcases eq_or_ne m 1 with rfl | h1
  · have hα := hmodVal (x := (q - (f (F.encode d (gens 0)) + f (F.encode d (gens 1))) % q) *
        invModNat q e) (by rw [Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ (F.prime_order d).pos).le,
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_add, hinvE])
    simp only [↓reduceIte, Fin.val_one, Fin.mk_one, decide_eq_true_eq, e, f, q] at hα hl hr ⊢
    simp [hα, ZMod.val_mul, hl, hr, Nat.mul_mod_mod]
  · have hτ := hmodVal (x := (m + 1) * (m + 1) * invModNat q e)
      (z := (z3Units q (by omega) ⟨m, hm3⟩ : ZMod q) ^ 2 * (e : ZMod q)⁻¹)
      (by simp [hinvE, sq, z3Units_val])
    simp only [h1, Fin.ext_iff, Fin.val_one, decide_eq_true_eq, ↓reduceIte, e, f, q] at hτ hl hr ⊢
    simp [hτ, ZMod.val_mul, hl, hr, Nat.mul_mod_mod]

open Classical in
/-- **Bounded-order range-proof collision witness:** whenever every supported group at `n` has
prime order in `[6, M]`, `rangeSmallOrderCollisionAdversary M` wins `rangeTreeSoundGame` with
probability `1` even over without-replacement nonzero distinct generators. -/
theorem succProbability_rangeTreeSoundGame_smallOrderCollision (setup : ℕ → PMF F.Desc) (M : ℕ)
    {n : ℕ} (h6 : ∀ d ∈ (setup n).support, 6 ≤ F.order d)
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    Game.succProbability (F.rangeTreeSoundGame setup (fun _ => 0)
      (F.rangeSmallOrderCollisionAdversary M) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [rangeTreeSoundGame, rangeSmallOrderCollisionAdversary] with ⟨d, hd, gw, hgw, rfl⟩
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let f (w : List Bool) := ofBits (F.findExpAux d w M)
  let z3 := z3Units q (Nat.le_of_succ_le (h6 d hd))
  obtain ⟨gens, rfl, hnz, _⟩ := F.mem_support_vectorSampleGensWord n d 4 (h6 d hd) hgw
  let pp := F.rangeParamsOfVec d 0 gens
  let t := F.rangeSmallOrderTree (M := M) d gens (h6 d hd)
  have hword := F.rangeSmallOrderTree_toWord (M := M) d gens (h6 d hd)
  have hdl (x) : (f (F.encode d x) : ZMod q) • F.generator d = x := by
    obtain ⟨α, rfl⟩ := F.smul_generator_surjective d x
    rw [F.ofBits_findExpAux_eq d α M (le_trans (ZMod.val_lt α).le (hM d hd))]
  let e : ZMod q := f (F.encode d (gens 2))
  have he_nz : e ≠ 0 := fun h => hnz 2 (by simpa [e, h] using (hdl (gens 2)).symm)
  have hacc : t.Accepts pp (F.generator d) pp.IPALeafAccepts := fun j m s => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    let α₁ : ZMod q := -((f (F.encode d (gens 0)) : ZMod q) + f (F.encode d (gens 1))) * e⁻¹
    have hv (b : Fin 2) := verifies_prove pp (v := if m = 1 then 1 else 0) (by split_ifs <;> decide)
      (if m = 1 then 0 else e⁻¹) ⟨if m = 1 then α₁ else 0, 0, 0, 0, 0, 0⟩
      ⟨z3 0, z3 m, z3 s, z3 ⟨b.val, by omega⟩, Fin.elim0⟩
    have hV : e⁻¹ • gens 2 = F.generator d := by
      rw [← hdl (gens 2), smul_smul, inv_mul_cancel₀ he_nz, one_smul]
    have hA : pp.gVec 0 + α₁ • pp.h = -pp.hVec 0 := by
      change gens 0 + α₁ • gens 2 = -gens 1
      rw [← hdl (gens 0), ← hdl (gens 1), ← hdl (gens 2), smul_smul, ← add_smul, ← neg_smul,
        mul_assoc, inv_mul_cancel₀ he_nz, mul_one, neg_add, add_neg_cancel_left]
    simp only [α₁, e, f, q, neg_add_rev] at hA hV
    by_cases hm1 : m = 1 <;> refine ⟨by simpa [t, rangeSmallOrderTree, prove, pp, z3, α₁, e, f, q,
      hm1, t1, t2, rangeParamsOfVec, hV] using (hv 0).1, fun b => by simpa [t, rangeSmallOrderTree,
      prove, pp, z3, α₁, e, f, q, hm1, Verifies, IPATree.Accepts, IPAVerifies, ipaProve,
      ipaFinalGens, ipaFinalTarget, Params.hPrime, bits, -neg_mul, hA] using (hv b).2⟩
  let vec : Fin 1 → Fin 3 → Fin 3 → IPAWitness (ZMod q) 1 := fun _ m _ =>
    ⟨![lVec (bits 1 (if m = 1 then 1 else 0)) 0 (z3 m) (z3 0) 0],
     ![rVec (bits 1 (if m = 1 then 1 else 0) - 1) 0 (z3 0) (z3 m) (z3 0) 0]⟩
  refine decide_eq_true ⟨gens, rfl, ⟨F.generator d, t, rfl, hword, hacc⟩, hword.symm ▸
    F.rangeExtractIPAWord_eq_relation_of_clear d t vec (fun j m s => by
      obtain rfl : j = 0 := Fin.ext (by omega)
      simpa [t, vec, rangeSmallOrderTree, prove, IPATree.toWord, ipaProve, IPAWitness.toWord,
        Nat.pow_zero, Fin.sum_univ_one, dotProduct, lVec, rVec, z3] using
        F.rangeExtractLeafWord_zero_round_eq_inl d (z3 0) (z3 0) (z3 1)
          (τx := (t.leaf 0 m s).τx.val) (μ := (t.leaf 0 m s).μ.val) ((vec 0 m 0).a 0)
          ((vec 0 m 0).b 0)) (j₁ := 0) (m₁ := 1) fun hpair => by
      have hp2 := (Prod.mk.inj hpair).2
      simp only [Tree.γAt, Fin.mk_zero, t, rangeSmallOrderTree, prove, Fin.zero_ne_one, ↓reduceIte,
        zero_mul, zero_add, mul_zero, Finset.sum_const_zero] at hp2
      rw [← Finset.sum_mul, show ∑ s, lagrange (fun s => (z3 s).val) s = 1 by simpa only [t,
          rangeSmallOrderTree, Fin.sum_univ_three, add_assoc] using
          (lagrange_sums (t.x_injective 0 0)).1, one_mul, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (z3 0).ne_zero), one_mul] at hp2
      exact inv_ne_zero he_nz hp2.symm⟩

-- Checked input-reading non-vacuity witness for `WithinRangeTreeControl`:
-- `honestRangeTreeAdversary` reads both group descriptor `input.1` and generators `input.2`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinRangeTreeControl n B (F.honestRangeTreeAdversary false) :=
  exists_withinControlProfile_of_isPPTOn (F.isPPT_honestRangeTreeAdversary false)

end CompletenessAndSharpness

end Cslib.Crypto.PrimeOrderGroupFamily
