/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupThreshold

/-!
# The retention bit of a group

A group keeps a candidate (`RetentionInputDigits.retains`) if the candidate has a representative
and the prefix of the half entry size at its representative exceeds the prefix of the cutoff of
the group, both through the place `retentionPlace (b + 2) 6 ηBits d` for the slack `d` of the
group. The clamped row computes this bit as `ClampedRowDigits.keep`. This file names it on the
encoded row of a task (`encodedKeep`), as the specialization of `ClampedRowDigits.keep` to the
encoded row and increment, so that the row iteration and the procedures of a group read one
definition. It unfolds the bit into the representative test and the comparison of the half entry
size of the input entry with the cutoff over the threshold inputs.

## Main definitions

* `encodedKeep`: the retention bit of a candidate of a group.

## Main results

* `encodedKeep_eq`: the retention bit is the representative test and the comparison of the half
  entry size with the cutoff.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The retention bit of a group -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The retention bit** of the candidate `c'` of the group `j` (`ClampedRowDigits.keep` of the
encoded row and increment, with the capacities of `concreteParams.K` and the clamp exponent
`c + 4 + margin`). -/
@[expose] noncomputable def encodedKeep (j c' : ℕ) : Bool :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).keep
    (encodedCandidateRow read p N τ M σ x) concreteParams.K (c + 4 + margin) ηBits M
    (encodedIncrement read p N ζBits c margin τ M σ x) j c'

open Classical in
/-- The retention bit is the representative test and the comparison of the half entry size of the
input entry (`encodedCandidateEntry`) with the cutoff over the threshold inputs
(`encodedCutoffOperand`). -/
theorem encodedKeep_eq (j c' : ℕ) :
    encodedKeep read p N ζBits ηBits c margin τ M σ x j c' =
      (decide (IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c') &&
        decide (0 < cmpPrefix (fun t => (halfSizeDigits
          (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c') t).val)
          (fun t => (retentionCutoffExpr.digits
            (encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j) t).val)
          (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j)))) := by
  unfold encodedKeep ClampedRowDigits.keep RetentionInputDigits.retains retentionDecision
    encodedCandidateEntry
  dsimp only
  rw [representatives_eq]
  by_cases h : IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c'
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.1
    simp only [h, ↓reduceIte, hy, Option.isSome_some, Option.elim_some, decide_true,
      Bool.true_and]
    rfl
  · simp [h]

end Task

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
