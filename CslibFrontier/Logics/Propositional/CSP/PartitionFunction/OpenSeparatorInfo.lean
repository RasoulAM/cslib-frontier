/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.OpenSeparator
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.MutualInformation.SeparatorBottleneck
import CslibFrontier.Probability.PMF.Simplex

/-!
# Mutual information bounds across open-variable CSP separators

Connects the nonnegative separator factorization of
`CslibFrontier/Logics/Propositional/CSP/PartitionFunction/OpenSeparator.lean` to the
mutual-information bottleneck in
`CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean` without adding
`MutualInformation` imports to any algebraic CSP module:

* Given a nonnegative-weight CSP `F` over `declared` with `X ∪ Y ⊆ declared` and positive
  partition function `Z = F.partitionFunctionOn wt declared`, normalizing
  `F.openPartitionFunctionOn wt declared (X ∪ Y)` by `Z` defines a joint distribution
  `openPartitionPMF` on `(X → D) × (Y → D)`.
* When `F = F₁ ++ F₂` shares only separator variables `B`, `mutualInfo_openPartitionPMF_le` bounds
  `I(X; Y) ≤ B.card * log₂ |D|`, and `mutualInfo_openPartitionPMF_eq_zero_of_disjoint` yields
  `I(X; Y) = 0` when `B = ∅`.

## Main definitions

* `Cslib.Logic.PL.CSP.openPartitionPMF`: normalized Gibbs marginal distribution on
  `(X → D) × (Y → D)` for a weighted CSP.

## Main results

* `Cslib.Logic.PL.CSP.openPartitionPMF_apply_toReal`: pointwise real probability mass of
  `openPartitionPMF`.
* `Cslib.Logic.PL.CSP.mutualInfo_openPartitionPMF_le`: `I(X; Y) ≤ B.card * log₂ |D|` across a
  CSP separator `B`.
* `Cslib.Logic.PL.CSP.mutualInfo_openPartitionPMF_eq_zero_of_disjoint`: `I(X; Y) = 0` when `F₁`
  and `F₂` share no variables (`B = ∅`).

## References

* Built on `CslibFrontier/Logics/Propositional/CSP/PartitionFunction/OpenSeparator.lean` by
  Phillipp Schoppmann and Samuel Schlesinger,
  `CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean` by Phillipp Schoppmann,
  and `CslibFrontier/Logics/Propositional/CSP/PartitionFunction/Properties.lean` by Samuel
  Schlesinger (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0).
-/

public section

namespace Cslib.Logic.PL.CSP

open Cslib.Probability.PMF

variable {Rel V D : Type*}

private lemma sum_openPartitionFunctionOn_eq [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → ℝ) (F : CSP Rel V) {X Y declared : Finset V}
    (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared) :
    (∑ p : (X → D) × (Y → D),
        F.openPartitionFunctionOn wt declared (X ∪ Y) (Equiv.piFinsetUnion (fun _ => D) hXY p)) =
      F.partitionFunctionOn wt declared := by
  rw [Equiv.sum_comp (Equiv.piFinsetUnion (fun _ => D) hXY)]
  simp_rw [openPartitionFunctionOn_eq_marginal wt F hopen]
  exact Cslib.BitString.ScopedTensor.sum_marginal (fun _ => D) hopen _

/-- Gibbs marginal joint distribution on `(X → D) × (Y → D)` induced by a nonnegative-weight CSP
`F` over `declared` (with `X ∪ Y ⊆ declared`) and positive partition function
`Z = F.partitionFunctionOn wt declared`. -/
noncomputable def openPartitionPMF [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → ℝ) (hwt : ∀ r w, 0 ≤ wt r w) (F : CSP Rel V)
    {X Y declared : Finset V} (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared)
    (hZ : 0 < F.partitionFunctionOn wt declared) :
    PMF ((X → D) × (Y → D)) :=
  ofRealWeights
    (w := fun p =>
      F.openPartitionFunctionOn wt declared (X ∪ Y) (Equiv.piFinsetUnion (fun _ => D) hXY p) /
        F.partitionFunctionOn wt declared)
    ⟨fun _ => div_nonneg (openPartitionFunctionOn_nonneg wt hwt F declared (X ∪ Y) _) hZ.le,
      by rw [← Finset.sum_div, sum_openPartitionFunctionOn_eq wt F hXY hopen, div_self hZ.ne']⟩

/-- Pointwise real probability mass of `openPartitionPMF`. -/
@[simp, scoped grind =]
theorem openPartitionPMF_apply_toReal [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → ℝ) (hwt : ∀ r w, 0 ≤ wt r w) (F : CSP Rel V)
    {X Y declared : Finset V} (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared)
    (hZ : 0 < F.partitionFunctionOn wt declared) (x : X → D) (y : Y → D) :
    (openPartitionPMF wt hwt F hXY hopen hZ (x, y)).toReal =
      F.openPartitionFunctionOn wt declared (X ∪ Y)
        (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) /
        F.partitionFunctionOn wt declared :=
  ofRealWeights_toReal _ (x, y)

/-- **Mutual information bottleneck across a CSP separator.** When `F₁` and `F₂` share only
separator variables `B`, the open-variable Gibbs marginal `openPartitionPMF` satisfies
`I(X; Y) ≤ B.card * log₂ |D|`. -/
theorem mutualInfo_openPartitionPMF_le [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → ℝ) (hwt : ∀ r w, 0 ≤ wt r w) {X Y B d₁ d₂ declared : Finset V}
    {F₁ F₂ : CSP Rel V} (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared)
    (hB : B ⊆ declared \ (X ∪ Y)) (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B)
    (hdisj : Disjoint d₁ d₂) (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁)
    (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂)
    (hZ : 0 < (F₁ ++ F₂).partitionFunctionOn wt declared) :
    mutualInfo (openPartitionPMF wt hwt (F₁ ++ F₂) hXY hopen hZ) ≤
      (B.card : ℝ) * Real.logb 2 (Fintype.card D) := by
  have hfac := hasNonnegFactorization_of_toReal_eq_div
    (openPartitionPMF wt hwt (F₁ ++ F₂) hXY hopen hZ)
    (hasNonnegFactorization_openPartitionFunctionOn wt hwt hXY hB hpart hdisj h₁ h₂)
    (openPartitionPMF_apply_toReal wt hwt (F₁ ++ F₂) hXY hopen hZ)
  have hmi := mutualInfo_le_log_card_of_hasNonnegFactorization _ hfac
  simpa only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.logb_pow] using hmi

/-- **Empty-separator independence for open-variable CSPs.** When `F₁` and `F₂` share no
variables (`B = ∅`), the open-variable Gibbs marginal has zero mutual information between
`X` and `Y`. -/
theorem mutualInfo_openPartitionPMF_eq_zero_of_disjoint [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → ℝ) (hwt : ∀ r w, 0 ≤ wt r w) {X Y d₁ d₂ declared : Finset V}
    {F₁ F₂ : CSP Rel V} (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared)
    (hpart : d₁ ∪ d₂ = declared \ (X ∪ Y)) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ d₂)
    (hZ : 0 < (F₁ ++ F₂).partitionFunctionOn wt declared) :
    mutualInfo (openPartitionPMF wt hwt (F₁ ++ F₂) hXY hopen hZ) = 0 := by
  refine le_antisymm ?_ (mutualInfo_nonneg _)
  have hle := mutualInfo_openPartitionPMF_le wt hwt (B := ∅) hXY hopen (Finset.empty_subset _)
    (by simpa using hpart) hdisj (by simpa using h₁) (by simpa using h₂) hZ
  simpa using hle

end Cslib.Logic.PL.CSP
