/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor
import CslibFrontier.Probability.MutualInformation.SeparatorBottleneck
import CslibFrontier.Probability.PMF.Simplex

/-!
# Mutual information bounds across dependent-alphabet local-constraint separators

Connects the nonnegative separator factorization for dependent-alphabet local-constraint tables in
`CslibFrontier/Foundations/LinearAlgebra/Matrix/SeparatorFactor.lean` to the mutual-information
bottleneck in `CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean` without
adding `MutualInformation` imports to any `Foundations/` module.

For arbitrary dependent finite alphabets `A : ι → Type*` (requiring no `Inhabited` instance),
normalizing a nonnegative local-constraint table with positive total weight `Z > 0` defines a
joint distribution `openConstraintTablePMF` on `((i : X) → A i) × ((i : Y) → A i)`. Whenever two
constraint families `C₁` and `C₂` have scopes in `X ∪ (B ∪ I₁)` and `Y ∪ (B ∪ I₂)` with disjoint
interiors `I₁` and `I₂`, `mutualInfo_openConstraintTablePMF_le` bounds
`I(X; Y) ≤ ∑ i ∈ B, log₂ |A i|` via
`Cslib.ForMathlib.Matrix.hasNonnegFactorization_openConstraintTable` and
`Cslib.Probability.PMF.mutualInfo_le_log_of_nonnegRank_le`.

## Main definitions

* `Cslib.Probability.PMF.openConstraintTablePMF`: normalized joint distribution on
  `((i : X) → A i) × ((i : Y) → A i)` for a dependent-alphabet local-constraint table.

## Main results

* `Cslib.Probability.PMF.openConstraintTablePMF_apply_toReal`: pointwise real probability mass of
  `openConstraintTablePMF`.
* `Cslib.Probability.PMF.mutualInfo_openConstraintTablePMF_le`: `I(X; Y) ≤ ∑ i ∈ B, log₂ |A i|`
  for dependent-alphabet local-constraint tables without `Inhabited`.

## References

* Built on `CslibFrontier/Foundations/LinearAlgebra/Matrix/SeparatorFactor.lean` by Phillipp
  Schoppmann and Samuel Schlesinger and
  `CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean` by Phillipp Schoppmann
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0).
-/

public section

namespace Cslib.Probability.PMF

variable {ι γ : Type*}

private lemma sum_openConstraintTable_eq [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    {X Y H : Finset ι} (hXY : Disjoint X Y) (hExtInt : Disjoint (X ∪ Y) H)
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → ℝ) (C : Finset γ) :
    (∑ p : ((i : X) → A i) × ((i : Y) → A i),
      ∑ h : (i : H) → A i,
        ∏ c ∈ C,
          if hc : scope c ⊆ (X ∪ Y) ∪ H then
            weight c fun i =>
              Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY p, h)
                ⟨i.val, hc i.property⟩
          else 0) =
      ∑ z : (i : ↥((X ∪ Y) ∪ H)) → A i,
        ∏ c ∈ C,
          if hc : scope c ⊆ (X ∪ Y) ∪ H then
            weight c fun i => z ⟨i.val, hc i.property⟩
          else 0 := by
  rw [Equiv.sum_comp (Equiv.piFinsetUnion A hXY) (g := fun xy =>
        ∑ h : (i : H) → A i,
          ∏ c ∈ C,
            if hc : scope c ⊆ (X ∪ Y) ∪ H then
              weight c fun i => Equiv.piFinsetUnion A hExtInt (xy, h) ⟨i.val, hc i.property⟩
            else 0),
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piFinsetUnion A hExtInt) _ _ fun _ => rfl

/-- Normalized joint PMF on `((i : X) → A i) × ((i : Y) → A i)` induced by a dependent-alphabet
local-constraint table with nonnegative weights and positive total partition function `Z > 0`.
Requires no `Inhabited` instance on the coordinate alphabets `A i`. -/
noncomputable def openConstraintTablePMF [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    {X Y H : Finset ι} (hXY : Disjoint X Y) (hExtInt : Disjoint (X ∪ Y) H)
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → ℝ)
    (C : Finset γ) (hnonneg : ∀ c ∈ C, ∀ τ, 0 ≤ weight c τ)
    (hZ : 0 < ∑ z : (i : ↥((X ∪ Y) ∪ H)) → A i,
      ∏ c ∈ C,
        if hc : scope c ⊆ (X ∪ Y) ∪ H then
          weight c fun i => z ⟨i.val, hc i.property⟩
        else 0) :
    PMF (((i : X) → A i) × ((i : Y) → A i)) :=
  ofRealWeights
    (w := fun p =>
      (∑ h : (i : H) → A i,
        ∏ c ∈ C,
          if hc : scope c ⊆ (X ∪ Y) ∪ H then
            weight c fun i =>
              Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY p, h)
                ⟨i.val, hc i.property⟩
          else 0) /
        ∑ z : (i : ↥((X ∪ Y) ∪ H)) → A i,
          ∏ c ∈ C,
            if hc : scope c ⊆ (X ∪ Y) ∪ H then
              weight c fun i => z ⟨i.val, hc i.property⟩
            else 0)
    ⟨fun _ => div_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun c hc => by
          split_ifs
          · exact hnonneg c hc _
          · exact le_rfl)
        hZ.le,
      by
        rw [← Finset.sum_div, sum_openConstraintTable_eq A hXY hExtInt scope weight C,
          div_self hZ.ne']⟩

/-- Pointwise real probability mass of `openConstraintTablePMF`. -/
@[simp, scoped grind =]
theorem openConstraintTablePMF_apply_toReal [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    {X Y H : Finset ι} (hXY : Disjoint X Y) (hExtInt : Disjoint (X ∪ Y) H)
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → ℝ)
    (C : Finset γ) (hnonneg : ∀ c ∈ C, ∀ τ, 0 ≤ weight c τ)
    (hZ : 0 < ∑ z : (i : ↥((X ∪ Y) ∪ H)) → A i,
      ∏ c ∈ C,
        if hc : scope c ⊆ (X ∪ Y) ∪ H then
          weight c fun i => z ⟨i.val, hc i.property⟩
        else 0)
    (x : (i : X) → A i) (y : (i : Y) → A i) :
    (openConstraintTablePMF A hXY hExtInt scope weight C hnonneg hZ (x, y)).toReal =
      (∑ h : (i : H) → A i,
        ∏ c ∈ C,
          if hc : scope c ⊆ (X ∪ Y) ∪ H then
            weight c fun i =>
              Equiv.piFinsetUnion A hExtInt (Equiv.piFinsetUnion A hXY (x, y), h)
                ⟨i.val, hc i.property⟩
          else 0) /
        ∑ z : (i : ↥((X ∪ Y) ∪ H)) → A i,
          ∏ c ∈ C,
            if hc : scope c ⊆ (X ∪ Y) ∪ H then
              weight c fun i => z ⟨i.val, hc i.property⟩
            else 0 :=
  ofRealWeights_toReal _ (x, y)

/-- **Mutual information bottleneck for dependent-alphabet local-constraint tables.** Across a
separator `B` with dependent finite alphabets `A : ι → Type*` (requiring no `Inhabited` instance),
the mutual information of `openConstraintTablePMF` is at most `∑ i ∈ B, log₂ |A i|`, obtained via
`Cslib.ForMathlib.Matrix.hasNonnegFactorization_openConstraintTable` and
`Cslib.Probability.PMF.mutualInfo_le_log_of_nonnegRank_le`. -/
theorem mutualInfo_openConstraintTablePMF_le [DecidableEq ι] [DecidableEq γ]
    (A : ι → Type*) [∀ i, Fintype (A i)] {X Y B I₁ I₂ : Finset ι}
    (hXY : Disjoint X Y) (hI : Disjoint I₁ I₂)
    (hExtInt : Disjoint (X ∪ Y) (B ∪ (I₁ ∪ I₂)))
    (scope : γ → Finset ι) (weight : ∀ c : γ, ((i : scope c) → A i) → ℝ)
    {C₁ C₂ : Finset γ}
    (h₁ : ∀ c ∈ C₁, scope c ⊆ X ∪ (B ∪ I₁)) (h₂ : ∀ c ∈ C₂, scope c ⊆ Y ∪ (B ∪ I₂))
    (hnonneg : ∀ c ∈ C₁ ∪ C₂, ∀ τ, 0 ≤ weight c τ)
    (hZ : 0 < ∑ z : (i : ↥((X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)))) → A i,
      ∏ c ∈ C₁ ∪ C₂,
        if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
          weight c fun i => z ⟨i.val, hc i.property⟩
        else 0) :
    mutualInfo (openConstraintTablePMF A hXY hExtInt scope weight (C₁ ∪ C₂) hnonneg hZ) ≤
      ∑ i ∈ B, Real.logb 2 (Fintype.card (A i)) := by
  have haux :
      ∀ (H : Finset ι) (hExtInt' : Disjoint (X ∪ Y) H) (C : Finset γ)
        (hH' : B ∪ ((I₁ \ B) ∪ (I₂ \ B)) = H) (hC' : C₁ ∪ (C₂ \ C₁) = C)
        (hnn' : ∀ c ∈ C, ∀ τ, 0 ≤ weight c τ),
        (Matrix.of fun (x : (i : X) → A i) (y : (i : Y) → A i) =>
          ∑ h : (i : H) → A i,
            ∏ c ∈ C,
              if hc : scope c ⊆ (X ∪ Y) ∪ H then
                weight c fun i =>
                  Equiv.piFinsetUnion A hExtInt' (Equiv.piFinsetUnion A hXY (x, y), h)
                    ⟨i.val, hc i.property⟩
              else 0).HasNonnegFactorization ((i : B) → A i) := by
    intro H hExtInt' C hH' hC' hnn'
    subst hH' hC'
    exact Cslib.ForMathlib.Matrix.hasNonnegFactorization_openConstraintTable A hXY
      ((hI.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset)
      (Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩)
      hExtInt' scope weight disjoint_sdiff_self_right
      (fun c hc => by simpa only [Finset.union_sdiff_self_eq_union] using h₁ c hc)
      (fun c hc => by
        simpa only [Finset.union_sdiff_self_eq_union] using h₂ c (Finset.mem_sdiff.mp hc).1)
      hnn'
  have hmat := haux (B ∪ (I₁ ∪ I₂)) hExtInt (C₁ ∪ C₂)
    (by ext i; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto)
    Finset.union_sdiff_self_eq_union hnonneg
  have hfac := hasNonnegFactorization_of_toReal_eq_div
    (openConstraintTablePMF A hXY hExtInt scope weight (C₁ ∪ C₂) hnonneg hZ) hmat
    (openConstraintTablePMF_apply_toReal A hXY hExtInt scope weight (C₁ ∪ C₂) hnonneg hZ)
  have hcard : Fintype.card ((i : B) → A i) = ∏ i ∈ B, Fintype.card (A i) := by
    rw [Fintype.card_pi]
    exact Finset.prod_coe_sort B fun i => Fintype.card (A i)
  have hnn :
      (Matrix.of fun (x : (i : X) → A i) (y : (i : Y) → A i) =>
        (openConstraintTablePMF A hXY hExtInt scope weight (C₁ ∪ C₂) hnonneg hZ
          (x, y)).toReal).nonnegRank ≤ ∏ i ∈ B, Fintype.card (A i) := by
    simpa only [hcard] using hfac.nonnegRank_le
  have hne : ∀ i ∈ B, (Fintype.card (A i) : ℝ) ≠ 0 := by
    intro i hi h0
    have hcard0 : Fintype.card (A i) = 0 := Nat.cast_eq_zero.mp h0
    have : IsEmpty (A i) := Fintype.card_eq_zero_iff.mp hcard0
    have : IsEmpty ((j : ↥((X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)))) → A j) :=
      ⟨fun z => IsEmpty.false (z ⟨i, Finset.mem_union_right _ (Finset.mem_union_left _ hi)⟩)⟩
    have hZ0 : (∑ z : (i : ↥((X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)))) → A i,
        ∏ c ∈ C₁ ∪ C₂,
          if hc : scope c ⊆ (X ∪ Y) ∪ (B ∪ (I₁ ∪ I₂)) then
            weight c fun j => z ⟨j.val, hc j.property⟩
          else 0) = 0 := by simp
    linarith
  have hmi := mutualInfo_le_log_of_nonnegRank_le _ hnn
  rwa [Nat.cast_prod, Real.logb_prod _ _ hne] at hmi

end Cslib.Probability.PMF
