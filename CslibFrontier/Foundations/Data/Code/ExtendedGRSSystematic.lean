/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ProjectiveGRSTransforms
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode

/-!
# Systematic generators of doubly extended GRS codes

For [Roth2006], Problem 5.9(1), the finite information coordinates are followed by
a scaled Cauchy block and the infinity column. The generator in coefficient form
is the transpose-linear-map range of `grsParityCheckAtInfinity` with the check count
set to the generator dimension.

* `Cslib.Code.range_extendedCauchySystematic_eq`: the systematic generator with explicit
  multipliers.
* `Cslib.Code.exists_extendedGRS_systematic_eq`: every extended Cauchy block realizes
  a doubly extended GRS generator.
* `Cslib.Code.exists_extendedCauchy_of_extendedGRS_systematic`: the converse for a
  finite information set.
* `Cslib.Code.exists_extendedCauchy_of_projectiveGRS_systematic`: the converse for every position
  of the infinity locator, or none.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.8–5.9, pp. 167–169][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial
open Cslib.ForMathlib.Matrix (scaledCauchy scaledCauchy_apply)

variable {F : Type*} [Field F] {k r : ℕ}

/-- The systematic generator `(I | A)` with finite scaled Cauchy entries and the
extended Cauchy column. The coordinate `none` is the last column in Roth's order. -/
def extendedCauchySystematic (x : Fin k → F) (y : Fin r → F)
    (s : Fin k → F) (t : Fin r → F) (tInfinity : F) :
    Matrix (Fin k) (Option (Sum (Fin k) (Fin r))) F :=
  Matrix.of fun i j => j.elim (tInfinity / s i) (Matrix.fromCols 1 (scaledCauchy x y s t) i)

/-- Every square submatrix of the extended Cauchy parity block is nonsingular
[Roth2006], Problem 5.9(2). The unscaled block is the transpose of a Cauchy matrix
with an all-ones infinity row. -/
theorem isTotallyRegular_extendedCauchy_parityBlock
    {x : Fin k → F} {y : Fin r → F} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) {s : Fin k → F} {t : Fin r → F} {tInfinity : F}
    (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) (hInfinity : tInfinity ≠ 0) :
    ((extendedCauchySystematic x y s t tInfinity).submatrix id
      (Option.map Sum.inr)).IsTotallyRegular := by
  open Cslib.ForMathlib.Matrix in
  have hC := (isTotallyRegular_cauchyWithInfinityRow hy hx
    (fun j i => (hxy i j).symm)).transpose
  let u (j : Option (Fin r)) := j.elim tInfinity t
  have hu : ∀ j, u j ≠ 0 := Option.rec hInfinity ht
  convert Cslib.ForMathlib.Matrix.IsTotallyRegular.row_column_scale hC
    (a := fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i)) hu using 1
  ext i j
  cases j with
  | none =>
    simp only [Matrix.submatrix_apply, id_eq, Option.map_none, extendedCauchySystematic,
      Matrix.of_apply, Option.elim_none, Matrix.transpose_apply,
      Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_none, u, mul_one, div_eq_mul_inv,
      mul_comm]
  | some j =>
    simp only [Matrix.submatrix_apply, id_eq, Option.map_some, extendedCauchySystematic,
      Matrix.of_apply, Option.elim_some, Matrix.fromCols_apply_inr, scaledCauchy_apply, u,
      Matrix.transpose_apply, Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_some,
      Matrix.cauchy_apply, div_eq_mul_inv, mul_inv_rev]
    ac_rfl

private theorem row_of_extendedGRS
    {x : Fin k → F} {y : Fin r → F} {v : Option (Sum (Fin k) (Fin r)) → F}
    (hx : Function.Injective x) (hxy : ∀ i j, x i ≠ y j) (hv : ∀ i, v (some (.inl i)) ≠ 0)
    {w : Option (Sum (Fin k) (Fin r)) → F} {i : Fin k}
    (hw : w ∈ LinearMap.range (grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin)
    (hRow : ∀ j, w (some (.inl j)) = if j = i then 1 else 0) :
    w = extendedCauchySystematic x y
        (fun l => v (some (.inl l)) * ∏ j ∈ univ.erase l, (x l - x j))
        (fun j => v (some (.inr j)) * ∏ l, (y j - x l)) (v none) i := by
  classical
  obtain ⟨a, rfl⟩ := hw
  let p : degreeLT F k := (degreeLTEquiv F k).symm a
  let e : Fin k ↪ Sum (Fin k) (Fin r) := ⟨Sum.inl, Sum.inl_injective⟩
  let wFin (j : Sum (Fin k) (Fin r)) := v (some j) * (p : F[X]).eval (Sum.elim x y j)
  have hp := mem_degreeLT.mp p.property
  have hSystematic : ∀ j, wFin (e j) = if j = i then 1 else 0 := by
    intro j
    have h := hRow j
    rw [grsParityCheckAtInfinity_transpose_mulVecLin_finite, reedSolomonEncode_apply] at h
    exact h
  have hFinite : wFin ∈ generalizedReedSolomon (Sum.elim x y) (fun j => v (some j)) k :=
    mem_generalizedReedSolomon.mpr ⟨_, eval_mem_reedSolomon _ hp, rfl⟩
  funext j
  cases j with
  | none =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    rw [grsParityCheckAtInfinity_transpose_mulVecLin_infinity]
    have ha : a (Fin.last m) = (p : F[X]).coeff m :=
      (congrFun ((degreeLTEquiv F (m + 1)).apply_symm_apply a) (Fin.last m)).symm
    rw [ha]
    exact generalizedReedSolomon_systematic_row_infinity
      (e := e) (α := Sum.elim x y) (v := fun j => v (some j))
      hx hv hp hSystematic (v none)
  | some j =>
    rw [grsParityCheckAtInfinity_transpose_mulVecLin_finite, reedSolomonEncode_apply]
    change wFin j = _
    cases j with
    | inl l =>
      change wFin (e l) = (1 : Matrix (Fin k) (Fin k) F) i l
      simpa only [Matrix.one_apply, eq_comm] using hSystematic l
    | inr j =>
      change wFin (.inr j) = scaledCauchy _ _ _ _ i j
      rw [scaledCauchy_apply]
      exact generalizedReedSolomon_systematic_row_eq_cauchy
        (e := e) (α := Sum.elim x y) hx hv
        hFinite hSystematic (hxy i j).symm

/-- The systematic generator of a doubly extended GRS code with explicit multipliers
[Roth2006], Problem 5.8(3). The finite part is the scaled Cauchy block with
`ηᵢ = vᵢ ∏ (αᵢ - αₛ)` over the other information locators and `ηⱼ = vⱼ ∏ (αⱼ - αₛ)` over all of
them, and the infinity column is `v∞ / ηᵢ`. Only the information multipliers must be nonzero. -/
theorem range_extendedCauchySystematic_eq
    {x : Fin k → F} {y : Fin r → F} (hx : Function.Injective x) (hxy : ∀ i j, x i ≠ y j)
    {v : Option (Sum (Fin k) (Fin r)) → F} (hv : ∀ i, v (some (.inl i)) ≠ 0) :
    LinearMap.range (extendedCauchySystematic x y
        (fun i => v (some (.inl i)) * ∏ j ∈ univ.erase i, (x i - x j))
        (fun j => v (some (.inr j)) * ∏ i, (y j - x i)) (v none)).transpose.mulVecLin =
      LinearMap.range (grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin := by
  classical
  let G := extendedCauchySystematic x y
    (fun i => v (some (.inl i)) * ∏ j ∈ univ.erase i, (x i - x j))
    (fun j => v (some (.inr j)) * ∏ i, (y j - x i)) (v none)
  let V := (grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin
  have hRows (i : Fin k) : G i ∈ LinearMap.range V := by
    let m (j : Fin k) := (if j = i then (1 : F) else 0) / v (some (.inl j))
    let p := Lagrange.interpolate univ x m
    have hp : p ∈ degreeLT F k := by
      simpa only [mem_degreeLT, card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := univ) m hx.injOn
    let a := degreeLTEquiv F k ⟨p, hp⟩
    have hrow (j : Fin k) : (V a) (some (.inl j)) = if j = i then 1 else 0 := by
      change ((grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin a)
        (some (.inl j)) = _
      rw [grsParityCheckAtInfinity_transpose_mulVecLin_finite, reedSolomonEncode_apply,
        show (degreeLTEquiv F k).symm a = ⟨p, hp⟩ from LinearEquiv.symm_apply_apply _ _]
      change v (some (.inl j)) * p.eval (x j) = _
      rw [Lagrange.eval_interpolate_at_node m hx.injOn (mem_univ j)]
      exact mul_div_cancel₀ _ (hv _)
    exact ⟨a, row_of_extendedGRS hx hxy hv ⟨a, rfl⟩ hrow⟩
  have hInfo (a : Fin k → F) (i : Fin k) :
      (G.transpose.mulVecLin a) (some (.inl i)) = a i := by
    simp only [G, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      extendedCauchySystematic, Matrix.of_apply, Option.elim_some, Matrix.fromCols_apply_inl,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Matrix.range_mulVecLin, Matrix.col_transpose, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hRows i
  · have hi : Function.Injective G.transpose.mulVecLin := fun a b h => funext fun i => by
      rw [← hInfo a i, ← hInfo b i, h]
    rw [LinearMap.finrank_range_of_inj hi]
    exact V.finrank_range_le

/-- A systematic matrix with a finite scaled Cauchy block and the reciprocal pivot
column at infinity has the range of the weighted evaluation matrix below.
This gives the extended GRS code in [Roth2006], Problem 5.9(1), when the parity
locators are also distinct. The finite locators on the two sides are disjoint. -/
theorem exists_extendedGRS_systematic_eq
    {x : Fin k → F} {y : Fin r → F}
    (hx : Function.Injective x) (hxy : ∀ i j, x i ≠ y j)
    {s : Fin k → F} {t : Fin r → F} {tInfinity : F}
    (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) (htInfinity : tInfinity ≠ 0) :
    ∃ v : Option (Sum (Fin k) (Fin r)) → F, (∀ j, v j ≠ 0) ∧
      LinearMap.range (extendedCauchySystematic x y s t tInfinity).transpose.mulVecLin =
      LinearMap.range (grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin := by
  classical
  have hd₁ (i : Fin k) : ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hx h).symm
  have hd₂ (j : Fin r) : ∏ i, (y j - x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr (hxy i j).symm
  let v : Option (Sum (Fin k) (Fin r)) → F := fun j => j.elim tInfinity
    (Sum.elim (fun i => s i / ∏ j ∈ univ.erase i, (x i - x j)) (fun j => t j / ∏ i, (y j - x i)))
  have hv : ∀ j, v j ≠ 0 :=
    Option.rec htInfinity (Sum.rec (fun i => div_ne_zero (hs i) (hd₁ i))
      (fun j => div_ne_zero (ht j) (hd₂ j)))
  refine ⟨v, hv, ?_⟩
  rw [← range_extendedCauchySystematic_eq hx hxy fun i => hv _]
  congr! 5
  · exact (div_mul_cancel₀ _ (hd₁ _)).symm
  · exact (div_mul_cancel₀ _ (hd₂ _)).symm

/-- Conversely, a systematic extended GRS generator with its information positions
among the finite locators has an extended Cauchy block [Roth2006], Problem 5.9(1). -/
theorem exists_extendedCauchy_of_extendedGRS_systematic
    {x : Fin k → F} {y : Fin r → F} (hx : Function.Injective x)
    (hxy : ∀ i j, x i ≠ y j) {v : Option (Sum (Fin k) (Fin r)) → F}
    (hv : ∀ j, v j ≠ 0) (G : Matrix (Fin k) (Option (Sum (Fin k) (Fin r))) F)
    (hInfo : ∀ i j, G i (some (.inl j)) = if j = i then 1 else 0)
    (hCode : LinearMap.range G.transpose.mulVecLin =
      LinearMap.range (grsParityCheckAtInfinity (Sum.elim x y) v k).transpose.mulVecLin) :
    ∃ (s : Fin k → F) (t : Fin r → F) (tInfinity : F),
      (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧ tInfinity ≠ 0 ∧
        G = extendedCauchySystematic x y s t tInfinity := by
  classical
  refine ⟨fun i => v (some (.inl i)) * ∏ j ∈ univ.erase i, (x i - x j),
    fun j => v (some (.inr j)) * ∏ i, (y j - x i), v none, ?_, ?_, hv none, ?_⟩
  · intro i
    exact mul_ne_zero (hv _) (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hx h).symm)
  · intro j
    exact mul_ne_zero (hv _) (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hxy i j).symm)
  · funext i
    refine row_of_extendedGRS hx hxy (fun i => hv _) ?_ (hInfo i)
    rw [← hCode, Matrix.range_mulVecLin, Matrix.col_transpose]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- The parity block of any systematic generator of a GRS code, possibly singly or doubly
extended, is an extended Cauchy block [Roth2006], Problem 5.9(1). The locators `loc` are distinct
points of the projective line, and infinity may be an information locator, a parity locator or
absent. The last coordinate `none` is a parity coordinate; a change of locators sends its locator
to infinity. -/
theorem exists_extendedCauchy_of_projectiveGRS_systematic
    {loc : Option (Sum (Fin k) (Fin r)) → Option F} (hloc : Function.Injective loc)
    {v : Option (Sum (Fin k) (Fin r)) → F} (hv : ∀ j, v j ≠ 0)
    (G : Matrix (Fin k) (Option (Sum (Fin k) (Fin r))) F)
    (hInfo : ∀ i j, G i (some (.inl j)) = if j = i then 1 else 0)
    (hCode : LinearMap.range G.transpose.mulVecLin =
      LinearMap.range (grsProjectiveParityCheck loc v k).transpose.mulVecLin) :
    ∃ (x : Fin k → F) (y : Fin r → F) (s : Fin k → F) (t : Fin r → F) (tInfinity : F),
      Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x i ≠ y j) ∧
        (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧ tInfinity ≠ 0 ∧
          G = extendedCauchySystematic x y s t tInfinity := by
  obtain ⟨α, w, hα, hw, hEq⟩ := exists_parityCheckCode_grsParityCheckAtInfinity_eq hloc hv k
  have hα' : Sum.elim (α ∘ Sum.inl) (α ∘ Sum.inr) = α := Sum.elim_comp_inl_inr α
  have hxy (i : Fin k) (j : Fin r) : (α ∘ Sum.inl) i ≠ (α ∘ Sum.inr) j :=
    fun h => Sum.inl_ne_inr (hα h)
  obtain ⟨s, t, tInfinity, hs, ht, hInfinity, hG⟩ :=
    exists_extendedCauchy_of_extendedGRS_systematic (hα.comp Sum.inl_injective) hxy hw G hInfo
      (by rw [hα', hCode, ← orthogonal_parityCheckCode, ← hEq, orthogonal_parityCheckCode])
  exact ⟨_, _, s, t, tInfinity, hα.comp Sum.inl_injective, hα.comp Sum.inr_injective, hxy, hs, ht,
    hInfinity, hG⟩

end Cslib.Code
