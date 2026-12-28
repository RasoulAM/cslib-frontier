/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `LinearAlgebra/Matrix/Determinant/TotallyUnimodular`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Totally regular matrices and Cauchy matrices

A matrix is *totally regular* when every square submatrix, on distinct rows and distinct
columns, is nonsingular; Valiant calls such matrices *superregular* [Valiant1977]. The definition
follows `Matrix.IsTotallyUnimodular` and `Matrix.IsTotallyNonneg`. For the linear map `x ↦ A x`
of a totally regular matrix, no small set of outputs is blind to a large set of inputs: a vector
supported on a set `C` of columns that `A` maps to zero on a set `R` of at least `|C|` rows is zero
(`Matrix.IsTotallyRegular.eq_zero_of_mulVec_eq_zero`).

*Cauchy matrices* `A i j = 1 / (x i - y j)`, with distinct `x i`, distinct `y j` and
`x i ≠ y j`, are totally regular: every square submatrix is again a Cauchy matrix, and a square
Cauchy matrix is nonsingular (`Matrix.det_cauchy_ne_zero`). The proof avoids Cauchy's
determinant formula: a vector `v` in the kernel gives a polynomial of degree less than `k`, the
Lagrange interpolant of `v j / w j` at the nodes `y j` (where the `w j` are the nodal weights),
that vanishes at the `k` points `x i`.

The explicit family `1 / (i - (N + j))` for `0 ≤ i, j < N` is totally regular over every field
of characteristic zero (`Matrix.isTotallyRegular_cauchyNat`) and over `ZMod q` for every prime
`q ≥ 2 N` (`Matrix.isTotallyRegular_cauchyNat_zmod`).

## Main definitions

* `Matrix.IsTotallyRegular`: every square submatrix is nonsingular.
* `Matrix.cauchy`: the Cauchy matrix with nodes `x` and `y`.
* `Cslib.ForMathlib.Matrix.scaledCauchy`: a Cauchy block with row and column scaling.
* `Cslib.ForMathlib.Matrix.cauchyWithInfinityRow`: the ordinary Cauchy matrix with an all-ones row.
* `Matrix.cauchyNat`: the Cauchy matrix with nodes `0, ..., N - 1` and `N, ..., 2 N - 1`.

## Main results

* `Matrix.isTotallyRegular_iff_fintype`: square submatrices indexed by any finite type.
* `Matrix.IsTotallyRegular.submatrix`, `Matrix.IsTotallyRegular.transpose`,
  `Matrix.IsTotallyRegular.reindex`, `Cslib.ForMathlib.Matrix.IsTotallyRegular.row_column_scale`:
  closure properties.
* `Matrix.IsTotallyRegular.eq_zero_of_mulVec_eq_zero`: square submatrices act injectively.
* `Matrix.det_cauchy_ne_zero`: square Cauchy matrices are nonsingular.
* `Matrix.isTotallyRegular_cauchy`: Cauchy matrices are totally regular.
* `Cslib.ForMathlib.Matrix.isTotallyRegular_scaled_cauchy`: scaled blocks are totally regular.
* `Cslib.ForMathlib.Matrix.isTotallyRegular_cauchyWithInfinityRow`: the all-ones row preserves
  total regularity.

## References

* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.9][Roth2006]
-/

@[expose] public section

namespace Matrix

variable {m n m' n' R : Type*}

section CommRing

variable [CommRing R]

/-- `A.IsTotallyRegular` means that every square submatrix of `A`, on distinct rows and distinct
columns, is nonsingular. These are the *superregular* matrices of [Valiant1977]. -/
def IsTotallyRegular (A : Matrix m n R) : Prop :=
  ∀ k : ℕ, ∀ f : Fin k → m, ∀ g : Fin k → n, f.Injective → g.Injective →
    (A.submatrix f g).det ≠ 0

/-- A matrix is totally regular exactly when its square submatrices on distinct rows and distinct
columns, indexed by any finite type, are nonsingular. -/
theorem isTotallyRegular_iff_fintype.{w} (A : Matrix m n R) : A.IsTotallyRegular ↔
    ∀ (ι : Type w) [Fintype ι] [DecidableEq ι] (f : ι → m) (g : ι → n), f.Injective →
      g.Injective → (A.submatrix f g).det ≠ 0 := by
  refine ⟨fun hA ι _ _ f g hf hg => ?_, fun hA k f g hf hg => ?_⟩
  · simpa only [← submatrix_submatrix, det_submatrix_equiv_self] using hA _
      (f ∘ (Fintype.equivFin ι).symm) (g ∘ (Fintype.equivFin ι).symm)
      (hf.comp (Fintype.equivFin ι).symm.injective) (hg.comp (Fintype.equivFin ι).symm.injective)
  · simpa only [← submatrix_submatrix, det_submatrix_equiv_self] using hA (ULift (Fin k))
      (f ∘ Equiv.ulift) (g ∘ Equiv.ulift) (hf.comp Equiv.ulift.injective)
      (hg.comp Equiv.ulift.injective)

variable {A : Matrix m n R}

/-- Every entry of a totally regular matrix is nonzero: it is a `1 × 1` submatrix. -/
theorem IsTotallyRegular.apply_ne_zero (hA : A.IsTotallyRegular) (i : m) (j : n) : A i j ≠ 0 := by
  simpa [det_unique] using hA 1 (fun _ => i) (fun _ => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)

/-- A submatrix of a totally regular matrix, on distinct rows and distinct columns, is totally
regular. -/
theorem IsTotallyRegular.submatrix (hA : A.IsTotallyRegular) {f : m' → m} {g : n' → n}
    (hf : f.Injective) (hg : g.Injective) : (A.submatrix f g).IsTotallyRegular :=
  fun k f' g' hf' hg' => by
    simpa only [submatrix_submatrix] using hA k (f ∘ f') (g ∘ g') (hf.comp hf') (hg.comp hg')

/-- The transpose of a totally regular matrix is totally regular. -/
theorem IsTotallyRegular.transpose (hA : A.IsTotallyRegular) : Aᵀ.IsTotallyRegular :=
  fun k f g hf hg => by
    rw [← transpose_submatrix, det_transpose]
    exact hA k g f hg hf

/-- The transpose of `A` is totally regular exactly when `A` is. -/
theorem transpose_isTotallyRegular_iff (A : Matrix m n R) :
    Aᵀ.IsTotallyRegular ↔ A.IsTotallyRegular :=
  ⟨IsTotallyRegular.transpose, IsTotallyRegular.transpose⟩

/-- Reindexing a totally regular matrix keeps it totally regular. -/
theorem IsTotallyRegular.reindex (hA : A.IsTotallyRegular) (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).IsTotallyRegular :=
  hA.submatrix em.symm.injective en.symm.injective

/-- A reindexing of `A` along equivalences is totally regular exactly when `A` is. -/
theorem reindex_isTotallyRegular (A : Matrix m n R) (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).IsTotallyRegular ↔ A.IsTotallyRegular :=
  ⟨fun hA => by simpa using hA.reindex em.symm en.symm, fun hA => hA.reindex em en⟩

/-- **Square submatrices act injectively.** If `A` is totally regular, `v` is supported on a set
`cols` of columns, and `A v` vanishes on a set `rows` of rows with `|cols| ≤ |rows|`, then
`v = 0`. -/
theorem IsTotallyRegular.eq_zero_of_mulVec_eq_zero [Fintype n] [NoZeroDivisors R]
    (hA : A.IsTotallyRegular) {rows : Finset m} {cols : Finset n} (hcard : cols.card ≤ rows.card)
    {v : n → R} (hv : ∀ j ∉ cols, v j = 0) (hAv : ∀ i ∈ rows, (A *ᵥ v) i = 0) : v = 0 := by
  classical
  -- Pair the columns with some of the rows.
  obtain ⟨r⟩ : Nonempty (cols ↪ rows) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcard)
  -- On the rows `f`, the vector `A v` is the submatrix on `f` and `g` applied to `v ∘ g`.
  have hzero : A.submatrix (fun j : cols => (r j : m)) Subtype.val *ᵥ (v ∘ Subtype.val) = 0 :=
    funext fun j => by
      rw [Pi.zero_apply, ← hAv _ (r j).property]
      simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
      rw [Finset.sum_coe_sort cols fun j' => A (r j) j' * v j']
      exact Finset.sum_subset (Finset.subset_univ cols) fun j' _ hj' => by simp [hv j' hj']
  have hvc := Matrix.eq_zero_of_mulVec_eq_zero ((isTotallyRegular_iff_fintype A).1 hA cols _ _
    (Subtype.val_injective.comp r.injective) Subtype.val_injective) hzero
  exact funext fun j => if hj : j ∈ cols then by simpa using congrFun hvc ⟨j, hj⟩ else hv j hj

/-- Multiplying rows and columns by nonzero factors preserves total regularity. -/
theorem _root_.Cslib.ForMathlib.Matrix.IsTotallyRegular.row_column_scale [NoZeroDivisors R]
    (hA : A.IsTotallyRegular)
    {a : m → R} {b : n → R} (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    (Matrix.of fun i j => a i * (b j * A i j)).IsTotallyRegular := by
  intro k f g hf hg
  have hDet := hA k f g hf hg
  let _ : Nontrivial R := nontrivial_of_ne _ _ hDet
  let B : Matrix (Fin k) (Fin k) R := of fun i j => b (g j) * (A.submatrix f g) i j
  change (Matrix.of fun i j => a (f i) * B i j).det ≠ 0
  rw [det_mul_column, show B.det = (∏ j, b (g j)) * (A.submatrix f g).det from
    det_mul_row (fun j => b (g j)) (A.submatrix f g)]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha (f i))
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hb (g j)) hDet)

end CommRing

/-! ### Cauchy matrices -/

section Cauchy

variable {F : Type*} [Field F]

/-- The *Cauchy matrix* with nodes `x` and `y`: `A i j = 1 / (x i - y j)`. -/
def cauchy (x : m → F) (y : n → F) : Matrix m n F :=
  of fun i j => (x i - y j)⁻¹

/-- The entry of the Cauchy matrix at `(i, j)` is `(x i - y j)⁻¹`. -/
@[simp] theorem cauchy_apply (x : m → F) (y : n → F) (i : m) (j : n) :
    cauchy x y i j = (x i - y j)⁻¹ :=
  rfl

/-- A submatrix of a Cauchy matrix is the Cauchy matrix of the restricted nodes. -/
@[simp] theorem submatrix_cauchy (x : m → F) (y : n → F) (r : m' → m) (c : n' → n) :
    (cauchy x y).submatrix r c = cauchy (x ∘ r) (y ∘ c) :=
  rfl

/-- **Square Cauchy matrices are nonsingular.** If `∑ j, v j / (x i - y j) = 0` for every `i`,
then the polynomial interpolating `v j / w j` at the nodes `y j`, where the `w j` are the nodal
weights, vanishes at the `k` points `x i`. Its degree is less than `k`, so it is zero, and so is
`v`. -/
theorem det_cauchy_ne_zero [Fintype n] [DecidableEq n] {x y : n → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (cauchy x y).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hweight (j : n) : Lagrange.nodalWeight Finset.univ y j ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hy.injOn (Finset.mem_univ j)
  let w (j : n) : F := (Lagrange.nodalWeight Finset.univ y j)⁻¹ * v j
  have hP : Lagrange.interpolate Finset.univ y w = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hx.injOn
      (Lagrange.degree_interpolate_lt w hy.injOn) fun i _ => by
        have hsum : ∑ j, Lagrange.nodalWeight Finset.univ y j * (x i - y j)⁻¹ * w j =
            (cauchy x y *ᵥ v) i := Finset.sum_congr rfl fun j _ => by
          simp only [cauchy_apply, w]; field_simp [hweight j]
        rw [Lagrange.eval_interpolate_not_at_node w fun j _ => hxy i j,
          hsum, hv, Pi.zero_apply, mul_zero]
  refine hv0 (funext fun j => ?_)
  have h := Lagrange.eval_interpolate_at_node w hy.injOn (Finset.mem_univ j)
  rw [hP, Polynomial.eval_zero] at h
  simpa [w, hweight j] using h.symm

/-- **Cauchy matrices are totally regular**: every square submatrix is again a square Cauchy
matrix. -/
theorem isTotallyRegular_cauchy {x : m → F} {y : n → F} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) : (cauchy x y).IsTotallyRegular :=
  fun _ r c hr hc => det_cauchy_ne_zero (hx.comp hr) (hy.comp hc) fun i j => hxy (r i) (c j)

/-- The scaled Cauchy block with row scales `s` in the denominator and column scales `t`
in the numerator, as in [Roth2006], Problem 5.9. Here the difference is column node minus
row node, the transpose convention for `Matrix.cauchy`. -/
@[no_expose]
def _root_.Cslib.ForMathlib.Matrix.scaledCauchy (x : m → F) (y : n → F)
    (s : m → F) (t : n → F) : Matrix m n F :=
  of fun i j => t j / (s i * (y j - x i))

@[simp]
theorem _root_.Cslib.ForMathlib.Matrix.scaledCauchy_apply (x : m → F) (y : n → F)
    (s : m → F) (t : n → F) (i : m) (j : n) :
    Cslib.ForMathlib.Matrix.scaledCauchy x y s t i j = t j / (s i * (y j - x i)) := by
  simp only [Cslib.ForMathlib.Matrix.scaledCauchy, of_apply]

/-- Every square submatrix of a scaled Cauchy matrix is nonsingular
[Roth2006], Problem 5.9(2). -/
theorem _root_.Cslib.ForMathlib.Matrix.isTotallyRegular_scaled_cauchy
    {x : m → F} {y : n → F} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    {s : m → F} {t : n → F} (hs : ∀ i, s i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    (Cslib.ForMathlib.Matrix.scaledCauchy x y s t).IsTotallyRegular := by
  have hC := (isTotallyRegular_cauchy (x := y) (y := x) hy hx
    (fun j i => (hxy i j).symm)).transpose
  convert Cslib.ForMathlib.Matrix.IsTotallyRegular.row_column_scale hC
    (a := fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i)) ht using 1
  ext i j
  simp only [Cslib.ForMathlib.Matrix.scaledCauchy_apply, of_apply, transpose_apply,
    cauchy_apply, div_eq_mul_inv]
  rw [_root_.mul_inv_rev]
  ac_rfl

-- The asymmetric nodes fix the sign of the column-minus-row convention.
private example :
    Cslib.ForMathlib.Matrix.scaledCauchy (fun _ : Fin 1 => (0 : ℚ))
      (fun _ : Fin 1 => 1) (fun _ => 2) (fun _ => 6) 0 0 = 3 := by
  norm_num [Cslib.ForMathlib.Matrix.scaledCauchy_apply]

/-- An ordinary Cauchy matrix with an all-ones row at the infinity coordinate. -/
@[no_expose]
def _root_.Cslib.ForMathlib.Matrix.cauchyWithInfinityRow (x : m → F) (y : n → F) :
    Matrix (Option m) n F :=
  of fun i j => i.elim 1 fun i => cauchy x y i j

@[simp] theorem _root_.Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_none
    (x : m → F) (y : n → F) (j : n) :
    Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y none j = 1 := by
  simp only [Cslib.ForMathlib.Matrix.cauchyWithInfinityRow, of_apply, Option.elim_none]

@[simp] theorem _root_.Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_some
    (x : m → F) (y : n → F) (i : m) (j : n) :
    Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y (some i) j = cauchy x y i j := by
  simp only [Cslib.ForMathlib.Matrix.cauchyWithInfinityRow, of_apply, Option.elim_some]

/-- A square Cauchy matrix with an infinity row is nonsingular. Subtracting the
first column from the other columns leaves a scaled Cauchy minor. -/
theorem _root_.Cslib.ForMathlib.Matrix.det_cauchyWithInfinityRow_ne_zero
    [Fintype n] [DecidableEq n] {x : n → F} {y : Option n → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y).det ≠ 0 := by
  classical
  let A := Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y
  let D := Cslib.ForMathlib.Matrix.scaledCauchy x (y ∘ some)
    (fun i => y none - x i) (fun j => y (some j) - y none)
  have hReg : D.IsTotallyRegular := Cslib.ForMathlib.Matrix.isTotallyRegular_scaled_cauchy hx
    (hy.comp (Option.some_injective n)) (fun i j => hxy i (some j))
    (fun i => sub_ne_zero.mpr (hxy i none).symm)
    (fun j => sub_ne_zero.mpr (fun h => Option.some_ne_none j (hy h)))
  have hDet : D.det ≠ 0 := by
    simpa only [submatrix_id_id] using
      (isTotallyRegular_iff_fintype D).mp hReg n id id Function.injective_id Function.injective_id
  have hEntry (i j : n) : D i j = A (some i) (some j) - A (some i) none := by
    simp only [D, A, Cslib.ForMathlib.Matrix.scaledCauchy_apply,
      Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_some, cauchy_apply, Function.comp_apply]
    have hi := sub_ne_zero.mpr (hxy i none)
    have hj := sub_ne_zero.mpr (hxy i (some j))
    rw [show y none - x i = -(x i - y none) by ring,
      show y (some j) - x i = -(x i - y (some j)) by ring, neg_mul_neg]
    field_simp
    ring
  intro hSingular
  obtain ⟨v, hv, hvKer⟩ := exists_mulVec_eq_zero_iff.mpr hSingular
  have hSum : v none + ∑ j, v (some j) = 0 := by
    have h := congrFun hvKer none
    simpa only [mulVec, dotProduct, Fintype.sum_option, Pi.zero_apply,
      Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_none, one_mul] using h
  have hRestrict : D *ᵥ (fun j => v (some j)) = 0 := by
    funext i
    have h := congrFun hvKer (some i)
    change (A *ᵥ v) (some i) = 0 at h
    rw [mulVec, dotProduct, Fintype.sum_option] at h
    simp only [mulVec, dotProduct, Pi.zero_apply, hEntry, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    calc
      _ = (A (some i) none * v none + ∑ j, A (some i) (some j) * v (some j)) -
          A (some i) none * (v none + ∑ j, v (some j)) := by ring
      _ = 0 := by rw [h, hSum, mul_zero, sub_self]
  have hZero : (fun j => v (some j)) = 0 := by
    by_contra h
    exact hDet (exists_mulVec_eq_zero_iff.mp ⟨_, h, hRestrict⟩)
  exact hv (funext fun i => by
    cases i with
    | none =>
      simp only [show ∀ j, v (some j) = 0 from fun j => congrFun hZero j,
        Finset.sum_const_zero, add_zero] at hSum
      exact hSum
    | some j => exact congrFun hZero j)

/-- Adding one all-ones row to a Cauchy matrix preserves total regularity.
A minor either uses only finite rows or contains the distinguished infinity row. -/
theorem _root_.Cslib.ForMathlib.Matrix.isTotallyRegular_cauchyWithInfinityRow
    {x : m → F} {y : n → F} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    (Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y).IsTotallyRegular := by
  classical
  let z (i : Option m) : F := (i.map x).getD 0
  have hz {i j : Option m} (hi : i ≠ none) (hj : j ≠ none) (he : z i = z j) : i = j := by
    cases i with
    | none => exact (hi rfl).elim
    | some i =>
      cases j with
      | none => exact (hj rfl).elim
      | some j => exact congrArg some (hx he)
  have hzy {i : Option m} (hi : i ≠ none) (j : n) : z i ≠ y j := by
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact hxy i j
  intro k r c hr hc
  let B := (Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y).submatrix r c
  by_cases h : ∃ i, r i = none
  · obtain ⟨i₀, hi₀⟩ := h
    let e := Equiv.optionSubtypeNe i₀
    let x' (i : {i : Fin k // i ≠ i₀}) := z (r i)
    let y' := y ∘ c ∘ e
    have hFinite (i : {i : Fin k // i ≠ i₀}) : r i ≠ none :=
      fun he => i.property (hr (he.trans hi₀.symm))
    have hEq : B.submatrix e e = Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x' y' := by
      ext i j
      cases i with
      | none =>
        simp only [B, submatrix_apply, e, Equiv.optionSubtypeNe_none, hi₀,
          Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_none]
      | some i =>
        have hFin := hFinite i
        cases he : r i with
        | none => exact (hFin he).elim
        | some b =>
          simp only [B, x', y', z, submatrix_apply, e, Equiv.optionSubtypeNe_some, he,
            Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_some, cauchy_apply,
            Option.map_some, Option.getD_some, Function.comp_apply]
    change B.det ≠ 0
    rw [← det_submatrix_equiv_self e B, hEq]
    exact Cslib.ForMathlib.Matrix.det_cauchyWithInfinityRow_ne_zero
      (fun i j he => Subtype.ext (hr (hz (hFinite i) (hFinite j) he)))
      ((hy.comp hc).comp e.injective) (fun i j => hzy (hFinite i) (c (e j)))
  · have hFinite (i : Fin k) : r i ≠ none := fun he => h ⟨i, he⟩
    have hEq : B = cauchy (z ∘ r) (y ∘ c) := by
      ext i j
      cases he : r i with
      | none => exact (hFinite i he).elim
      | some b =>
        simp only [B, z, submatrix_apply, he,
          Cslib.ForMathlib.Matrix.cauchyWithInfinityRow_apply_some, cauchy_apply,
          Function.comp_apply, Option.map_some, Option.getD_some]
    change B.det ≠ 0
    rw [hEq]
    exact det_cauchy_ne_zero (fun i j he => hr (hz (hFinite i) (hFinite j) he))
      (hy.comp hc) (fun i j => hzy (hFinite i) (c j))

-- One finite row and the infinity row, with the zero column locator included.
private example :
    let x : Fin 1 → ℚ := fun _ => 2
    let y : Option (Fin 1) → ℚ := fun i => i.elim 0 (fun _ => 1)
    (Cslib.ForMathlib.Matrix.cauchyWithInfinityRow x y).det ≠ 0 := by
  intro x y
  exact Cslib.ForMathlib.Matrix.det_cauchyWithInfinityRow_ne_zero
    (Function.injective_of_subsingleton _) (by decide) (by decide)

variable (F) in
/-- The explicit `N × N` Cauchy matrix `A i j = 1 / (i - (N + j))`, with nodes `0, ..., N - 1`
and `N, ..., 2 N - 1`. -/
def cauchyNat (N : ℕ) : Matrix (Fin N) (Fin N) F :=
  cauchy (fun i : Fin N => ((i : ℕ) : F)) fun j : Fin N => ((N + j : ℕ) : F)

/-- **The explicit Cauchy matrices are totally regular** over fields of characteristic zero. -/
theorem isTotallyRegular_cauchyNat [CharZero F] (N : ℕ) : (cauchyNat F N).IsTotallyRegular :=
  isTotallyRegular_cauchy (fun _ _ h => Fin.ext (by exact_mod_cast h))
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (by exact_mod_cast h)))
    fun i j h => by
      have : (i : ℕ) = N + j := by exact_mod_cast h
      omega

/-- **The explicit Cauchy matrices are totally regular** over `ZMod q`, for every prime
`q ≥ 2 N`. -/
theorem isTotallyRegular_cauchyNat_zmod {q : ℕ} [Fact q.Prime] {N : ℕ} (hq : 2 * N ≤ q) :
    (cauchyNat (ZMod q) N).IsTotallyRegular := by
  have hcast {a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : ZMod q) = b) : a = b := by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  refine isTotallyRegular_cauchy (fun _ _ h => Fin.ext (hcast (by omega) (by omega) h))
    (fun _ _ h => Fin.ext ?_) fun _ _ h => ?_
  · have := hcast (by omega) (by omega) h
    omega
  · have := hcast (by omega) (by omega) h
    omega

end Cauchy

end Matrix
