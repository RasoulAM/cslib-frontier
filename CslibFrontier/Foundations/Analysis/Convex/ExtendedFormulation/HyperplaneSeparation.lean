/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fiorini's hyperplane separation lower bound for nonnegative rank

This module formalizes Fiorini's hyperplane separation lower bound on nonnegative matrix
factorizations and polytope extension complexity, following [Rothvoss2017, Section 2, Lemma 5,
pp. 6-7].

For matrices `W, M : Matrix μ ν R` on a finite index grid `μ × ν`, the Frobenius inner product is
`⟨W, M⟩ = ∑ i, ∑ j, W i j * M i j` (`Cslib.ForMathlib.frobeniusInner`). A combinatorial rectangle
is a named-field record `Cslib.ForMathlib.CombinatorialRectangle` carrying row and column `Finset`s
with `0`/`1` indicator matrix `toMatrix` and support-containment predicate `SupportedIn S` (every
pair `(i, j)` in the rectangle satisfies `S i j ≠ 0`).

The proof of [Rothvoss2017, Section 2, Lemma 5, p. 7] relies on two observations:

* **Greedy binary rounding inside the support**
  (`Cslib.ForMathlib.exists_rectangle_supportedIn_ge_vecMulVec_of_unit_box`): given any fractional
  rank-one matrix `x yᵀ` with entries `x i, y j ∈ [0, 1]` whose nonzero entries lie inside
  `supp(S)`, fixing `y` and thresholding `x` to `{0, 1}` on rows where `x i ≠ 0` and
  `0 ≤ ∑ j, W i j * y j`, then fixing the rounded rows and thresholding `y` on columns where
  `y j ≠ 0` and `0 ≤ ∑ i ∈ rows, W i j`, produces a combinatorial rectangle `rec` with
  `rec.SupportedIn S`, `0 ≤ frobeniusInner W rec.toMatrix`, and
  `frobeniusInner W (Matrix.vecMulVec x y) ≤ frobeniusInner W rec.toMatrix`.
* **Support-restricted hyperplane separation**
  (`Cslib.ForMathlib.frobeniusInner_le_of_hasNonnegFactorization`,
  `Cslib.ForMathlib.frobeniusInner_le_of_nonnegRank_le`): in any nonnegative factorization
  `S = T * U`, every rank-one summand `k` has entries in `[0, B]` (where `∀ i j, S i j ≤ B`) and
  is supported inside `supp(S)` (`Matrix.mul_apply_ne_zero_iff_of_nonneg`). Scaling each summand
  into `[0, 1]` and rounding gives `frobeniusInner W S ≤ r * B * α` whenever `α` bounds
  `frobeniusInner W rec.toMatrix` on every combinatorial rectangle supported in `supp(S)`.

Working with support-restricted rectangles avoids extended-real `-∞` entries in `W` while yielding
the unrestricted form (`Cslib.ForMathlib.frobeniusInner_le_of_forall_rectangle`) and
valid-inequality polytope extension-complexity corollaries via
`Cslib.ForMathlib.nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le`.

## Main definitions

* `Cslib.ForMathlib.CombinatorialRectangle`: a combinatorial rectangle `rows × cols` on `μ × ν`.
* `Cslib.ForMathlib.CombinatorialRectangle.toMatrix`: the `0`/`1` indicator matrix of a rectangle.
* `Cslib.ForMathlib.CombinatorialRectangle.SupportedIn`: support containment inside `supp(S)`.
* `Cslib.ForMathlib.frobeniusInner`: the Frobenius inner product `∑ i, ∑ j, W i j * M i j`.

## Main results

* `Cslib.ForMathlib.CombinatorialRectangle.nonnegRank_toMatrix_le_one`: every combinatorial
  rectangle indicator matrix has nonnegative rank at most `1`.
* `Cslib.ForMathlib.exists_rectangle_supportedIn_ge_vecMulVec_of_unit_box`,
  `Cslib.ForMathlib.exists_rectangle_supportedIn_ge_vecMulVec`: greedy binary rounding of
  fractional rank-one matrices inside `supp(S)`.
* `Cslib.ForMathlib.frobeniusInner_le_of_hasNonnegFactorization`,
  `Cslib.ForMathlib.frobeniusInner_le_of_nonnegRank_le`,
  `Cslib.ForMathlib.frobeniusInner_div_le_of_nonnegRank_le`: support-restricted Fiorini hyperplane
  separation lower bounds on nonnegative factorizations and nonnegative rank.
* `Cslib.ForMathlib.frobeniusInner_le_of_forall_rectangle`: unrestricted hyperplane separation
  lower bound ([Rothvoss2017], Section 2, Lemma 5, pp. 6-7).
* `Cslib.ForMathlib.frobeniusInner_slackMatrix_le_of_hasExtendedFormulation`,
  `Cslib.ForMathlib.frobeniusInner_slackMatrix_div_le_of_hasExtendedFormulation`: polytope
  extension-complexity lower bounds for any valid inequality family on a nontrivial polytope.

## References

* [Rothvoss2017], Section 2, Lemma 5 (pp. 6-7)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1 (Theorem 3)
* [Yannakakis1991]
-/

public section

open Matrix
open Cslib.ForMathlib.Matrix (slackMatrix)

namespace Cslib.ForMathlib

section CombinatorialRectangle

variable {μ ν R : Type*}

/-- A combinatorial rectangle `rows × cols` inside a finite index grid `μ × ν`. -/
@[ext]
structure CombinatorialRectangle (μ ν : Type*) where
  /-- The row indices of the rectangle. -/
  rows : Finset μ
  /-- The column indices of the rectangle. -/
  cols : Finset ν

namespace CombinatorialRectangle

open Classical in
/-- The `0`/`1` indicator matrix of a combinatorial rectangle `rec`, with entry `1` on
`rec.rows × rec.cols` and `0` elsewhere. -/
noncomputable def toMatrix [Zero R] [One R] (rec : CombinatorialRectangle μ ν) : Matrix μ ν R :=
  Matrix.of fun i j => if i ∈ rec.rows ∧ j ∈ rec.cols then 1 else 0

/-- A combinatorial rectangle `rec` is **supported in** `S` if every pair `(i, j)` in
`rec.rows × rec.cols` lies in the support of `S` (`S i j ≠ 0`). -/
def SupportedIn [Zero R] (rec : CombinatorialRectangle μ ν) (S : Matrix μ ν R) : Prop :=
  ∀ i ∈ rec.rows, ∀ j ∈ rec.cols, S i j ≠ 0

/-- Entrywise evaluation of `CombinatorialRectangle.toMatrix` inside the rectangle. -/
@[simp, scoped grind =]
theorem toMatrix_apply_of_mem [Zero R] [One R] {rec : CombinatorialRectangle μ ν} {i : μ} {j : ν}
    (hi : i ∈ rec.rows) (hj : j ∈ rec.cols) :
    (rec.toMatrix (R := R)) i j = 1 := by
  classical
  simp [toMatrix, hi, hj]

/-- Entrywise evaluation of `CombinatorialRectangle.toMatrix` outside the row set. -/
@[simp, scoped grind =]
theorem toMatrix_apply_of_not_mem_rows [Zero R] [One R] {rec : CombinatorialRectangle μ ν}
    {i : μ} {j : ν} (hi : i ∉ rec.rows) :
    (rec.toMatrix (R := R)) i j = 0 := by
  classical
  simp [toMatrix, hi]

/-- Entrywise evaluation of `CombinatorialRectangle.toMatrix` outside the column set. -/
@[simp, scoped grind =]
theorem toMatrix_apply_of_not_mem_cols [Zero R] [One R] {rec : CombinatorialRectangle μ ν}
    {i : μ} {j : ν} (hj : j ∉ rec.cols) :
    (rec.toMatrix (R := R)) i j = 0 := by
  classical
  simp [toMatrix, hj]

/-- A rectangle with empty row set has zero indicator matrix. -/
@[simp, scoped grind =]
theorem toMatrix_empty_rows [Zero R] [One R] (cols : Finset ν) :
    (⟨∅, cols⟩ : CombinatorialRectangle μ ν).toMatrix = (0 : Matrix μ ν R) := by
  ext i j
  simp

/-- A rectangle with empty column set has zero indicator matrix. -/
@[simp, scoped grind =]
theorem toMatrix_empty_cols [Zero R] [One R] (rows : Finset μ) :
    (⟨rows, ∅⟩ : CombinatorialRectangle μ ν).toMatrix = (0 : Matrix μ ν R) := by
  ext i j
  simp

/-- Every entry of `rec.toMatrix` is nonnegative over an ordered semiring. -/
theorem toMatrix_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (rec : CombinatorialRectangle μ ν) (i : μ) (j : ν) :
    0 ≤ (rec.toMatrix (R := R)) i j := by
  by_cases hi : i ∈ rec.rows
  · by_cases hj : j ∈ rec.cols
    · simp [hi, hj]
    · simp [hj]
  · simp [hi]

scoped grind_pattern toMatrix_nonneg => (rec.toMatrix (R := R)) i j

/-- Every entry of `rec.toMatrix` is at most `1` over an ordered semiring. -/
theorem toMatrix_le_one [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (rec : CombinatorialRectangle μ ν) (i : μ) (j : ν) :
    (rec.toMatrix (R := R)) i j ≤ 1 := by
  by_cases hi : i ∈ rec.rows
  · by_cases hj : j ∈ rec.cols
    · simp [hi, hj]
    · simp [hj]
  · simp [hi]

scoped grind_pattern toMatrix_le_one => (rec.toMatrix (R := R)) i j

open Classical in
/-- The indicator matrix of a combinatorial rectangle is an outer product of `0`/`1` vectors. -/
theorem toMatrix_eq_vecMulVec [Semiring R] (rec : CombinatorialRectangle μ ν) :
    rec.toMatrix (R := R) =
      Matrix.vecMulVec (fun i => if i ∈ rec.rows then (1 : R) else 0)
        (fun j => if j ∈ rec.cols then (1 : R) else 0) := by
  ext i j
  by_cases hi : i ∈ rec.rows <;> by_cases hj : j ∈ rec.cols <;>
    simp [Matrix.vecMulVec, hi, hj]

/-- Every combinatorial rectangle indicator matrix admits a nonnegative factorization of inner
dimension `1`. -/
theorem hasNonnegFactorization_toMatrix [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (rec : CombinatorialRectangle μ ν) :
    (rec.toMatrix (R := R)).HasNonnegFactorization Unit := by
  classical
  refine ⟨Matrix.of fun i _ => if i ∈ rec.rows then 1 else 0,
    Matrix.of fun _ j => if j ∈ rec.cols then 1 else 0,
    fun i _ => by
      simp only [Matrix.of_apply]
      split_ifs <;> simp,
    fun _ j => by
      simp only [Matrix.of_apply]
      split_ifs <;> simp,
    ?_⟩
  ext i j
  by_cases hi : i ∈ rec.rows <;> by_cases hj : j ∈ rec.cols <;>
    simp [Matrix.mul_apply, hi, hj]

/-- Every combinatorial rectangle indicator matrix has nonnegative rank at most `1`. -/
theorem nonnegRank_toMatrix_le_one [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (rec : CombinatorialRectangle μ ν) :
    (rec.toMatrix (R := R)).nonnegRank ≤ 1 := by
  simpa using rec.hasNonnegFactorization_toMatrix.nonnegRank_le

/-- Characterization of `CombinatorialRectangle.SupportedIn`. -/
theorem supportedIn_iff [Zero R] {rec : CombinatorialRectangle μ ν} {S : Matrix μ ν R} :
    rec.SupportedIn S ↔ ∀ i ∈ rec.rows, ∀ j ∈ rec.cols, S i j ≠ 0 := by
  rfl

/-- Elimination rule for `CombinatorialRectangle.SupportedIn`. -/
theorem SupportedIn.ne_zero [Zero R] {rec : CombinatorialRectangle μ ν} {S : Matrix μ ν R}
    (h : rec.SupportedIn S) {i : μ} {j : ν} (hi : i ∈ rec.rows) (hj : j ∈ rec.cols) :
    S i j ≠ 0 := by
  exact h i hi j hj

/-- Subrectangles of a rectangle supported in `S` are supported in `S`. -/
theorem SupportedIn.mono [Zero R] {rec₁ rec₂ : CombinatorialRectangle μ ν} {S : Matrix μ ν R}
    (hrows : rec₁.rows ⊆ rec₂.rows) (hcols : rec₁.cols ⊆ rec₂.cols) (h : rec₂.SupportedIn S) :
    rec₁.SupportedIn S := by
  exact fun _ hi _ hj => h _ (hrows hi) _ (hcols hj)

/-- Any rectangle with empty row set is vacuously supported in every matrix. -/
@[simp]
theorem supportedIn_empty_rows [Zero R] (cols : Finset ν) (S : Matrix μ ν R) :
    (⟨∅, cols⟩ : CombinatorialRectangle μ ν).SupportedIn S := by
  exact fun _ hi => (Finset.notMem_empty _ hi).elim

/-- Any rectangle with empty column set is vacuously supported in every matrix. -/
@[simp]
theorem supportedIn_empty_cols [Zero R] (rows : Finset μ) (S : Matrix μ ν R) :
    (⟨rows, ∅⟩ : CombinatorialRectangle μ ν).SupportedIn S := by
  exact fun _ _ _ hj => (Finset.notMem_empty _ hj).elim

end CombinatorialRectangle

end CombinatorialRectangle

section FrobeniusInner

variable {μ ν R : Type*} [Fintype μ] [Fintype ν]

/-- The **Frobenius inner product** `⟨W, M⟩ = ∑ i, ∑ j, W i j * M i j` of two matrices on a finite
index grid `μ × ν` [Rothvoss2017, Section 2, p. 6]. -/
def frobeniusInner [Semiring R] (W M : Matrix μ ν R) : R :=
  ∑ i : μ, ∑ j : ν, W i j * M i j

/-- Explicit double-sum expansion of `frobeniusInner`. -/
theorem frobeniusInner_eq_sum [Semiring R] (W M : Matrix μ ν R) :
    frobeniusInner W M = ∑ i : μ, ∑ j : ν, W i j * M i j := by
  rfl

/-- `frobeniusInner` vanishes when the left matrix is zero. -/
@[simp, scoped grind =]
theorem frobeniusInner_zero_left [Semiring R] (M : Matrix μ ν R) :
    frobeniusInner (0 : Matrix μ ν R) M = 0 := by
  simp [frobeniusInner]

/-- `frobeniusInner` vanishes when the right matrix is zero. -/
@[simp, scoped grind =]
theorem frobeniusInner_zero_right [Semiring R] (W : Matrix μ ν R) :
    frobeniusInner W (0 : Matrix μ ν R) = 0 := by
  simp [frobeniusInner]

/-- Additivity of `frobeniusInner` in the left matrix. -/
@[scoped grind =]
theorem frobeniusInner_add_left [Semiring R] (W₁ W₂ M : Matrix μ ν R) :
    frobeniusInner (W₁ + W₂) M = frobeniusInner W₁ M + frobeniusInner W₂ M := by
  simp [frobeniusInner, add_mul, Finset.sum_add_distrib]

/-- Additivity of `frobeniusInner` in the right matrix. -/
@[scoped grind =]
theorem frobeniusInner_add_right [Semiring R] (W M₁ M₂ : Matrix μ ν R) :
    frobeniusInner W (M₁ + M₂) = frobeniusInner W M₁ + frobeniusInner W M₂ := by
  simp [frobeniusInner, mul_add, Finset.sum_add_distrib]

/-- `frobeniusInner` distributes over finite sums in the right argument. -/
theorem frobeniusInner_sum_right {ι : Type*} [Semiring R] (W : Matrix μ ν R)
    (s : Finset ι) (M : ι → Matrix μ ν R) :
    frobeniusInner W (∑ k ∈ s, M k) = ∑ k ∈ s, frobeniusInner W (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobeniusInner_add_right, ih, Finset.sum_insert ha]

/-- Left scalar linearity of `frobeniusInner`. -/
@[scoped grind =]
theorem frobeniusInner_smul_left [Semiring R] (c : R) (W M : Matrix μ ν R) :
    frobeniusInner (c • W) M = c * frobeniusInner W M := by
  simp [frobeniusInner, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `frobeniusInner` over a commutative semiring. -/
@[scoped grind =]
theorem frobeniusInner_smul_right [CommSemiring R] (c : R) (W M : Matrix μ ν R) :
    frobeniusInner W (c • M) = c * frobeniusInner W M := by
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Symmetry of `frobeniusInner` over a commutative semiring. -/
theorem frobeniusInner_comm [CommSemiring R] (W M : Matrix μ ν R) :
    frobeniusInner W M = frobeniusInner M W := by
  simp only [frobeniusInner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Transposition invariance of `frobeniusInner`. -/
theorem frobeniusInner_transpose [Semiring R] (W M : Matrix μ ν R) :
    frobeniusInner Wᵀ Mᵀ = frobeniusInner W M := by
  simpa [frobeniusInner] using Finset.sum_comm

/-- Frobenius inner product against a rank-one outer product `Matrix.vecMulVec x y`. -/
theorem frobeniusInner_vecMulVec [CommSemiring R] (W : Matrix μ ν R) (x : μ → R) (y : ν → R) :
    frobeniusInner W (Matrix.vecMulVec x y) = ∑ i : μ, x i * ∑ j : ν, W i j * y j := by
  simp only [frobeniusInner, Matrix.vecMulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Frobenius inner product of `W` with a combinatorial rectangle's indicator matrix is the
sum of `W` over `rec.rows × rec.cols`. -/
@[simp, scoped grind =]
theorem frobeniusInner_toMatrix [Semiring R] (W : Matrix μ ν R)
    (rec : CombinatorialRectangle μ ν) :
    frobeniusInner W (rec.toMatrix (R := R)) = ∑ i ∈ rec.rows, ∑ j ∈ rec.cols, W i j := by
  simp only [frobeniusInner]
  rw [← Finset.sum_subset (Finset.subset_univ rec.rows)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.subset_univ rec.cols)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
    · intro j _ hj
      simp [hj]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]

end FrobeniusInner

section BinaryRounding

private lemma sum_mul_le_sum_filter_pos {ι R : Type*} [Fintype ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (w c : ι → R)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    ∑ i : ι, w i * c i ≤
      ∑ i ∈ @Finset.filter ι (fun i => w i ≠ 0 ∧ 0 ≤ c i) (Classical.decPred _) Finset.univ,
        c i := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw1 i) h.2
  · by_cases hw : w i = 0
    · simp [hw]
    · have hc : c i < 0 := lt_of_not_ge fun hge => h ⟨hw, hge⟩
      exact mul_nonpos_of_nonneg_of_nonpos (hw0 i) hc.le

/-- **Greedy binary rounding inside a matrix support** ([Rothvoss2017], Section 2, proof of
Lemma 5, p. 7): any fractional rank-one matrix `x yᵀ` with `x i, y j ∈ [0, 1]` whose nonzero
entries lie in `supp(S)` is dominated in `frobeniusInner W` by a combinatorial rectangle
supported in `S` with nonnegative inner product. -/
theorem exists_rectangle_supportedIn_ge_vecMulVec_of_unit_box {μ ν R : Type*}
    [Fintype μ] [Fintype ν] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (W S : Matrix μ ν R) (x : μ → R) (y : ν → R)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1)
    (hsupp : ∀ i j, x i ≠ 0 → y j ≠ 0 → S i j ≠ 0) :
    ∃ rec : CombinatorialRectangle μ ν,
      rec.SupportedIn S ∧
      0 ≤ frobeniusInner W rec.toMatrix ∧
      frobeniusInner W (Matrix.vecMulVec x y) ≤ frobeniusInner W rec.toMatrix := by
  classical
  let rows : Finset μ := Finset.univ.filter fun i => x i ≠ 0 ∧ 0 ≤ ∑ j : ν, W i j * y j
  let cols : Finset ν := Finset.univ.filter fun j => y j ≠ 0 ∧ 0 ≤ ∑ i ∈ rows, W i j
  refine ⟨⟨rows, cols⟩, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact hsupp i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1
  · simp only [frobeniusInner_toMatrix]
    rw [Finset.sum_comm (f := fun i j => W i j)]
    exact Finset.sum_nonneg fun j hj => (Finset.mem_filter.mp hj).2.2
  · have hstep1 : frobeniusInner W (Matrix.vecMulVec x y) ≤
        ∑ i ∈ rows, ∑ j : ν, W i j * y j := by
      rw [frobeniusInner_vecMulVec]
      simpa [rows] using sum_mul_le_sum_filter_pos x (fun i => ∑ j : ν, W i j * y j) hx0 hx1
    have hswap : ∑ i ∈ rows, ∑ j : ν, W i j * y j =
        ∑ j : ν, y j * ∑ i ∈ rows, W i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hstep2 : ∑ j : ν, y j * ∑ i ∈ rows, W i j ≤
        ∑ j ∈ cols, ∑ i ∈ rows, W i j := by
      simpa [cols] using sum_mul_le_sum_filter_pos y (fun j => ∑ i ∈ rows, W i j) hy0 hy1
    calc frobeniusInner W (Matrix.vecMulVec x y)
      _ ≤ ∑ i ∈ rows, ∑ j : ν, W i j * y j := hstep1
      _ = ∑ j : ν, y j * ∑ i ∈ rows, W i j := hswap
      _ ≤ ∑ j ∈ cols, ∑ i ∈ rows, W i j := hstep2
      _ = frobeniusInner W (⟨rows, cols⟩ : CombinatorialRectangle μ ν).toMatrix := by
          rw [frobeniusInner_toMatrix, Finset.sum_comm]

/-- Scaling and greedy binary rounding for a nonnegative rank-one matrix `x yᵀ` bounded entrywise
by `B` and supported inside `supp(S)`. -/
theorem exists_rectangle_supportedIn_ge_vecMulVec {μ ν K : Type*}
    [Fintype μ] [Fintype ν] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W S : Matrix μ ν K) (x : μ → K) (y : ν → K) {B : K}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hxyB : ∀ i j, x i * y j ≤ B)
    (hsupp : ∀ i j, x i ≠ 0 → y j ≠ 0 → S i j ≠ 0) :
    ∃ rec : CombinatorialRectangle μ ν,
      rec.SupportedIn S ∧
      0 ≤ frobeniusInner W rec.toMatrix ∧
      frobeniusInner W (Matrix.vecMulVec x y) ≤ B * frobeniusInner W rec.toMatrix := by
  by_cases hxz : ∃ i, x i ≠ 0
  · by_cases hyz : ∃ j, y j ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hxz
      obtain ⟨j₀, hj₀⟩ := hyz
      have hμ : (Finset.univ : Finset μ).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      have hν : (Finset.univ : Finset ν).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      obtain ⟨im, -, him⟩ := Finset.exists_max_image Finset.univ x hμ
      obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ y hν
      have hxm_pos : 0 < x im := lt_of_lt_of_le ((hx i₀).lt_of_ne' hi₀) (him i₀ (Finset.mem_univ _))
      have hym_pos : 0 < y jm := lt_of_lt_of_le ((hy j₀).lt_of_ne' hj₀) (hjm j₀ (Finset.mem_univ _))
      let x' : μ → K := fun i => x i / x im
      let y' : ν → K := fun j => y j / y jm
      obtain ⟨rec, hrecS, hrec0, hrecLe⟩ :=
        exists_rectangle_supportedIn_ge_vecMulVec_of_unit_box W S x' y'
          (fun i => div_nonneg (hx i) hxm_pos.le)
          (fun i => (div_le_one hxm_pos).mpr (him i (Finset.mem_univ _)))
          (fun j => div_nonneg (hy j) hym_pos.le)
          (fun j => (div_le_one hym_pos).mpr (hjm j (Finset.mem_univ _)))
          (fun i j hxi hyj => hsupp i j (fun h0 => hxi (by simp [x', h0]))
            (fun h0 => hyj (by simp [y', h0])))
      have hscale : Matrix.vecMulVec x y = (x im * y jm) • Matrix.vecMulVec x' y' := by
        ext i j
        simp only [Matrix.vecMulVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, x', y']
        field_simp [hxm_pos.ne', hym_pos.ne']
      refine ⟨rec, hrecS, hrec0, ?_⟩
      rw [hscale, frobeniusInner_smul_right]
      exact (mul_le_mul_of_nonneg_left hrecLe (mul_nonneg hxm_pos.le hym_pos.le)).trans
        (mul_le_mul_of_nonneg_right (hxyB im jm) hrec0)
    · push Not at hyz
      have hzero : Matrix.vecMulVec x y = 0 := by
        ext i j
        simp [Matrix.vecMulVec, hyz j]
      exact ⟨⟨∅, ∅⟩, by simp, by simp, by simp [hzero]⟩
  · push Not at hxz
    have hzero : Matrix.vecMulVec x y = 0 := by
      ext i j
      simp [Matrix.vecMulVec, hxz i]
    exact ⟨⟨∅, ∅⟩, by simp, by simp, by simp [hzero]⟩

end BinaryRounding

section HyperplaneSeparation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {μ ν ρ ι : Type*} [Fintype μ] [Fintype ν]

/-- **Fiorini's hyperplane separation lower bound (support-restricted factorization form)**
([Rothvoss2017], Section 2, Lemma 5, pp. 6-7): if `S` admits a nonnegative factorization through
`ρ` with entries bounded above by `B ≥ 0`, and every combinatorial rectangle supported in `supp(S)`
has Frobenius inner product with `W` at most `α`, then `⟨W, S⟩ ≤ |ρ| * B * α`. -/
theorem frobeniusInner_le_of_hasNonnegFactorization [Fintype ρ]
    {W S : Matrix μ ν K} {B α : K} (hB0 : 0 ≤ B) (hSB : ∀ i j, S i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, rec.SupportedIn S →
      frobeniusInner W rec.toMatrix ≤ α)
    (hfac : S.HasNonnegFactorization ρ) :
    frobeniusInner W S ≤ (Fintype.card ρ : K) * B * α := by
  obtain ⟨T, U, hT, hU, hTU⟩ := hfac
  have hdecomp : S = ∑ k : ρ, Matrix.vecMulVec (fun i => T i k) (fun j => U k j) := by
    rw [← hTU]
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec]
  rw [hdecomp, frobeniusInner_sum_right]
  have hterm : ∀ k : ρ,
      frobeniusInner W (Matrix.vecMulVec (fun i => T i k) (fun j => U k j)) ≤ B * α := by
    intro k
    have hxyB : ∀ i j, T i k * U k j ≤ B := fun i j => by
      have hle : T i k * U k j ≤ (T * U) i j :=
        Finset.single_le_sum (f := fun k' => T i k' * U k' j)
          (fun k' _ => mul_nonneg (hT i k') (hU k' j)) (Finset.mem_univ k)
      exact hle.trans (hTU.symm ▸ hSB i j)
    have hsupp : ∀ i j, T i k ≠ 0 → U k j ≠ 0 → S i j ≠ 0 := fun i j hti huj =>
      hTU ▸ (Matrix.mul_apply_ne_zero_iff_of_nonneg hT hU i j).2 ⟨k, hti, huj⟩
    obtain ⟨rec, hrecS, -, hrecLe⟩ := exists_rectangle_supportedIn_ge_vecMulVec W S
      (fun i => T i k) (fun j => U k j) (fun i => hT i k) (fun j => hU k j) hxyB hsupp
    exact hrecLe.trans (mul_le_mul_of_nonneg_left (hW rec hrecS) hB0)
  calc ∑ k : ρ, frobeniusInner W (Matrix.vecMulVec (fun i => T i k) (fun j => U k j))
    _ ≤ ∑ _k : ρ, B * α := Finset.sum_le_sum fun k _ => hterm k
    _ = (Fintype.card ρ : K) * B * α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Fiorini's hyperplane separation lower bound (support-restricted nonnegative-rank form)**:
if `S.nonnegRank ≤ r`, `∀ i j, S i j ≤ B` with `0 ≤ B`, and every combinatorial rectangle
supported in `supp(S)` satisfies `frobeniusInner W rec.toMatrix ≤ α`, then
`frobeniusInner W S ≤ r * B * α`. -/
theorem frobeniusInner_le_of_nonnegRank_le {W S : Matrix μ ν K} {B α : K} {r : ℕ}
    (hB0 : 0 ≤ B) (hSB : ∀ i j, S i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, rec.SupportedIn S →
      frobeniusInner W rec.toMatrix ≤ α)
    (hr : S.nonnegRank ≤ r) :
    frobeniusInner W S ≤ (r : K) * B * α := by
  simpa only [Fintype.card_fin] using
    frobeniusInner_le_of_hasNonnegFactorization hB0 hSB hW (Matrix.nonnegRank_le_iff.1 hr)

/-- **Fiorini's hyperplane separation lower bound (unrestricted form)**
([Rothvoss2017], Section 2, Lemma 5, pp. 6-7): if `S.nonnegRank ≤ r`, `∀ i j, S i j ≤ B` with
`0 ≤ B`, and every combinatorial rectangle satisfies `frobeniusInner W rec.toMatrix ≤ α`, then
`frobeniusInner W S ≤ r * B * α`. -/
theorem frobeniusInner_le_of_forall_rectangle {W S : Matrix μ ν K} {B α : K} {r : ℕ}
    (hB0 : 0 ≤ B) (hSB : ∀ i j, S i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, frobeniusInner W rec.toMatrix ≤ α)
    (hr : S.nonnegRank ≤ r) :
    frobeniusInner W S ≤ (r : K) * B * α :=
  frobeniusInner_le_of_nonnegRank_le hB0 hSB (fun rec _ => hW rec) hr

/-- Quotient form of Fiorini's hyperplane separation lower bound on nonnegative rank
([Rothvoss2017], Section 2, Lemma 5, p. 6): under `0 < B` and `0 < α`,
`frobeniusInner W S / (B * α) ≤ r` whenever `S.nonnegRank ≤ r`. -/
theorem frobeniusInner_div_le_of_nonnegRank_le {W S : Matrix μ ν K} {B α : K} {r : ℕ}
    (hB : 0 < B) (hα : 0 < α) (hSB : ∀ i j, S i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, rec.SupportedIn S →
      frobeniusInner W rec.toMatrix ≤ α)
    (hr : S.nonnegRank ≤ r) :
    frobeniusInner W S / (B * α) ≤ r := by
  rw [div_le_iff₀ (mul_pos hB hα)]
  simpa only [mul_assoc] using frobeniusInner_le_of_nonnegRank_le hB.le hSB hW hr

/-- **Fiorini's hyperplane separation lower bound for polytope extended formulations**
([Rothvoss2017], Section 2, Lemma 5, pp. 6-7): for any nontrivial polytope
`P = convexHull K (Set.range V)` and any family of valid inequalities `A *ᵥ x ≤ b` on `P`, if
`P` has an extended formulation of size `r`, the slack matrix entries are bounded by `B ≥ 0`, and
every combinatorial rectangle supported in the slack matrix has Frobenius inner product with `W`
at most `α`, then `frobeniusInner W (slackMatrix A b V) ≤ r * B * α`. -/
theorem frobeniusInner_slackMatrix_le_of_hasExtendedFormulation [Fintype ι]
    {P : Set (ι → K)} {A : Matrix μ ι K} {b : μ → K} {V : ν → ι → K}
    {W : Matrix μ ν K} {B α : K} {r : ℕ}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull K (Set.range V)) (hP : P.Nontrivial)
    (hB0 : 0 ≤ B) (hSB : ∀ i j, slackMatrix A b V i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, rec.SupportedIn (slackMatrix A b V) →
      frobeniusInner W rec.toMatrix ≤ α)
    (hEF : HasExtendedFormulation P r) :
    frobeniusInner W (slackMatrix A b V) ≤ (r : K) * B * α := by
  obtain ⟨_, _, _, _, _, _, _, _, hEF'⟩ := hEF
  have hxc : extensionComplexity P ≤ r := by
    simpa only [Fintype.card_fin] using IsExtendedFormulation.extensionComplexity_le hEF'
  exact frobeniusInner_le_of_nonnegRank_le hB0 hSB hW
    ((nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le hA hV hP).trans hxc)

/-- Quotient form of Fiorini's hyperplane separation lower bound for polytope extended formulations
([Rothvoss2017], Section 2, Lemma 5, p. 6): under `0 < B` and `0 < α`,
`frobeniusInner W (slackMatrix A b V) / (B * α) ≤ r` for every size-`r` extended formulation of a
nontrivial polytope `P = convexHull K (Set.range V)` with valid inequalities `A *ᵥ x ≤ b`. -/
theorem frobeniusInner_slackMatrix_div_le_of_hasExtendedFormulation [Fintype ι]
    {P : Set (ι → K)} {A : Matrix μ ι K} {b : μ → K} {V : ν → ι → K}
    {W : Matrix μ ν K} {B α : K} {r : ℕ}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull K (Set.range V)) (hP : P.Nontrivial)
    (hB : 0 < B) (hα : 0 < α) (hSB : ∀ i j, slackMatrix A b V i j ≤ B)
    (hW : ∀ rec : CombinatorialRectangle μ ν, rec.SupportedIn (slackMatrix A b V) →
      frobeniusInner W rec.toMatrix ≤ α)
    (hEF : HasExtendedFormulation P r) :
    frobeniusInner W (slackMatrix A b V) / (B * α) ≤ r := by
  rw [div_le_iff₀ (mul_pos hB hα)]
  simpa only [mul_assoc] using
    frobeniusInner_slackMatrix_le_of_hasExtendedFormulation hA hV hP hB.le hSB hW hEF

end HyperplaneSeparation

section BoundaryWitnesses

private lemma sum_fin2_eq (s : Finset (Fin 2)) (f : Fin 2 → ℝ) :
    ∑ x ∈ s, f x = (if 0 ∈ s then f 0 else 0) + (if 1 ∈ s then f 1 else 0) := by
  have h := (Finset.sum_ite_mem Finset.univ s f).symm
  rw [Finset.univ_inter, Fin.sum_univ_two] at h
  exact h

/-- Concrete non-vacuity witness on the `2 × 2` identity matrix: support-restricted hyperplane
separation with `W = I₂`, `B = 1`, `α = 1` certifies `2 ≤ r` sharply. -/
private example {r : ℕ} (hr : (1 : Matrix (Fin 2) (Fin 2) ℝ).nonnegRank ≤ r) : 2 ≤ r := by
  have hbound : frobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ≤ (r : ℝ) * 1 * 1 := by
    refine frobeniusInner_le_of_nonnegRank_le (by norm_num) (fun i j => ?_) (fun rec hrec => ?_) hr
    · fin_cases i <;> fin_cases j <;> simp
    · rw [frobeniusInner_toMatrix, sum_fin2_eq rec.rows]
      simp only [sum_fin2_eq rec.cols]
      by_cases hr0 : (0 : Fin 2) ∈ rec.rows <;> by_cases hr1 : (1 : Fin 2) ∈ rec.rows <;>
        by_cases hc0 : (0 : Fin 2) ∈ rec.cols <;> by_cases hc1 : (1 : Fin 2) ∈ rec.cols
      · exact absurd (by simp) (hrec.ne_zero hr0 hc1)
      · exact absurd (by simp) (hrec.ne_zero hr1 hc0)
      · exact absurd (by simp) (hrec.ne_zero hr0 hc1)
      all_goals simp [hr0, hr1, hc0, hc1]
  have hval : frobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 := by
    simp [frobeniusInner_eq_sum, Fin.sum_univ_two]
    norm_num
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by linarith
  exact_mod_cast hr_real

/-- Concrete non-vacuity witness for the unrestricted form on `I₂`: with `W = 2 I₂ - J₂`
(`+1` on the diagonal, `-1` off the diagonal), every combinatorial rectangle has Frobenius inner
product at most `1`, certifying `2 ≤ r`. -/
private example {r : ℕ} (hr : (1 : Matrix (Fin 2) (Fin 2) ℝ).nonnegRank ≤ r) : 2 ≤ r := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 1 else -1
  have hbound : frobeniusInner W (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (r : ℝ) * 1 * 1 := by
    refine frobeniusInner_le_of_forall_rectangle (by norm_num)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp) (fun rec => ?_) hr
    rw [frobeniusInner_toMatrix, sum_fin2_eq rec.rows]
    simp only [sum_fin2_eq rec.cols]
    by_cases hr0 : (0 : Fin 2) ∈ rec.rows <;> by_cases hr1 : (1 : Fin 2) ∈ rec.rows <;>
      by_cases hc0 : (0 : Fin 2) ∈ rec.cols <;> by_cases hc1 : (1 : Fin 2) ∈ rec.cols <;>
      simp [W, hr0, hr1, hc0, hc1]
  have hval : frobeniusInner W (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    simp [W, frobeniusInner_eq_sum, Fin.sum_univ_two]
    norm_num
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by linarith
  exact_mod_cast hr_real

/-- Zero-matrix boundary witness: `r = 0` satisfies the bound trivially. -/
private example (W : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner W (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (0 : ℕ) * (0 : ℝ) * (0 : ℝ) :=
  frobeniusInner_le_of_nonnegRank_le le_rfl (fun _ _ => le_rfl)
    (fun rec hrec => by
      have hempty : rec.rows = ∅ ∨ rec.cols = ∅ := by
        by_contra hne
        push Not at hne
        obtain ⟨i, hi⟩ := hne.1
        obtain ⟨j, hj⟩ := hne.2
        exact hrec.ne_zero hi hj rfl
      rcases hempty with hr | hc
      · simp [hr]
      · simp [hc])
    (by simp)

/-- Empty-index boundary witness showing why `0 ≤ B` is required in the general theorem:
on `Empty × Empty`, `∀ i j, S i j ≤ -1` holds vacuously while `1 * (-1) * 1 < 0 = ⟨W, S⟩`. -/
private example :
    ∃ (W S : Matrix Empty Empty ℝ) (B α : ℝ) (r : ℕ),
      (∀ i j, S i j ≤ B) ∧
      (∀ rec : CombinatorialRectangle Empty Empty, rec.SupportedIn S →
        frobeniusInner W rec.toMatrix ≤ α) ∧
      S.nonnegRank ≤ r ∧
      (r : ℝ) * B * α < frobeniusInner W S :=
  ⟨0, 0, -1, 1, 1, fun i => i.elim, fun rec _ => by simp, by simp, by norm_num⟩

end BoundaryWitnesses

end Cslib.ForMathlib
