/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/RealPsdRank.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PsdRank
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real symmetric positive semidefinite factorizations and PSD rank

A *real symmetric PSD factorization* of a real matrix `M : Matrix m n ℝ` of size `r`
(`Cslib.ForMathlib.Matrix.RealPsdFactorization`) consists of families of `r × r` real symmetric
positive semidefinite matrices `left i` and `right j` satisfying `(left i * right j).trace = M i j`
[GouveiaParriloThomas2013, Definition 4.3, p. 13];
[LeeRaghavendraSteurer2015, Definition 1.7, p. 8];
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 4, p. 16]. The *real PSD rank*
`Cslib.ForMathlib.Matrix.realPsdRank` is the least `r : ℕ` admitting such a factorization, or `⊤`
if none exists.

## Main definitions

* `Cslib.ForMathlib.Matrix.RealPsdFactorization`: named-field structure bundling real symmetric
  PSD factor families `left`, `right` and the trace-product identity.
* `Cslib.ForMathlib.Matrix.HasRealPsdFactorization`: proposition asserting existence of a size-`r`
  real symmetric PSD factorization.
* `Cslib.ForMathlib.Matrix.realPsdRank`: the real symmetric PSD rank in `ℕ∞`.

## Main results

* `Cslib.ForMathlib.Matrix.realPsdRank_le_iff`, `Cslib.ForMathlib.Matrix.le_realPsdRank_iff`:
  characterizations of upper and lower bounds via factorizations.
* `Cslib.ForMathlib.Matrix.realPsdRank_eq_zero_iff`: only the zero matrix has real PSD rank zero.
* `Cslib.ForMathlib.Matrix.realPsdRank_transpose`: transposition preserves real PSD rank.
* `Cslib.ForMathlib.Matrix.realPsdRank_submatrix_le`,
  `Cslib.ForMathlib.Matrix.realPsdRank_submatrix_equiv`: monotonicity and invariance under
  submatrices.
* `Cslib.ForMathlib.Matrix.realPsdRank_le_nonnegRank`,
  `Cslib.ForMathlib.Matrix.realPsdRank_ne_top_iff`: comparison with nonnegative rank and finiteness
  characterization.
* `Cslib.ForMathlib.Matrix.realPsdRank_add_le`, `Cslib.ForMathlib.Matrix.realPsdRank_smul_of_pos`:
  subadditivity and positive scaling invariance.
* `Cslib.ForMathlib.Matrix.psdRank_le_realPsdRank`,
  `Cslib.ForMathlib.Matrix.realPsdRank_le_two_mul_psdRank`: exact factor-of-two comparison with
  complex PSD rank (`Cslib.ForMathlib.Matrix.psdRank`) via complexification and realification of
  Hermitian matrices.
* `Cslib.ForMathlib.Matrix.RealPsdFactorization.rank_le_choose`,
  `Cslib.ForMathlib.Matrix.two_mul_rank_le_realPsdRank_mul_succ`,
  `Cslib.ForMathlib.Matrix.realPsdRank_eq_rank_of_rank_le_two`: symmetric-dimension rank lower
  bound (`2 * M.rank ≤ r * (r + 1)`, [GouveiaParriloThomas2013, Proposition 4.7, p. 14]) and
  rank-at-most-2 collapse.

## Attribution

Reuses `Matrix.nonnegRank` and `Cslib.ForMathlib.Matrix.psdRank` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank`, `PsdRank`, and
`CslibFrontier.Foundations.Data.ENat.IInf` (Samuel Schlesinger),
`Matrix.fromBlocks_posSemidef_diagonal` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder` (Christian Reitwiessner),
and `Cslib.ForMathlib.Matrix.rank_mul_le_card` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank` (Samuel Schlesinger, Karn Seth,
Sam McGuire).

## References

* [GouveiaParriloThomas2013], Section 4.1 (Definition 4.1, p. 12; Definition 4.3, p. 13;
  Propositions 4.7 and 4.8, p. 14; Example 4.9, p. 14)
* [LeeRaghavendraSteurer2015], Section 1.3 (Definition 1.7, p. 8; Proposition 1.10, p. 10)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 4 (p. 16)
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder` (Christian Reitwiessner)
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank` (Samuel Schlesinger, Karn Seth,
  Sam McGuire)
-/

public section

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

variable {l m n o : Type*}

/-! ### 1. Real symmetric PSD factorizations and real PSD rank -/

/-- A **real symmetric PSD factorization** of `M : Matrix m n ℝ` of size `r`: families of `r × r`
real symmetric positive semidefinite matrices `left i`, `right j` satisfying
`Tr(left i * right j) = M i j` [GouveiaParriloThomas2013, Definition 4.3, p. 13];
[LeeRaghavendraSteurer2015, Definition 1.7, p. 8]. -/
structure RealPsdFactorization (M : Matrix m n ℝ) (r : ℕ) where
  /-- Left real symmetric PSD matrix family indexed by rows of `M`. -/
  left : m → Matrix (Fin r) (Fin r) ℝ
  /-- Right real symmetric PSD matrix family indexed by columns of `M`. -/
  right : n → Matrix (Fin r) (Fin r) ℝ
  /-- Every left factor is real symmetric positive semidefinite. -/
  left_posSemidef : ∀ i, (left i).PosSemidef
  /-- Every right factor is real symmetric positive semidefinite. -/
  right_posSemidef : ∀ j, (right j).PosSemidef
  /-- Trace inner product recovers each entry of `M`. -/
  trace_mul_eq : ∀ i j, (left i * right j).trace = M i j

/-- `M : Matrix m n ℝ` admits a real symmetric PSD factorization of size `r`
(see `RealPsdFactorization`). -/
def HasRealPsdFactorization (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  Nonempty (RealPsdFactorization M r)

/-- The **real symmetric PSD rank** of `M : Matrix m n ℝ`: the least `r : ℕ` admitting a size-`r`
real symmetric PSD factorization, or `⊤` if none exists
[GouveiaParriloThomas2013, Definition 4.3, p. 13];
[LeeRaghavendraSteurer2015, Definition 1.7, p. 8]. -/
noncomputable def realPsdRank (M : Matrix m n ℝ) : ℕ∞ :=
  ⨅ r : {r : ℕ // HasRealPsdFactorization M r}, (r.val : ℕ∞)

/-- Characterization of `HasRealPsdFactorization` as nonemptiness of `RealPsdFactorization`. -/
@[scoped grind =]
theorem hasRealPsdFactorization_iff {M : Matrix m n ℝ} {r : ℕ} :
    HasRealPsdFactorization M r ↔ Nonempty (RealPsdFactorization M r) :=
  Iff.rfl

/-- A concrete `RealPsdFactorization` witnesses `HasRealPsdFactorization`. -/
theorem RealPsdFactorization.hasRealPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : HasRealPsdFactorization M r :=
  ⟨F⟩

/-- Every entry of a matrix with a real PSD factorization is nonnegative. -/
theorem RealPsdFactorization.nonneg {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) (i : m) (j : n) : 0 ≤ M i j := by
  rw [← F.trace_mul_eq i j]
  exact (F.left_posSemidef i).trace_mul_nonneg (F.right_posSemidef j)

/-- Only entrywise nonnegative matrices admit real PSD factorizations. -/
theorem HasRealPsdFactorization.nonneg {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) (i : m) (j : n) : 0 ≤ M i j :=
  let ⟨F⟩ := h
  F.nonneg i j

scoped grind_pattern RealPsdFactorization.nonneg => F.left i, F.right j

/-! ### 2. Combinators on `RealPsdFactorization` -/

/-- Transposing a real PSD factorization swaps the left and right factor families. -/
def RealPsdFactorization.transpose {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : RealPsdFactorization Mᵀ r where
  left := F.right
  right := F.left
  left_posSemidef := F.right_posSemidef
  right_posSemidef := F.left_posSemidef
  trace_mul_eq j i := by
    rw [Matrix.trace_mul_comm, F.trace_mul_eq i j, Matrix.transpose_apply]

@[simp, scoped grind =]
theorem RealPsdFactorization.transpose_left {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : F.transpose.left = F.right := by
  rfl

@[simp, scoped grind =]
theorem RealPsdFactorization.transpose_right {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : F.transpose.right = F.left := by
  rfl

/-- Restricting a real PSD factorization along row and column maps gives one for the submatrix. -/
def RealPsdFactorization.submatrix {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) (e₁ : l → m) (e₂ : o → n) :
    RealPsdFactorization (M.submatrix e₁ e₂) r where
  left i := F.left (e₁ i)
  right j := F.right (e₂ j)
  left_posSemidef i := F.left_posSemidef (e₁ i)
  right_posSemidef j := F.right_posSemidef (e₂ j)
  trace_mul_eq i j := F.trace_mul_eq (e₁ i) (e₂ j)

@[simp, scoped grind =]
theorem RealPsdFactorization.submatrix_left {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) (e₁ : l → m) (e₂ : o → n) (i : l) :
    (F.submatrix e₁ e₂).left i = F.left (e₁ i) := by
  rfl

@[simp, scoped grind =]
theorem RealPsdFactorization.submatrix_right {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) (e₁ : l → m) (e₂ : o → n) (j : o) :
    (F.submatrix e₁ e₂).right j = F.right (e₂ j) := by
  rfl

/-- Nonnegative scalar multiplication scales the left factors of a real PSD factorization. -/
def RealPsdFactorization.smul {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) {c : ℝ} (hc : 0 ≤ c) :
    RealPsdFactorization (c • M) r where
  left i := c • F.left i
  right := F.right
  left_posSemidef i := (F.left_posSemidef i).smul hc
  right_posSemidef := F.right_posSemidef
  trace_mul_eq i j := by
    rw [Matrix.smul_mul, Matrix.trace_smul, F.trace_mul_eq i j, Matrix.smul_apply]

@[simp, scoped grind =]
theorem RealPsdFactorization.smul_left {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) {c : ℝ} (hc : 0 ≤ c) (i : m) :
    (F.smul hc).left i = c • F.left i := by
  rfl

@[simp, scoped grind =]
theorem RealPsdFactorization.smul_right {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) {c : ℝ} (hc : 0 ≤ c) :
    (F.smul hc).right = F.right := by
  rfl

/-- Block-diagonal sum of two real PSD factorizations yields a real PSD factorization of `M₁ + M₂`
of size `r₁ + r₂`. -/
def RealPsdFactorization.add {M₁ M₂ : Matrix m n ℝ} {r₁ r₂ : ℕ}
    (F₁ : RealPsdFactorization M₁ r₁) (F₂ : RealPsdFactorization M₂ r₂) :
    RealPsdFactorization (M₁ + M₂) (r₁ + r₂) where
  left i := (Matrix.fromBlocks (F₁.left i) 0 0 (F₂.left i)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  right j := (Matrix.fromBlocks (F₁.right j) 0 0 (F₂.right j)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  left_posSemidef i :=
    (Matrix.fromBlocks_posSemidef_diagonal _ _
      (F₁.left_posSemidef i) (F₂.left_posSemidef i)).submatrix _
  right_posSemidef j :=
    (Matrix.fromBlocks_posSemidef_diagonal _ _
      (F₁.right_posSemidef j) (F₂.right_posSemidef j)).submatrix _
  trace_mul_eq i j := by
    rw [Matrix.submatrix_mul_equiv,
      show ∀ X : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ,
        (X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace = X.trace from
          fun _ => Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.trace_fromBlocks,
      F₁.trace_mul_eq i j, F₂.trace_mul_eq i j, Matrix.add_apply]

/-- Padding a real PSD factorization with zero blocks increases its size from `r` to any
`r' ≥ r`. -/
def RealPsdFactorization.pad {M : Matrix m n ℝ} {r r' : ℕ}
    (F : RealPsdFactorization M r) (h : r ≤ r') : RealPsdFactorization M r' :=
  let e : Fin r' ≃ Fin r ⊕ Fin (r' - r) :=
    (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
  { left := fun i =>
      (Matrix.fromBlocks (F.left i) (0 : Matrix (Fin r) (Fin (r' - r)) ℝ) 0 0).submatrix e e
    right := fun j =>
      (Matrix.fromBlocks (F.right j) (0 : Matrix (Fin r) (Fin (r' - r)) ℝ) 0 0).submatrix e e
    left_posSemidef := fun i =>
      (Matrix.fromBlocks_posSemidef_diagonal _ _ (F.left_posSemidef i) PosSemidef.zero).submatrix _
    right_posSemidef := fun j =>
      (Matrix.fromBlocks_posSemidef_diagonal _ _ (F.right_posSemidef j) PosSemidef.zero).submatrix _
    trace_mul_eq := fun i j => by
      rw [Matrix.submatrix_mul_equiv,
        show ∀ X : Matrix (Fin r ⊕ Fin (r' - r)) (Fin r ⊕ Fin (r' - r)) ℝ,
          (X.submatrix e e).trace = X.trace from fun _ => Fintype.sum_equiv e _ _ fun _ => rfl,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.trace_fromBlocks,
        Matrix.trace_zero, F.trace_mul_eq i j] }

/-- A diagonal real PSD factorization constructed from a nonnegative matrix factorization
`T * U = M` [GouveiaParriloThomas2013, Proposition 4.7, p. 14]. -/
def RealPsdFactorization.ofNonneg {M : Matrix m n ℝ} {r : ℕ}
    (T : Matrix m (Fin r) ℝ) (U : Matrix (Fin r) n ℝ)
    (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) (hTU : T * U = M) :
    RealPsdFactorization M r where
  left i := Matrix.diagonal (fun k => T i k)
  right j := Matrix.diagonal (fun k => U k j)
  left_posSemidef i := PosSemidef.diagonal (fun k => hT i k)
  right_posSemidef j := PosSemidef.diagonal (fun k => hU k j)
  trace_mul_eq i j := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Matrix.mul_apply, hTU]

@[simp, scoped grind =]
theorem RealPsdFactorization.ofNonneg_left {M : Matrix m n ℝ} {r : ℕ}
    (T : Matrix m (Fin r) ℝ) (U : Matrix (Fin r) n ℝ)
    (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) (hTU : T * U = M) (i : m) :
    (RealPsdFactorization.ofNonneg T U hT hU hTU).left i = Matrix.diagonal (fun k => T i k) := by
  rfl

@[simp, scoped grind =]
theorem RealPsdFactorization.ofNonneg_right {M : Matrix m n ℝ} {r : ℕ}
    (T : Matrix m (Fin r) ℝ) (U : Matrix (Fin r) n ℝ)
    (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) (hTU : T * U = M) (j : n) :
    (RealPsdFactorization.ofNonneg T U hT hU hTU).right j = Matrix.diagonal (fun k => U k j) := by
  rfl

/-- A rank-one pure-state real PSD factorization from squared dot products
`M i j = (u i ⬝ᵥ v j) ^ 2` [GouveiaParriloThomas2013, Proposition 4.8, p. 14]. -/
def RealPsdFactorization.ofInnerSq {M : Matrix m n ℝ} {r : ℕ}
    (u : m → Fin r → ℝ) (v : n → Fin r → ℝ)
    (hM : ∀ i j, M i j = (u i ⬝ᵥ v j) ^ 2) : RealPsdFactorization M r where
  left i := Matrix.vecMulVec (u i) (u i)
  right j := Matrix.vecMulVec (v j) (v j)
  left_posSemidef i := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (u i)
  right_posSemidef j := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v j)
  trace_mul_eq i j := by
    rw [hM i j, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

@[simp, scoped grind =]
theorem RealPsdFactorization.ofInnerSq_left {M : Matrix m n ℝ} {r : ℕ}
    (u : m → Fin r → ℝ) (v : n → Fin r → ℝ)
    (hM : ∀ i j, M i j = (u i ⬝ᵥ v j) ^ 2) (i : m) :
    (RealPsdFactorization.ofInnerSq u v hM).left i = Matrix.vecMulVec (u i) (u i) := by
  rfl

@[simp, scoped grind =]
theorem RealPsdFactorization.ofInnerSq_right {M : Matrix m n ℝ} {r : ℕ}
    (u : m → Fin r → ℝ) (v : n → Fin r → ℝ)
    (hM : ∀ i j, M i j = (u i ⬝ᵥ v j) ^ 2) (j : n) :
    (RealPsdFactorization.ofInnerSq u v hM).right j = Matrix.vecMulVec (v j) (v j) := by
  rfl

/-- Padding preserves `HasRealPsdFactorization` monotonically in size. -/
theorem HasRealPsdFactorization.mono {M : Matrix m n ℝ} {r r' : ℕ} (h : r ≤ r')
    (hM : HasRealPsdFactorization M r) : HasRealPsdFactorization M r' :=
  let ⟨F⟩ := hM
  ⟨F.pad h⟩

/-! ### 3. First properties of `realPsdRank` -/

/-- Any size-`r` real PSD factorization bounds `realPsdRank M` by `r`. -/
theorem RealPsdFactorization.realPsdRank_le {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : realPsdRank M ≤ r :=
  ENat.iInf_subtype_natCast_le (d := id) F.hasRealPsdFactorization

/-- Existence of a size-`r` real PSD factorization bounds `realPsdRank M` by `r`. -/
theorem HasRealPsdFactorization.realPsdRank_le {M : Matrix m n ℝ} {r : ℕ}
    (h : HasRealPsdFactorization M r) : realPsdRank M ≤ r :=
  ENat.iInf_subtype_natCast_le (d := id) h

/-- Lower bounds on `realPsdRank M` are lower bounds on every size-`r` real PSD factorization. -/
@[scoped grind =]
theorem le_realPsdRank_iff {M : Matrix m n ℝ} {c : ℕ∞} :
    c ≤ realPsdRank M ↔ ∀ r, HasRealPsdFactorization M r → c ≤ r :=
  ENat.le_iInf_subtype_natCast_iff (d := id)

/-- `realPsdRank M ≤ r` holds if and only if `M` has a size-`r` real PSD factorization. -/
@[scoped grind =]
theorem realPsdRank_le_iff {M : Matrix m n ℝ} {r : ℕ} :
    realPsdRank M ≤ r ↔ HasRealPsdFactorization M r :=
  ⟨fun h =>
      let ⟨_, hs, hsr⟩ := (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).mp h
      hs.mono hsr,
    fun h => h.realPsdRank_le⟩

/-- The zero matrix has real PSD rank `0`. -/
@[simp, scoped grind =]
theorem realPsdRank_zero : realPsdRank (0 : Matrix m n ℝ) = 0 :=
  nonpos_iff_eq_zero.mp <| realPsdRank_le_iff.mpr
    ⟨{ left := fun _ => 0
       right := fun _ => 0
       left_posSemidef := fun _ => PosSemidef.zero
       right_posSemidef := fun _ => PosSemidef.zero
       trace_mul_eq := fun _ _ => by simp only [Matrix.mul_zero, Matrix.trace_zero,
         Matrix.zero_apply] }⟩

/-- Only the zero matrix has real PSD rank `0`. -/
@[simp, scoped grind =]
theorem realPsdRank_eq_zero_iff {M : Matrix m n ℝ} : realPsdRank M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ realPsdRank_zero⟩
  obtain ⟨F⟩ := realPsdRank_le_iff.mp h.le
  ext i j
  have h0 := F.trace_mul_eq i j
  rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact h0.symm

/-- Transposition preserves real PSD rank. -/
@[simp, scoped grind =]
theorem realPsdRank_transpose {M : Matrix m n ℝ} : realPsdRank Mᵀ = realPsdRank M := by
  refine le_antisymm ?_ ?_
  · exact le_realPsdRank_iff.mpr fun _ ⟨F⟩ => F.transpose.realPsdRank_le
  · exact le_realPsdRank_iff.mpr fun _ ⟨F⟩ => by
      simpa only [Matrix.transpose_transpose] using F.transpose.realPsdRank_le

/-- Passing to a submatrix cannot increase real PSD rank. -/
theorem realPsdRank_submatrix_le (M : Matrix m n ℝ) (e₁ : l → m) (e₂ : o → n) :
    realPsdRank (M.submatrix e₁ e₂) ≤ realPsdRank M :=
  le_realPsdRank_iff.mpr fun _ ⟨F⟩ => (F.submatrix e₁ e₂).realPsdRank_le

scoped grind_pattern realPsdRank_submatrix_le => realPsdRank (M.submatrix e₁ e₂)

/-- Reindexing rows and columns by equivalences preserves real PSD rank. -/
@[simp, scoped grind =]
theorem realPsdRank_submatrix_equiv (M : Matrix m n ℝ) (e₁ : l ≃ m) (e₂ : o ≃ n) :
    realPsdRank (M.submatrix e₁ e₂) = realPsdRank M :=
  le_antisymm (realPsdRank_submatrix_le M e₁ e₂) <| by
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      realPsdRank_submatrix_le (M.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Nonnegative scaling cannot increase real PSD rank. -/
theorem realPsdRank_smul_le {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    realPsdRank (c • M) ≤ realPsdRank M :=
  le_realPsdRank_iff.mpr fun _ ⟨F⟩ => (F.smul hc).realPsdRank_le

/-- Positive scalar multiplication preserves real PSD rank. -/
theorem realPsdRank_smul_of_pos {M : Matrix m n ℝ} {c : ℝ} (hc : 0 < c) :
    realPsdRank (c • M) = realPsdRank M :=
  le_antisymm (realPsdRank_smul_le hc.le) <| by
    simpa only [inv_smul_smul₀ hc.ne'] using realPsdRank_smul_le (M := c • M) (inv_nonneg.mpr hc.le)

/-- Real PSD rank is subadditive under matrix addition. -/
theorem realPsdRank_add_le (M₁ M₂ : Matrix m n ℝ) :
    realPsdRank (M₁ + M₂) ≤ realPsdRank M₁ + realPsdRank M₂ := by
  by_cases h1 : realPsdRank M₁ = ⊤
  · rw [h1, top_add]
    exact le_top
  · by_cases h2 : realPsdRank M₂ = ⊤
    · rw [h2, add_top]
      exact le_top
    · obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp h1
      obtain ⟨r₂, hr₂⟩ := ENat.ne_top_iff_exists.mp h2
      obtain ⟨F₁⟩ := realPsdRank_le_iff.mp hr₁.symm.le
      obtain ⟨F₂⟩ := realPsdRank_le_iff.mp hr₂.symm.le
      rw [← hr₁, ← hr₂, ← Nat.cast_add]
      exact (F₁.add F₂).realPsdRank_le

/-- A nonnegative factorization yields a real symmetric PSD factorization of the same size. -/
theorem HasNonnegFactorization.hasRealPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : M.HasNonnegFactorization (Fin r)) : HasRealPsdFactorization M r :=
  let ⟨T, U, hT, hU, hTU⟩ := h
  ⟨RealPsdFactorization.ofNonneg T U hT hU hTU⟩

/-- **Real PSD rank is at most nonnegative rank**: `realPsdRank M ≤ M.nonnegRank`
[GouveiaParriloThomas2013, Proposition 4.7, p. 14]. -/
theorem realPsdRank_le_nonnegRank {M : Matrix m n ℝ} : realPsdRank M ≤ M.nonnegRank :=
  le_nonnegRank_iff.mpr fun _ h =>
    (HasNonnegFactorization.hasRealPsdFactorization h).realPsdRank_le

scoped grind_pattern realPsdRank_le_nonnegRank => realPsdRank M

/-- A matrix with finitely many rows has finite real PSD rank iff it is entrywise nonnegative. -/
theorem realPsdRank_ne_top_iff [Finite m] {M : Matrix m n ℝ} :
    realPsdRank M ≠ ⊤ ↔ ∀ i j, 0 ≤ M i j :=
  ⟨fun h i j =>
      let ⟨_, hr⟩ := ENat.ne_top_iff_exists.mp h
      (realPsdRank_le_iff.mp hr.symm.le).nonneg i j,
    fun hM => ne_top_of_le_ne_top (nonnegRank_ne_top_iff.mpr hM) realPsdRank_le_nonnegRank⟩

/-- The real PSD rank of an entrywise nonnegative matrix is at most its number of rows. -/
theorem realPsdRank_le_card_height [Fintype m] {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    realPsdRank M ≤ Fintype.card m :=
  realPsdRank_le_nonnegRank.trans (nonnegRank_le_card_height hM)

/-- The real PSD rank of an entrywise nonnegative matrix is at most its number of columns. -/
theorem realPsdRank_le_card_width [Fintype n] {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    realPsdRank M ≤ Fintype.card n :=
  realPsdRank_le_nonnegRank.trans (nonnegRank_le_card_width hM)

/-! ### 4. Comparison with complex PSD rank (`PsdRank.lean`) -/

private theorem posSemidef_map_ofReal {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hmap : (star B * B).map Complex.ofReal =
      (B.map Complex.ofReal)ᴴ * (B.map Complex.ofReal) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmap]
  exact Matrix.posSemidef_conjTranspose_mul_self (B.map Complex.ofReal)

/-- Every real symmetric PSD factorization lifts to a complex PSD factorization of the same size
by viewing real symmetric matrices as complex Hermitian matrices. -/
theorem RealPsdFactorization.hasPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : HasPsdFactorization M r := by
  refine ⟨fun i => (F.left i).map Complex.ofReal, fun j => (F.right j).map Complex.ofReal,
    fun i => posSemidef_map_ofReal (F.left_posSemidef i),
    fun j => posSemidef_map_ofReal (F.right_posSemidef j), fun i j => ?_⟩
  have hmul : (F.left i).map Complex.ofReal * (F.right j).map Complex.ofReal =
      (F.left i * F.right j).map Complex.ofReal := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmul, ← F.trace_mul_eq i j, Matrix.trace, Matrix.trace, Complex.ofReal_sum]
  simp only [Matrix.diag_apply, Matrix.map_apply]

/-- **Complex PSD rank is at most real PSD rank**: `psdRank M ≤ realPsdRank M`. -/
theorem psdRank_le_realPsdRank {M : Matrix m n ℝ} : psdRank M ≤ realPsdRank M :=
  le_realPsdRank_iff.mpr fun _ ⟨F⟩ => F.hasPsdFactorization.psdRank_le

scoped grind_pattern psdRank_le_realPsdRank => realPsdRank M

/-- Standard realification `A ↦ [[Re A, -Im A], [Im A, Re A]]` of a complex matrix into a real
matrix of twice the size. -/
private def realifyMatrix {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

private theorem realifyMatrix_mul {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  dsimp only [realifyMatrix]
  rw [Matrix.fromBlocks_multiply]
  ext p r
  cases p <;> cases r <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.map_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Matrix.neg_mul, Matrix.mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

private theorem realifyMatrix_conjTranspose {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    realifyMatrix Aᴴ = (realifyMatrix A)ᵀ := by
  ext p r
  cases p <;> cases r <;>
    simp only [realifyMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, neg_neg]

private theorem trace_realifyMatrix {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    (realifyMatrix A).trace = 2 * A.trace.re := by
  dsimp only [realifyMatrix]
  rw [Matrix.trace_fromBlocks, Matrix.trace, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.map_apply]
  ring

private theorem posSemidef_realifyMatrix {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.PosSemidef) : (realifyMatrix A).PosSemidef := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, realifyMatrix_mul, realifyMatrix_conjTranspose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (realifyMatrix C)

/-- Realifying a complex PSD factorization of size `q` yields a real symmetric PSD factorization
of size `2 * q`. -/
theorem HasPsdFactorization.hasRealPsdFactorization_two_mul {M : Matrix m n ℝ} {q : ℕ}
    (h : HasPsdFactorization M q) : HasRealPsdFactorization M (2 * q) := by
  obtain ⟨E, F, hE, hF, hEF⟩ := h
  let e : Fin (2 * q) ≃ Fin q ⊕ Fin q :=
    (finCongr (two_mul q)).trans finSumFinEquiv.symm
  refine ⟨{
    left := fun i => ((2 : ℝ)⁻¹ • realifyMatrix (E i)).submatrix e e
    right := fun j => (realifyMatrix (F j)).submatrix e e
    left_posSemidef := fun i =>
      ((posSemidef_realifyMatrix (hE i)).smul (by norm_num)).submatrix _
    right_posSemidef := fun j => (posSemidef_realifyMatrix (hF j)).submatrix _
    trace_mul_eq := fun i j => by
      rw [Matrix.submatrix_mul_equiv,
        show ∀ X : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ,
          (X.submatrix e e).trace = X.trace from fun _ => Fintype.sum_equiv e _ _ fun _ => rfl,
        Matrix.smul_mul, Matrix.trace_smul, ← realifyMatrix_mul, trace_realifyMatrix, hEF i j,
        Complex.ofReal_re, smul_eq_mul]
      ring }⟩

/-- **Real PSD rank is at most twice complex PSD rank**: `realPsdRank M ≤ 2 * psdRank M`. -/
theorem realPsdRank_le_two_mul_psdRank {M : Matrix m n ℝ} : realPsdRank M ≤ 2 * psdRank M := by
  by_cases htop : psdRank M = ⊤
  · rw [htop]
    have h2top : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
    rw [h2top]
    exact le_top
  · obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hq, show (2 : ℕ∞) * (q : ℕ∞) = ((2 * q : ℕ) : ℕ∞) by norm_cast]
    exact (psdRank_le_iff.mp hq.symm.le).hasRealPsdFactorization_two_mul.realPsdRank_le

/-! ### 5. Symmetric-dimension rank bound and rank-at-most-2 collapse -/

private theorem card_upperTriangle (r : ℕ) :
    Fintype.card {p : Fin r × Fin r // p.1 ≤ p.2} = r * (r + 1) / 2 := by
  let e : {p : Fin r × Fin r // p.1 ≤ p.2} ≃ Σ b : Fin r, Fin (b.val + 1) :=
    { toFun := fun p => ⟨p.val.2, ⟨p.val.1.val, Nat.lt_succ_of_le p.property⟩⟩
      invFun := fun q => ⟨(⟨q.2.val, lt_of_lt_of_le q.2.isLt q.1.isLt⟩, q.1),
        Nat.le_of_lt_succ q.2.isLt⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) r, ← add_zero (∑ i ∈ Finset.range r, (i + 1)),
    ← Finset.sum_range_succ' (fun k => k) r, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- **Symmetric-dimension rank bound** [GouveiaParriloThomas2013, Proposition 4.7, p. 14]: a real
PSD factorization of size `r` factors `M` through the `r(r + 1) / 2`-dimensional space of `r × r`
real symmetric matrices, so `2 * M.rank ≤ r * (r + 1)` (equivalently `M.rank ≤ r * (r + 1) / 2`). -/
theorem RealPsdFactorization.rank_le_choose {M : Matrix m n ℝ} {r : ℕ}
    (F : RealPsdFactorization M r) : M.rank ≤ r * (r + 1) / 2 := by
  let idx := {p : Fin r × Fin r // p.1 ≤ p.2}
  let T : Matrix m idx ℝ := Matrix.of fun i p => F.left i p.val.1 p.val.2
  let U : Matrix idx n ℝ := Matrix.of fun p j =>
    (if p.val.1 = p.val.2 then (1 : ℝ) else 2) * F.right j p.val.1 p.val.2
  have hTU : T * U = M := by
    ext i j
    rw [← F.trace_mul_eq i j, Matrix.trace, Matrix.mul_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply, T, U, Matrix.of_apply]
    have hL (a b : Fin r) : F.left i b a = F.left i a b := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        (congrFun (congrFun (F.left_posSemidef i).isHermitian.eq b) a).symm
    have hR (a b : Fin r) : F.right j b a = F.right j a b := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        (congrFun (congrFun (F.right_posSemidef j).isHermitian.eq b) a).symm
    have hsub : (∑ p : idx, F.left i p.val.1 p.val.2 *
        ((if p.val.1 = p.val.2 then (1 : ℝ) else 2) * F.right j p.val.1 p.val.2)) =
        ∑ p : Fin r × Fin r, if p.1 ≤ p.2 then F.left i p.1 p.2 *
          ((if p.1 = p.2 then (1 : ℝ) else 2) * F.right j p.1 p.2) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2)
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun p => F.left i p.1 p.2 *
          ((if p.1 = p.2 then (1 : ℝ) else 2) * F.right j p.1 p.2))).symm
    rw [hsub, Fintype.sum_prod_type]
    have h2eq :
        (∑ a : Fin r, ∑ b : Fin r, if a ≤ b then F.left i a b *
            ((if a = b then (1 : ℝ) else 2) * F.right j a b) else 0) +
        (∑ a : Fin r, ∑ b : Fin r, if b ≤ a then F.left i b a *
            ((if b = a then (1 : ℝ) else 2) * F.right j b a) else 0) =
        (∑ a : Fin r, ∑ b : Fin r, F.left i a b * F.right j b a) +
        (∑ a : Fin r, ∑ b : Fin r, F.left i b a * F.right j a b) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp only [hab.le, hab.ne, not_le_of_gt hab, ↓reduceIte, hL a b, hR a b]
        ring
      · simp only [le_refl, ↓reduceIte, one_mul]
      · simp only [hba.le, hba.ne, not_le_of_gt hba, ↓reduceIte, hL b a, hR b a]
        ring
    rw [Finset.sum_comm (f := fun a b => if b ≤ a then F.left i b a *
        ((if b = a then (1 : ℝ) else 2) * F.right j b a) else 0),
      Finset.sum_comm (f := fun a b => F.left i b a * F.right j a b)] at h2eq
    linarith
  exact hTU ▸ (rank_mul_le_card T U).trans_eq (card_upperTriangle r)

/-- **Symmetric-dimension rank bound in `ℕ∞`** [GouveiaParriloThomas2013, Proposition 4.7,
p. 14]: `2 * M.rank ≤ realPsdRank M * (realPsdRank M + 1)`. -/
theorem two_mul_rank_le_realPsdRank_mul_succ {M : Matrix m n ℝ} :
    2 * (M.rank : ℕ∞) ≤ realPsdRank M * (realPsdRank M + 1) := by
  by_cases htop : realPsdRank M = ⊤
  · rw [htop, top_add]
    have : (⊤ : ℕ∞) * ⊤ = ⊤ := WithTop.top_mul_top
    rw [this]
    exact le_top
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨F⟩ := realPsdRank_le_iff.mp hr.symm.le
    have h2 : 2 * M.rank ≤ r * (r + 1) := by
      have h := F.rank_le_choose
      omega
    rw [← hr]
    exact_mod_cast h2

/-- **Rank-at-most-2 real PSD collapse**: `realPsdRank M = M.rank` for nonnegative `M` with
`M.rank ≤ 2`. -/
theorem realPsdRank_eq_rank_of_rank_le_two [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hr : M.rank ≤ 2) :
    realPsdRank M = (M.rank : ℕ∞) :=
  le_antisymm
    (realPsdRank_le_nonnegRank.trans (nonnegRank_eq_rank_of_rank_le_two hM hr).le)
    ((psdRank_eq_rank_of_rank_le_two hM hr).symm.le.trans psdRank_le_realPsdRank)

/-! ### 6. Boundary and non-vacuity witnesses -/

/-- Boundary witness: the `1 × 1` zero matrix has real PSD rank `0`. -/
private example : realPsdRank (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 :=
  realPsdRank_zero

/-- Non-vacuity witness: the `1 × 1` identity matrix has real PSD rank `1`. -/
private example : realPsdRank (Matrix.of ![![(1 : ℝ)]]) = 1 := by
  have hnn : ∀ i j : Fin 1, 0 ≤ (Matrix.of ![![(1 : ℝ)]]) i j := by
    intro i j
    fin_cases i
    fin_cases j
    norm_num
  have hle : realPsdRank (Matrix.of ![![(1 : ℝ)]]) ≤ 1 :=
    realPsdRank_le_card_height hnn
  have hne : realPsdRank (Matrix.of ![![(1 : ℝ)]]) ≠ 0 := by
    intro h0
    have hM := realPsdRank_eq_zero_iff.mp h0
    have h10 : (1 : ℝ) = 0 := by
      simpa only [Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero] using
        congrFun (congrFun hM 0) 0
    norm_num at h10
  have hge : (1 : ℕ∞) ≤ realPsdRank (Matrix.of ![![(1 : ℝ)]]) := by
    cases hr : realPsdRank (Matrix.of ![![(1 : ℝ)]]) with
    | top => exact le_top
    | coe k =>
      cases k with
      | zero => exact absurd hr hne
      | succ n => exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le n))
  exact le_antisymm hle hge

/-- Negative-entry boundary witness: a matrix with a negative entry has real PSD rank `⊤` and
admits no real PSD factorization of any size. -/
private example : realPsdRank (Matrix.of ![![(-1 : ℝ)]]) = ⊤ := by
  by_contra hne
  have h0 := realPsdRank_ne_top_iff.mp hne 0 0
  simp only [Matrix.of_apply, Matrix.cons_val_zero] at h0
  linarith

/-- Non-degenerate PSD-rank-2 witness [GouveiaParriloThomas2013, Example 4.9, p. 14]: the `3 × 3`
squared-difference matrix `M i j = (i - j) ^ 2` has real rank `3` and exact real PSD rank `2`. -/
private example :
    realPsdRank (Matrix.of fun (i j : Fin 3) => ((i : ℝ) - (j : ℝ)) ^ 2) = 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ((i : ℝ) - (j : ℝ)) ^ 2
  have hle : realPsdRank M ≤ 2 := by
    let u : Fin 3 → Fin 2 → ℝ := fun i => ![(i : ℝ), -1]
    let v : Fin 3 → Fin 2 → ℝ := fun j => ![1, (j : ℝ)]
    refine (RealPsdFactorization.ofInnerSq u v fun i j => ?_).realPsdRank_le
    simp only [M, Matrix.of_apply, dotProduct, Fin.sum_univ_two, u, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hrank : M.rank = 3 := by
    have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp <|
      LinearMap.ker_eq_bot'.mpr fun x hx => by
        have hrow (i : Fin 3) : ∑ j : Fin 3, ((i : ℝ) - (j : ℝ)) ^ 2 * x j = 0 := by
          simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
            Matrix.of_apply, Pi.zero_apply] using congrFun hx i
        have h0 := hrow 0
        have h1 := hrow 1
        have h2 := hrow 2
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
        norm_num at h0 h1 h2
        ext j
        fin_cases j
        · exact (by linarith : x 0 = 0)
        · exact (by linarith : x 1 = 0)
        · exact (by linarith : x 2 = 0)
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have hge : (2 : ℕ∞) ≤ realPsdRank M := by
    have hbd : 2 * (3 : ℕ∞) ≤ realPsdRank M * (realPsdRank M + 1) := by
      simpa only [hrank, Nat.cast_ofNat] using two_mul_rank_le_realPsdRank_mul_succ (M := M)
    cases hr : realPsdRank M with
    | top => exact le_top
    | coe r =>
      rw [hr] at hbd
      have hr' : 6 ≤ r * (r + 1) := by exact_mod_cast hbd
      exact Nat.cast_le.mpr (by nlinarith)
  exact le_antisymm hle hge

end Cslib.ForMathlib.Matrix
