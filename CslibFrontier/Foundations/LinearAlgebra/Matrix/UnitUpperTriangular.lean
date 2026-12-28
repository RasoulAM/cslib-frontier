/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside `LinearAlgebra/Matrix/Block`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
import Mathlib.Tactic.Ring

/-!
# Unit upper triangular matrices and closed-form Neumann inverses

A square matrix `U` over an ordered index type and a ring `R` is *unit upper triangular*
(`Cslib.ForMathlib.Matrix.IsUnitUpperTriangular`) when `U - 1` is strictly upper triangular
(entries equal `1` on the diagonal and `0` strictly below). Because `1 - U` is nilpotent of index
at most `m` on `Fin m`, `U` admits the explicit closed-form Neumann-series inverse
`unitUpperInv U = ∑ k ∈ Finset.range m, (1 - U) ^ k` over every ring `R` (not necessarily
commutative).

This file also provides the strictly upper-triangular index type `StrictUpperIdx m` (cardinality
`m * (m - 1) / 2`), coordinate parameterizations (`unitUpperMatrix`, `unitUpperParams`), the
bijective left and right multiplication actions (`unitUpperMulLeftEquiv`,
`unitUpperMulRightEquiv`), and the additive subgroup of row-0 unit upper-triangular matrices
(`row0UnitUpper`).

## Main definitions

* `Cslib.ForMathlib.Matrix.StrictUpperIdx`: index pairs `(row, col)` with `row < col` in `Fin m`.
* `Cslib.ForMathlib.Matrix.IsUnitUpperTriangular`: unit upper-triangular predicate
  `(U - 1).IsStrictUpperTriangular`.
* `Cslib.ForMathlib.Matrix.unitUpperInv`: closed-form Neumann-series inverse on `Fin m` over any
  ring `R`.
* `Cslib.ForMathlib.Matrix.unitUpperMatrix`, `Cslib.ForMathlib.Matrix.unitUpperParams`:
  bijection between strictly upper-triangular parameter tuples and unit upper-triangular matrices.
* `Cslib.ForMathlib.Matrix.unitUpperMulRightEquiv`, `Cslib.ForMathlib.Matrix.unitUpperMulLeftEquiv`:
  bijective right and left multiplication actions on strictly upper-triangular parameter tuples.
* `Cslib.ForMathlib.Matrix.row0UnitUpper`: row-0 unit upper-triangular matrix subgroup.

## Main results

* `Cslib.ForMathlib.Matrix.card_strictUpperIdx`:
  `Fintype.card (StrictUpperIdx m) = m * (m - 1) / 2`.
* `Cslib.ForMathlib.Matrix.mul_unitUpperInv`, `Cslib.ForMathlib.Matrix.unitUpperInv_mul`,
  `Cslib.ForMathlib.Matrix.isUnitUpperTriangular_unitUpperInv`: two-sided Neumann inverse laws and
  closure over any ring `R`.
* `Cslib.ForMathlib.Matrix.row0UnitUpper_mul`:
  `row0UnitUpper v * row0UnitUpper w = row0UnitUpper (v + w)`.

## References

* Builds on `Matrix.IsStrictUpperTriangular` (Christian Reitwiessner) in
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Cslib.ForMathlib.Matrix

universe u

/-! ### Strictly upper-triangular index pairs -/

/-- Index type of strictly upper-triangular matrix entries `(row, col)` with `row < col`
in `Fin m`. -/
@[ext]
structure StrictUpperIdx (m : ℕ) : Type where
  /-- Row index. -/
  row : Fin m
  /-- Column index. -/
  col : Fin m
  /-- Strict upper-triangularity witness `row < col`. -/
  lt : row < col
  deriving DecidableEq

instance instFintypeStrictUpperIdx (m : ℕ) : Fintype (StrictUpperIdx m) :=
  Fintype.ofEquiv {p : Fin m × Fin m // p.1 < p.2}
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.row, p.col), p.lt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The number of strictly upper-triangular entries in an `m x m` matrix is `m * (m - 1) / 2`. -/
theorem card_strictUpperIdx (m : ℕ) : Fintype.card (StrictUpperIdx m) = m * (m - 1) / 2 := by
  induction m with
  | zero =>
    have : IsEmpty (StrictUpperIdx 0) := ⟨fun p => p.row.elim0⟩
    simp
  | succ k ih =>
    let e : StrictUpperIdx (k + 1) ≃ StrictUpperIdx k ⊕ Fin k :=
      { toFun := fun p =>
          if hj : p.col.val < k then
            Sum.inl ⟨⟨p.row.val, lt_trans p.lt hj⟩, ⟨p.col.val, hj⟩, p.lt⟩
          else
            Sum.inr ⟨p.row.val, Nat.lt_of_lt_of_le p.lt (Nat.le_of_lt_succ p.col.isLt)⟩
        invFun := fun s =>
          match s with
          | Sum.inl p => ⟨p.row.castSucc, p.col.castSucc, p.lt⟩
          | Sum.inr i => ⟨i.castSucc, Fin.last k, i.isLt⟩
        left_inv := fun p => by
          by_cases hj : p.col.val < k
          · simp [hj]
          · have hjk : p.col = Fin.last k := by
              have hlt := p.col.isLt
              exact Fin.ext (by simp only [Fin.val_last]; omega)
            rcases p with ⟨r, c, hlt⟩
            dsimp only at hj hjk
            subst hjk
            simp
        right_inv := fun s => by
          rcases s with p | i
          · simp [p.col.isLt]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.add_sub_cancel]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ t => simp; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide)]

/-! ### Unit upper-triangular matrices and closed-form Neumann inverses -/

variable {R : Type u}

/-- A square matrix `U` over an ordered index type is *unit upper triangular* when `U - 1` is
strictly upper triangular (entries equal `1` on the diagonal and `0` strictly below). -/
@[expose] def IsUnitUpperTriangular {V : Type*} [LT V] [DecidableEq V] [Ring R]
    (U : _root_.Matrix V V R) : Prop :=
  (U - 1).IsStrictUpperTriangular

/-- Diagonal entries of a unit upper-triangular matrix equal `1`. -/
theorem IsUnitUpperTriangular.apply_diag {V : Type*} [Preorder V] [DecidableEq V] [Ring R]
    {U : _root_.Matrix V V R} (hU : IsUnitUpperTriangular U) (i : V) : U i i = 1 := by
  have h := hU (lt_irrefl i)
  simp only [_root_.Matrix.sub_apply, _root_.Matrix.one_apply_eq, sub_eq_zero] at h
  exact h

/-- Entries strictly below the diagonal of a unit upper-triangular matrix equal `0`. -/
theorem IsUnitUpperTriangular.apply_of_lt {V : Type*} [Preorder V] [DecidableEq V] [Ring R]
    {U : _root_.Matrix V V R} (hU : IsUnitUpperTriangular U) {i j : V} (hji : j < i) :
    U i j = 0 := by
  have h := hU (lt_asymm hji)
  simp only [_root_.Matrix.sub_apply, _root_.Matrix.one_apply_ne (ne_of_gt hji), sub_zero] at h
  exact h

/-- The identity matrix is unit upper triangular. -/
theorem IsUnitUpperTriangular.one {V : Type*} [LT V] [DecidableEq V] [Ring R] :
    IsUnitUpperTriangular (1 : _root_.Matrix V V R) := fun _ _ _ => by
  simp

/-- Unit upper-triangular matrices are closed under multiplication over any ring `R`. -/
theorem IsUnitUpperTriangular.mul {V : Type*} [Fintype V] [Preorder V] [DecidableEq V] [Ring R]
    {U W : _root_.Matrix V V R} (hU : IsUnitUpperTriangular U) (hW : IsUnitUpperTriangular W) :
    IsUnitUpperTriangular (U * W) := by
  have heq : U * W - 1 = (U - 1) * (W - 1) + (U - 1) + (W - 1) := by
    simp only [_root_.Matrix.sub_mul, _root_.Matrix.mul_sub, _root_.Matrix.one_mul,
      _root_.Matrix.mul_one]
    abel
  unfold IsUnitUpperTriangular
  rw [heq]
  exact ((_root_.Matrix.IsStrictUpperTriangular.mul hU hW).add hU).add hW

/-- Every unit upper-triangular matrix over a commutative ring has determinant `1`. -/
theorem IsUnitUpperTriangular.det {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]
    [CommRing R] {U : _root_.Matrix V V R} (hU : IsUnitUpperTriangular U) : U.det = 1 := by
  have heq : U = 1 + (U - 1) := by abel
  rw [heq]
  exact hU.det_one_add

/-- Closed-form Neumann-series inverse `∑ k ∈ Finset.range m, (1 - U) ^ k` of a unit
upper-triangular `m x m` matrix `U` over any ring `R`. -/
@[expose] def unitUpperInv [Ring R] {m : ℕ} (U : _root_.Matrix (Fin m) (Fin m) R) :
    _root_.Matrix (Fin m) (Fin m) R :=
  ∑ k ∈ Finset.range m, (1 - U) ^ k

private theorem one_sub_isStrictUpper [Ring R] {m : ℕ}
    {U : _root_.Matrix (Fin m) (Fin m) R} (hU : IsUnitUpperTriangular U) :
    (1 - U).IsStrictUpperTriangular := by
  have h : (1 : _root_.Matrix (Fin m) (Fin m) R) - U = -(U - 1) := by abel
  rw [h]
  exact hU.neg

/-- Left inverse law `U * unitUpperInv U = 1` for unit upper-triangular `U` over any ring `R`. -/
@[simp, scoped grind =] theorem mul_unitUpperInv [Ring R] {m : ℕ}
    {U : _root_.Matrix (Fin m) (Fin m) R} (hU : IsUnitUpperTriangular U) :
    U * unitUpperInv U = 1 := by
  set E : _root_.Matrix (Fin m) (Fin m) R := 1 - U
  have hE : E.IsStrictUpperTriangular := one_sub_isStrictUpper hU
  have hUeq : U = 1 - E := by
    dsimp only [E]
    abel
  rw [unitUpperInv, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range m, U * E ^ k = E ^ k - E ^ (k + 1) := fun k _ => by
    rw [hUeq, sub_mul, one_mul, pow_succ']
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k => E ^ k) m,
    pow_zero, strictUpper_pow_eq_zero hE, sub_zero]

/-- Right inverse law `unitUpperInv U * U = 1` for unit upper-triangular `U` over any ring `R`. -/
@[simp, scoped grind =] theorem unitUpperInv_mul [Ring R] {m : ℕ}
    {U : _root_.Matrix (Fin m) (Fin m) R} (hU : IsUnitUpperTriangular U) :
    unitUpperInv U * U = 1 := by
  set E : _root_.Matrix (Fin m) (Fin m) R := 1 - U
  have hE : E.IsStrictUpperTriangular := one_sub_isStrictUpper hU
  have hUeq : U = 1 - E := by
    dsimp only [E]
    abel
  rw [unitUpperInv, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range m, E ^ k * U = E ^ k - E ^ (k + 1) := fun k _ => by
    rw [hUeq, mul_sub, mul_one, pow_succ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k => E ^ k) m,
    pow_zero, strictUpper_pow_eq_zero hE, sub_zero]

/-- The Neumann inverse of a unit upper-triangular matrix over any ring `R` is unit upper
triangular. -/
theorem isUnitUpperTriangular_unitUpperInv [Ring R] {m : ℕ}
    {U : _root_.Matrix (Fin m) (Fin m) R} (hU : IsUnitUpperTriangular U) :
    IsUnitUpperTriangular (unitUpperInv U) := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ t =>
    set E : _root_.Matrix (Fin (t + 1)) (Fin (t + 1)) R := 1 - U
    have hE : E.IsStrictUpperTriangular := one_sub_isStrictUpper hU
    have hsub : unitUpperInv U - 1 = ∑ k ∈ Finset.range t, E ^ (k + 1) := by
      rw [unitUpperInv, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    unfold IsUnitUpperTriangular
    rw [hsub]
    intro i j hij
    rw [_root_.Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => isStrictUpperTriangular_pow_succ hE k hij

/-! ### Parameterization and multiplication actions -/

/-- Build an `m x m` unit upper-triangular matrix from its strictly upper-triangular entries. -/
@[expose] def unitUpperMatrix [Zero R] [One R] {m : ℕ} (r : StrictUpperIdx m → R) :
    _root_.Matrix (Fin m) (Fin m) R :=
  fun i j => if i = j then 1 else if h : i < j then r ⟨i, j, h⟩ else 0

/-- Diagonal entries of `unitUpperMatrix r` equal `1`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_diag [Zero R] [One R] {m : ℕ}
    (r : StrictUpperIdx m → R) (i : Fin m) : unitUpperMatrix r i i = 1 := by
  simp [unitUpperMatrix]

/-- Strictly upper-triangular entries of `unitUpperMatrix r` equal `r`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_of_lt [Zero R] [One R] {m : ℕ}
    (r : StrictUpperIdx m → R) {i j : Fin m} (h : i < j) :
    unitUpperMatrix r i j = r ⟨i, j, h⟩ := by
  simp [unitUpperMatrix, ne_of_lt h, h]

/-- Entries strictly below the diagonal of `unitUpperMatrix r` equal `0`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_of_gt [Zero R] [One R] {m : ℕ}
    (r : StrictUpperIdx m → R) {i j : Fin m} (h : j < i) :
    unitUpperMatrix r i j = 0 := by
  simp [unitUpperMatrix, ne_of_gt h, not_lt.mpr (le_of_lt h)]

/-- Every `unitUpperMatrix r` is unit upper triangular. -/
theorem isUnitUpperTriangular_unitUpperMatrix [Ring R] {m : ℕ} (r : StrictUpperIdx m → R) :
    IsUnitUpperTriangular (unitUpperMatrix r) := fun i j hij => by
  by_cases heq : i = j
  · subst heq
    simp [unitUpperMatrix]
  · simp [unitUpperMatrix, heq, hij]

/-- Every `unitUpperMatrix r` over a commutative ring has determinant `1`. -/
@[simp, scoped grind =] theorem det_unitUpperMatrix [CommRing R] {m : ℕ}
    (r : StrictUpperIdx m → R) : (unitUpperMatrix r).det = 1 :=
  (isUnitUpperTriangular_unitUpperMatrix r).det

/-- Extract the strictly upper-triangular parameters of an `m x m` matrix. -/
@[expose] def unitUpperParams {m : ℕ} (U : _root_.Matrix (Fin m) (Fin m) R) :
    StrictUpperIdx m → R :=
  fun p => U p.row p.col

/-- Extracting parameters from `unitUpperMatrix r` recovers `r`. -/
@[simp, scoped grind =] theorem unitUpperParams_unitUpperMatrix [Zero R] [One R] {m : ℕ}
    (r : StrictUpperIdx m → R) : unitUpperParams (unitUpperMatrix r) = r := by
  funext ⟨i, j, h⟩
  simp [unitUpperParams, unitUpperMatrix_of_lt r h]

/-- Rebuilding a unit upper-triangular matrix from its extracted parameters recovers `U`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_unitUpperParams [Ring R] {m : ℕ}
    {U : _root_.Matrix (Fin m) (Fin m) R} (hU : IsUnitUpperTriangular U) :
    unitUpperMatrix (unitUpperParams U) = U := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [unitUpperParams, hij]
  · simp [hU.apply_diag i]
  · simp [hU.apply_of_lt hji, hji]

/-- Right multiplication by a fixed unit upper-triangular matrix `A` acts bijectively on
strictly upper-triangular parameter tuples over any ring `R`. -/
@[expose] def unitUpperMulRightEquiv [Ring R] {m : ℕ}
    (A : _root_.Matrix (Fin m) (Fin m) R) (hA : IsUnitUpperTriangular A) :
    (StrictUpperIdx m → R) ≃ (StrictUpperIdx m → R) where
  toFun r := unitUpperParams (unitUpperMatrix r * A)
  invFun r := unitUpperParams (unitUpperMatrix r * unitUpperInv A)
  left_inv r := by
    dsimp only
    rw [unitUpperMatrix_unitUpperParams ((isUnitUpperTriangular_unitUpperMatrix r).mul hA),
      _root_.Matrix.mul_assoc, mul_unitUpperInv hA, _root_.Matrix.mul_one,
      unitUpperParams_unitUpperMatrix]
  right_inv r := by
    dsimp only
    rw [unitUpperMatrix_unitUpperParams
        ((isUnitUpperTriangular_unitUpperMatrix r).mul (isUnitUpperTriangular_unitUpperInv hA)),
      _root_.Matrix.mul_assoc, unitUpperInv_mul hA, _root_.Matrix.mul_one,
      unitUpperParams_unitUpperMatrix]

/-- Left multiplication by a fixed unit upper-triangular matrix `A` acts bijectively on
strictly upper-triangular parameter tuples over any ring `R`. -/
@[expose] def unitUpperMulLeftEquiv [Ring R] {m : ℕ}
    (A : _root_.Matrix (Fin m) (Fin m) R) (hA : IsUnitUpperTriangular A) :
    (StrictUpperIdx m → R) ≃ (StrictUpperIdx m → R) where
  toFun r := unitUpperParams (A * unitUpperMatrix r)
  invFun r := unitUpperParams (unitUpperInv A * unitUpperMatrix r)
  left_inv r := by
    dsimp only
    rw [unitUpperMatrix_unitUpperParams (hA.mul (isUnitUpperTriangular_unitUpperMatrix r)),
      ← _root_.Matrix.mul_assoc, unitUpperInv_mul hA, _root_.Matrix.one_mul,
      unitUpperParams_unitUpperMatrix]
  right_inv r := by
    dsimp only
    rw [unitUpperMatrix_unitUpperParams
        ((isUnitUpperTriangular_unitUpperInv hA).mul (isUnitUpperTriangular_unitUpperMatrix r)),
      ← _root_.Matrix.mul_assoc, mul_unitUpperInv hA, _root_.Matrix.one_mul,
      unitUpperParams_unitUpperMatrix]

/-- Applying `unitUpperMatrix` to `unitUpperMulRightEquiv A hA r` yields `unitUpperMatrix r * A`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_unitUpperMulRightEquiv [Ring R] {m : ℕ}
    {A : _root_.Matrix (Fin m) (Fin m) R} (hA : IsUnitUpperTriangular A)
    (r : StrictUpperIdx m → R) :
    unitUpperMatrix (unitUpperMulRightEquiv A hA r) = unitUpperMatrix r * A :=
  unitUpperMatrix_unitUpperParams ((isUnitUpperTriangular_unitUpperMatrix r).mul hA)

/-- Applying `unitUpperMatrix` to `unitUpperMulLeftEquiv A hA r` yields `A * unitUpperMatrix r`. -/
@[simp, scoped grind =] theorem unitUpperMatrix_unitUpperMulLeftEquiv [Ring R] {m : ℕ}
    {A : _root_.Matrix (Fin m) (Fin m) R} (hA : IsUnitUpperTriangular A)
    (r : StrictUpperIdx m → R) :
    unitUpperMatrix (unitUpperMulLeftEquiv A hA r) = A * unitUpperMatrix r :=
  unitUpperMatrix_unitUpperParams (hA.mul (isUnitUpperTriangular_unitUpperMatrix r))

/-! ### Row-0 unit upper-triangular subgroup -/

/-- Row-0 unit upper-triangular `(k + 1) x (k + 1)` matrix with `1` on the diagonal, `v` in
row `0` columns `1 .. k`, and `0` elsewhere. -/
@[expose] def row0UnitUpper [Zero R] [One R] {k : ℕ} (v : Fin k → R) :
    _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  fun i j => if i = j then 1 else if i = 0 then Fin.cases 0 v j else 0

/-- Every `row0UnitUpper v` is unit upper triangular. -/
theorem isUnitUpperTriangular_row0UnitUpper [Ring R] {k : ℕ} (v : Fin k → R) :
    IsUnitUpperTriangular (row0UnitUpper v) := fun i j hij => by
  by_cases heq : i = j
  · subst heq
    simp [row0UnitUpper]
  · have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact hij (lt_of_le_of_ne (Fin.zero_le j) heq)
    simp [row0UnitUpper, heq, hi0]

/-- Every `row0UnitUpper v` over a commutative ring has determinant `1`. -/
@[simp, scoped grind =] theorem det_row0UnitUpper [CommRing R] {k : ℕ} (v : Fin k → R) :
    (row0UnitUpper v).det = 1 :=
  (isUnitUpperTriangular_row0UnitUpper v).det

/-- Row-0 unit upper-triangular matrices form a subgroup isomorphic to `(Fin k → R, +)`. -/
@[simp, scoped grind =] theorem row0UnitUpper_mul [Semiring R] {k : ℕ} (v w : Fin k → R) :
    row0UnitUpper v * row0UnitUpper w = row0UnitUpper (v + w) := by
  ext i j
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [row0UnitUpper]
    · simp only [row0UnitUpper, ↓reduceIte, one_mul,
        Ne.symm (Fin.succ_ne_zero _), Fin.cases_succ, Fin.succ_inj, Pi.add_apply]
      rw [Finset.sum_eq_single j']
      · simp [add_comm]
      · intro t _ ht
        simp [ht]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [row0UnitUpper]
    · simp only [row0UnitUpper, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add,
        Fin.succ_inj]
      rw [Finset.sum_eq_single i']
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- Row `0` of `row0UnitUpper v * M` adds the `v`-weighted linear combination of rows `1 .. k`
to row `0` of `M`. -/
theorem row0UnitUpper_mul_apply_zero [Semiring R] {k : ℕ} (v : Fin k → R)
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R) (j : Fin (k + 1)) :
    (row0UnitUpper v * M) 0 j = M 0 j + ∑ t : Fin k, v t * M t.succ j := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]
  simp [row0UnitUpper, Ne.symm (Fin.succ_ne_zero _)]

/-- Rows `1 .. k` of `row0UnitUpper v * M` agree with those of `M`. -/
theorem row0UnitUpper_mul_apply_succ [Semiring R] {k : ℕ} (v : Fin k → R)
    (M : _root_.Matrix (Fin (k + 1)) (Fin (k + 1)) R) (i : Fin k) (j : Fin (k + 1)) :
    (row0UnitUpper v * M) i.succ j = M i.succ j := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]
  simp [row0UnitUpper]

end Cslib.ForMathlib.Matrix
