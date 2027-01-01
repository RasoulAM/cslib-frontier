/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement

/-!
# Leading principal minors

Eliminating a nonzero first pivot reduces each larger leading determinant
to the corresponding leading determinant of the Schur complement.
-/

public section

namespace Cslib.LinearAlgebra.GershgorinAndMMatrix

universe u

/-- Leading `(k.val + 1) × (k.val + 1)` Sylvester principal minor determinant of `M`. -/
@[expose] def sylvesterLeadingMinor {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  (M.submatrix
    (fun r : Fin (k.val + 1) =>
      ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
    (fun c : Fin (k.val + 1) =>
      ⟨c.val, Nat.lt_of_lt_of_le c.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)).det

/-- The leading `(k.val + 1) × (k.val + 1)` Sylvester minor equals the determinant of the principal
submatrix indexed by `Finset.Iic k`. -/
theorem sylvesterLeadingMinor_eq_subtype_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    sylvesterLeadingMinor M k =
      (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val)).det :=
  Matrix.det_submatrix_equiv_self
    { toFun := fun r =>
        ⟨⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩,
          Finset.mem_Iic.mpr (Nat.le_of_lt_succ r.is_lt)⟩
      invFun := fun x =>
        ⟨x.val.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp x.property))⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val))

/-- The first leading minor is the pivot itself. -/
theorem sylvesterLeadingMinor_zero {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    sylvesterLeadingMinor A 0 = A 0 0 := by
  change (A.submatrix (fun r : Fin 1 => (⟨r.val, by omega⟩ : Fin (n + 1)))
    (fun c : Fin 1 => (⟨c.val, by omega⟩ : Fin (n + 1)))).det = _
  rw [Matrix.det_fin_one]
  rfl

/-- The leading minors after one elimination step, without a sign assumption. -/
theorem sylvesterLeadingMinor_succ {F : Type u} [Field F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (k : Fin n) (hp : A 0 0 ≠ 0) :
    sylvesterLeadingMinor A k.succ = A 0 0 * sylvesterLeadingMinor
      (Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ) k := by
  let B : Matrix (Fin (k.val + 1 + 1)) (Fin (k.val + 1 + 1)) F :=
    A.submatrix (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val, by omega⟩)
  change B.det = _
  rw [Cslib.ForMathlib.Matrix.det_eq_pivot_mul_schur B hp]
  rfl

end Cslib.LinearAlgebra.GershgorinAndMMatrix
