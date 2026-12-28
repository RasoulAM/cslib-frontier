/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roth's triangular array of nonsingular minors

Reciprocals of entries of the form `1 - x * y` are scaled Cauchy entries,
with the `y = 0` column interpreted as infinity. Applying this identity to
powers of a primitive element gives the nonsingular square submatrices of
Roth's triangular array.

* `Cslib.ForMathlib.Matrix.det_invOneSubMul_ne_zero`
* `Cslib.ForMathlib.Matrix.det_rothTriangularArray_ne_zero`

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.10, p. 169][Roth2006]
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

variable {F : Type*} [Field F]

private theorem inv_one_sub_mul_eq (x y : F) (hy : y ≠ 0) :
    (1 - x * y)⁻¹ = y⁻¹ * (y⁻¹ - x)⁻¹ := by
  have h : y⁻¹ - x = (1 - x * y) / y := by
    rw [sub_div, one_div, mul_div_cancel_right₀ _ hy]
  rw [h, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]

/-- A square reciprocal matrix `Aᵢⱼ = 1/(1-xᵢyⱼ)` is nonsingular when
the row and column parameters are separately distinct and no denominator
vanishes. A zero column parameter supplies the infinity column. -/
theorem det_invOneSubMul_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {x y : m → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i * y j ≠ 1) :
    (Matrix.of fun i j => (1 - x i * y j)⁻¹).det ≠ 0 := by
  classical
  let A : Matrix m m F := Matrix.of fun i j => (1 - x i * y j)⁻¹
  have hInv (i j : m) (hj : y j ≠ 0) : x i ≠ (y j)⁻¹ := fun h =>
    hxy i j (by rw [h, inv_mul_cancel₀ hj])
  by_cases h : ∃ j, y j = 0
  · obtain ⟨j₀, hj₀⟩ := h
    let e := Equiv.optionSubtypeNe j₀
    let v (j : {j // j ≠ j₀}) := (y j)⁻¹
    have hv (j : {j // j ≠ j₀}) : y j ≠ 0 :=
      fun hj => j.property (hy (hj.trans hj₀.symm))
    let t (j : Option {j // j ≠ j₀}) : F := j.elim 1 v
    have ht : ∀ j, t j ≠ 0 := Option.rec one_ne_zero (fun j => inv_ne_zero (hv j))
    have hReg := (isTotallyRegular_cauchyWithInfinityRow
      (fun i j he => Subtype.ext (hy (inv_injective he))) (hx.comp e.injective)
      (fun j i => (hInv (e i) j (hv j)).symm)).transpose
    have hScaled := IsTotallyRegular.row_column_scale hReg (a := fun _ => 1) (b := t)
      (fun _ => one_ne_zero) ht
    have hEq : A.submatrix e e =
        Matrix.of (fun i j => 1 * (t j * (cauchyWithInfinityRow v (x ∘ e)).transpose i j)) := by
      ext i j
      cases j with
      | none =>
        simp only [A, Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.optionSubtypeNe_none,
          hj₀, mul_zero, sub_zero, inv_one, t, Option.elim_none, Matrix.transpose_apply,
          cauchyWithInfinityRow_apply_none, mul_one]
      | some j =>
        simp only [A, Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.optionSubtypeNe_some,
          t, Option.elim_some, Matrix.transpose_apply, cauchyWithInfinityRow_apply_some,
          Matrix.cauchy_apply, Function.comp_apply, one_mul, v]
        exact inv_one_sub_mul_eq _ _ (hv j)
    change A.det ≠ 0
    rw [← Matrix.det_submatrix_equiv_self e A, hEq]
    simpa only [Matrix.submatrix_id_id] using
      (isTotallyRegular_iff_fintype _).mp hScaled _ id id
        Function.injective_id Function.injective_id
  · have hy0 (j : m) : y j ≠ 0 := fun hj => h ⟨j, hj⟩
    let v (j : m) := (y j)⁻¹
    have hReg := isTotallyRegular_scaled_cauchy (x := x) (y := v)
      hx (fun _ _ hij => hy (inv_injective hij)) (fun i j => hInv i j (hy0 j))
      (s := 1) (t := v) (fun _ => one_ne_zero) (fun j => inv_ne_zero (hy0 j))
    have hEq : A = scaledCauchy x v 1 v := by
      ext i j
      simp only [A, Matrix.of_apply, scaledCauchy_apply, Pi.one_apply, one_mul, div_eq_mul_inv, v]
      exact inv_one_sub_mul_eq _ _ (hy0 j)
    change A.det ≠ 0
    rw [hEq]
    simpa only [Matrix.submatrix_id_id] using
      (isTotallyRegular_iff_fintype _).mp hReg m id id Function.injective_id Function.injective_id

/-- Roth's triangular array. A square submatrix can use only cells with
`i + j ≤ n`. The first row and column are indexed by zero. -/
def rothTriangularArray {n : ℕ} (γ : F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = 0 ∨ j = 0 then 1 else (1 - γ ^ ((i : ℕ) + j - 1))⁻¹

/-- Every square submatrix lying inside the triangular array is nonsingular
[Roth2006], Problem 5.10. Taking `n = q - 1` gives the finite-field formulation. -/
theorem det_rothTriangularArray_ne_zero {n k : ℕ} {γ : F}
    (hγ : IsPrimitiveRoot γ n) (e f : Fin k ↪ Fin (n + 1))
    (htri : ∀ i j, (e i : ℕ) + (f j : ℕ) ≤ n) :
    ((rothTriangularArray γ).submatrix e f).det ≠ 0 := by
  classical
  have hγ0 (i : Fin (n + 1)) (hi : i ≠ 0) : γ ≠ 0 := fun hz => by
    have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hn : 0 < n := by omega
    have h := hγ.pow_eq_one
    rw [hz, zero_pow hn.ne'] at h
    exact zero_ne_one h
  let x (i : Fin (n + 1)) := if i = 0 then 0 else γ ^ ((i : ℕ) - 1)
  let y (j : Fin (n + 1)) := if j = 0 then 0 else γ ^ (j : ℕ)
  have hbound (i : Fin (n + 1)) (hi : i ≠ 0) : (i : ℕ) - 1 < n := by
    have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    omega
  have hInjective {z : Fin (n + 1) → F} (hz : ∀ i ≠ 0, z i ≠ 0) (hz0 : z 0 = 0)
      (hpos : ∀ i j, i ≠ 0 → j ≠ 0 → z i = z j → i = j) : Function.Injective z := by
    intro i j he
    by_cases hi : i = 0
    · subst i
      by_contra hj
      exact hz j (Ne.symm hj) (he.symm.trans hz0)
    · by_cases hj : j = 0
      · subst j
        exact (hz i hi (he.trans hz0)).elim
      · exact hpos i j hi hj he
  have hx : Function.Injective x := by
    refine hInjective (z := x) ?_ ?_ ?_
    · intro i hi
      simpa only [x, ite_eq_right hi] using pow_ne_zero _ (hγ0 i hi)
    · simp only [x, ite_true]
    · intro i j hi hj he
      simp only [x, ite_eq_right hi, ite_eq_right hj] at he
      have hc := hγ.pow_inj (hbound i hi) (hbound j hj) he
      have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      exact Fin.ext (by omega)
  have hy : Function.Injective y := by
    refine hInjective (z := y) ?_ ?_ ?_
    · intro i hi
      simpa only [y, ite_eq_right hi] using pow_ne_zero _ (hγ0 i hi)
    · simp only [y, ite_true]
    · intro i j hi hj he
      simp only [y, ite_eq_right hi, ite_eq_right hj] at he
      have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      have hp (l : Fin (n + 1)) (hl : 1 ≤ l.val) :
          γ ^ (l : ℕ) = γ ^ ((l : ℕ) - 1) * γ := by
        rw [← pow_succ, Nat.sub_add_cancel hl]
      rw [hp i (by omega), hp j (by omega)] at he
      have hc := hγ.pow_inj (hbound i hi) (hbound j hj) (mul_right_cancel₀ (hγ0 i hi) he)
      exact Fin.ext (by omega)
  have hxy (i j : Fin k) : x (e i) * y (f j) ≠ 1 := by
    by_cases hi : e i = 0
    · simpa only [x, hi, ite_true, zero_mul] using (zero_ne_one : (0 : F) ≠ 1)
    by_cases hj : f j = 0
    · simpa only [y, hj, ite_true, mul_zero] using (zero_ne_one : (0 : F) ≠ 1)
    simp only [x, y, ite_eq_right hi, ite_eq_right hj, ← pow_add]
    intro he
    have hp := hγ.dvd_of_pow_eq_one _ he
    have hi' : (e i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hj' : (f j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    have h := Nat.le_of_dvd (by omega : 0 < (e i : ℕ) - 1 + (f j : ℕ)) hp
    have := htri i j
    omega
  have heq : (rothTriangularArray γ).submatrix e f =
      Matrix.of (fun i j => (1 - x (e i) * y (f j))⁻¹) := by
    ext i j
    by_cases hi : e i = 0
    · simp only [rothTriangularArray, Matrix.submatrix_apply, Matrix.of_apply, hi, true_or,
        ite_true, x, zero_mul, sub_zero, inv_one]
    by_cases hj : f j = 0
    · simp only [rothTriangularArray, Matrix.submatrix_apply, Matrix.of_apply, hj, or_true,
        ite_true, y, mul_zero, sub_zero, inv_one]
    have hi' : (e i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp only [rothTriangularArray, Matrix.submatrix_apply, Matrix.of_apply, hi, hj,
      false_or, ite_false, x, y, ← pow_add, show (e i : ℕ) + f j - 1 =
        (e i : ℕ) - 1 + f j by omega]
  rw [heq]
  exact det_invOneSubMul_ne_zero (hx.comp e.injective) (hy.comp f.injective) hxy

end Cslib.ForMathlib.Matrix
