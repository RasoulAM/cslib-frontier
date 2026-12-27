/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Recognizing generalized Cauchy matrices from inverse entries

Normalize the reciprocal matrix by rescaling its first row and column to ones.
Its three-by-three determinants then give a rank-one formula for the part left
after subtracting the all-ones matrix.

* `Cslib.ForMathlib.Matrix.exists_extendedCauchy_of_reciprocal_minors` gives the
  reconstruction in Problem 5.9(3) when both matrix dimensions are at least two.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.9(3), p. 169][Roth2006]
-/

open Matrix Finset

public section

namespace Cslib.ForMathlib.Matrix

variable {F I J : Type*} [Field F]

private theorem det_scaled_submatrix {m : ℕ} (A : Matrix I J F) (s : I → F) (t : J → F)
    (e : Fin m → I) (f : Fin m → J) :
    ((Matrix.of fun i j => s i * (t j * A i j)).submatrix e f).det =
      (∏ i, s (e i)) * ((∏ j, t (f j)) * (A.submatrix e f).det) := by
  let B : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => t (f j) * A (e i) (f j)
  change (Matrix.of fun i j => s (e i) * B i j).det = _
  rw [Matrix.det_mul_column, show B.det = _ from
    Matrix.det_mul_row (fun j => t (f j)) (A.submatrix e f)]

private theorem det_two_entries_ne_zero {A : Matrix I J F}
    (h : ∀ (e : Fin 2 ↪ I) (f : Fin 2 ↪ J), (A.submatrix e f).det ≠ 0)
    {i l : I} {j m : J} (hi : i ≠ l) (hj : j ≠ m) :
    A i j * A l m - A i m * A l j ≠ 0 := by
  have he : Function.Injective (![i, l] : Fin 2 → I) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hi]
  have hf : Function.Injective (![j, m] : Fin 2 → J) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hj]
  simpa only [Matrix.det_fin_two, Matrix.submatrix_apply, Function.Embedding.coeFn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    h ⟨![i, l], he⟩ ⟨![j, m], hf⟩

private theorem det_three_entries_eq_zero {A : Matrix I J F}
    (h : ∀ (e : Fin 3 ↪ I) (f : Fin 3 ↪ J), (A.submatrix e f).det = 0)
    (e : Fin 3 → I) (f : Fin 3 → J) :
    (A.submatrix e f).det = 0 := by
  by_cases he : Function.Injective e
  · by_cases hf : Function.Injective f
    · exact h ⟨e, he⟩ ⟨f, hf⟩
    · obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hf
      exact Matrix.det_zero_of_column_eq hn (fun l => congrArg (A (e l)) hij)
  · obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp he
    exact Matrix.det_zero_of_row_eq hn (funext fun l => congrArg (fun v => A v (f l)) hij)

/-- If all entries of `A` are nonzero, all order-two minors of its reciprocal
matrix are nonzero, and all order-three minors vanish, then `A` is an
extended Cauchy matrix up to column order [Roth2006], Problem 5.9(3).

Both dimensions are at least two. This supplies the two pivot rows and
columns and avoids the vacuous minor condition for a one-row or one-column
matrix over a field too small to contain the required distinct nodes. -/
theorem exists_extendedCauchy_of_reciprocal_minors {k r : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (r + 2)) F) (hA : ∀ i j, A i j ≠ 0)
    (h₂ : ∀ (e : Fin 2 ↪ Fin (k + 2)) (f : Fin 2 ↪ Fin (r + 2)),
      ((Matrix.of fun i j => (A i j)⁻¹).submatrix e f).det ≠ 0)
    (h₃ : ∀ (e : Fin 3 ↪ Fin (k + 2)) (f : Fin 3 ↪ Fin (r + 2)),
      ((Matrix.of fun i j => (A i j)⁻¹).submatrix e f).det = 0) :
    ∃ (x : Fin (k + 2) → F) (y : {j : Fin (r + 2) // j ≠ 0} → F)
      (s : Fin (k + 2) → F) (t : {j : Fin (r + 2) // j ≠ 0} → F) (tInfinity : F),
      Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x i ≠ y j) ∧
      (∀ i, s i ≠ 0) ∧ (∀ j, t j ≠ 0) ∧ tInfinity ≠ 0 ∧
      A.submatrix id (Equiv.optionSubtypeNe 0) =
        Matrix.of (fun i j => j.elim (tInfinity / s i) (scaledCauchy x y s t i)) := by
  classical
  let B : Matrix (Fin (k + 2)) (Fin (r + 2)) F := Matrix.of fun i j => (A i j)⁻¹
  let a (i : Fin (k + 2)) := (B i 0)⁻¹
  let b (j : Fin (r + 2)) := B 0 0 / B 0 j
  have hB (i j) : B i j ≠ 0 := inv_ne_zero (hA i j)
  have ha (i) : a i ≠ 0 := inv_ne_zero (hB i 0)
  have hb (j) : b j ≠ 0 := div_ne_zero (hB 0 0) (hB 0 j)
  let N : Matrix (Fin (k + 2)) (Fin (r + 2)) F := Matrix.of fun i j => a i * (b j * B i j)
  have hN0 (i j) : N i j ≠ 0 := mul_ne_zero (ha i) (mul_ne_zero (hb j) (hB i j))
  have hRow (j) : N 0 j = 1 := by
    change (B 0 0)⁻¹ * (B 0 0 / B 0 j * B 0 j) = 1
    rw [div_mul_cancel₀ _ (hB _ _), inv_mul_cancel₀ (hB _ _)]
  have hCol (i) : N i 0 = 1 := by
    change (B i 0)⁻¹ * (B 0 0 / B 0 0 * B i 0) = 1
    rw [div_self (hB _ _), one_mul, inv_mul_cancel₀ (hB _ _)]
  have h2 (e : Fin 2 ↪ Fin (k + 2)) (f : Fin 2 ↪ Fin (r + 2)) :
      (N.submatrix e f).det ≠ 0 := by
    change ((Matrix.of fun i j => a i * (b j * B i j)).submatrix e f).det ≠ 0
    rw [det_scaled_submatrix]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha (e i))
      (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => hb (f j)) (h₂ e f))
  have h3 (e : Fin 3 → Fin (k + 2)) (f : Fin 3 → Fin (r + 2)) :
      (N.submatrix e f).det = 0 := by
    change ((Matrix.of fun i j => a i * (b j * B i j)).submatrix e f).det = 0
    rw [det_scaled_submatrix, det_three_entries_eq_zero h₃ e f, mul_zero, mul_zero]
  let u (i : Fin (k + 2)) := N i 1 - 1
  have hu : u 1 ≠ 0 := by
    have h := det_two_entries_ne_zero h2 (show (0 : Fin (k + 2)) ≠ 1 by simp)
      (show (0 : Fin (r + 2)) ≠ 1 by simp)
    simpa only [hRow, hCol, one_mul, mul_one] using h
  let z (j : Fin (r + 2)) := (N 1 j - 1) / u 1
  have hz0 : z 0 = 0 := by simp only [z, hCol, sub_self, zero_div]
  have hFormula (i j) : N i j = 1 + u i * z j := by
    have h := h3 ![0, 1, i] ![0, 1, j]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hRow, hCol, one_mul, mul_one] at h
    dsimp only [u, z]
    have hp : N 1 1 - 1 ≠ 0 := hu
    field_simp [hp]
    linear_combination h
  have hui : Function.Injective u := by
    intro i j he
    by_contra hn
    have h := det_two_entries_ne_zero h2 hn (show (0 : Fin (r + 2)) ≠ 1 by simp)
    simp only [hCol, one_mul, mul_one] at h
    exact h (sub_eq_zero.mpr (sub_left_injective he.symm))
  have hzi : Function.Injective z := by
    intro i j he
    by_contra hn
    have h := det_two_entries_ne_zero h2 (show (0 : Fin (k + 2)) ≠ 1 by simp) hn
    simp only [hRow, one_mul] at h
    have h' := (div_left_inj₀ hu).mp he
    exact h (sub_eq_zero.mpr (sub_left_injective h'.symm))
  have hz (j : {j : Fin (r + 2) // j ≠ 0}) : z j ≠ 0 :=
    fun hn => j.property (hzi (hn.trans hz0.symm))
  let x (i : Fin (k + 2)) := -u i
  let y (j : {j : Fin (r + 2) // j ≠ 0}) := (z j)⁻¹
  have hxy (i) (j : {j : Fin (r + 2) // j ≠ 0}) : x i ≠ y j := by
    intro he
    have huj : u i = -(z j)⁻¹ := by
      change -u i = (z j)⁻¹ at he
      rw [← he, neg_neg]
    exact hN0 i j (by rw [hFormula, huj, neg_mul, inv_mul_cancel₀ (hz j), add_neg_cancel])
  let s (i : Fin (k + 2)) := (a i)⁻¹
  let t (j : {j : Fin (r + 2) // j ≠ 0}) := b j * y j
  have hRec (i j) : A i j = a i * b j / N i j := by
    change A i j = a i * b j / (a i * (b j * (A i j)⁻¹))
    field_simp [ha i, hb j, hA i j]
  refine ⟨x, y, s, t, b 0, fun _ _ h => hui (neg_injective h),
    fun _ _ h => Subtype.ext (hzi (inv_injective h)), hxy,
    fun i => inv_ne_zero (ha i), fun j => mul_ne_zero (hb j) (inv_ne_zero (hz j)), hb 0, ?_⟩
  ext i j
  cases j with
  | none =>
    simp only [Matrix.submatrix_apply, id_eq, Equiv.optionSubtypeNe_none, Matrix.of_apply,
      Option.elim_none]
    rw [hRec i 0, hCol, div_one]
    change a i * b 0 = b 0 / (a i)⁻¹
    rw [div_inv_eq_mul, mul_comm]
  | some j =>
    simp only [Matrix.submatrix_apply, id_eq, Equiv.optionSubtypeNe_some, Matrix.of_apply,
      Option.elim_some, scaledCauchy_apply]
    rw [hRec, hFormula]
    change a i * b j / (1 + u i * z j) =
      b j * (z j)⁻¹ / ((a i)⁻¹ * ((z j)⁻¹ - -u i))
    have hp : 1 + u i * z j ≠ 0 := hFormula i j ▸ hN0 i j
    have hq : (z j)⁻¹ - -u i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hxy i j))
    field_simp [ha i, hz j, hp, hq]
    ring

/-- For an extended scaled Cauchy block, every reciprocal two-by-two minor is
nonsingular and every reciprocal three-by-three minor is singular. This gives
the necessary direction of [Roth2006], Problem 5.9(3), including ordinary
Cauchy blocks by restricting to the finite columns. -/
theorem reciprocal_extendedCauchy_minors
    {x : I → F} {y : J → F} (hx : Function.Injective x) (hy : Function.Injective y)
    {s : I → F} {t : J → F} {tInfinity : F} (hs : ∀ i, s i ≠ 0)
    (ht : ∀ j, t j ≠ 0) (hInfinity : tInfinity ≠ 0) :
    let B : Matrix I (Option J) F :=
      Matrix.of fun i j => (j.elim (tInfinity / s i) (scaledCauchy x y s t i))⁻¹
    (∀ (e : Fin 2 ↪ I) (f : Fin 2 ↪ Option J), (B.submatrix e f).det ≠ 0) ∧
    (∀ (e : Fin 3 ↪ I) (f : Fin 3 ↪ Option J), (B.submatrix e f).det = 0) := by
  let u (j : Option J) := j.elim tInfinity t
  have hu (j) : u j ≠ 0 := Option.rec hInfinity ht j
  let D : Matrix I (Option J) F := Matrix.of fun i j => j.elim 1 (fun j => y j - x i)
  let B : Matrix I (Option J) F :=
    Matrix.of fun i j => (j.elim (tInfinity / s i) (scaledCauchy x y s t i))⁻¹
  have hB : B = Matrix.of (fun i j => s i * ((u j)⁻¹ * D i j)) := by
    ext i j
    cases j <;>
      simp only [B, D, u, Matrix.of_apply, scaledCauchy_apply, Option.elim_none, Option.elim_some,
        div_eq_mul_inv, mul_one, _root_.mul_inv_rev, inv_inv]; ac_rfl
  change (∀ (e : Fin 2 ↪ I) (f : Fin 2 ↪ Option J), (B.submatrix e f).det ≠ 0) ∧
    (∀ (e : Fin 3 ↪ I) (f : Fin 3 ↪ Option J), (B.submatrix e f).det = 0)
  rw [hB]
  constructor
  · intro e f
    rw [det_scaled_submatrix]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hs (e i))
      (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hu (f j))) ?_)
    have hRow : x (e 0) ≠ x (e 1) := (hx.comp e.injective).ne (by decide)
    have hCol : f 0 ≠ f 1 := f.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    cases hf0 : f 0 with
    | none =>
      cases hf1 : f 1 with
      | none => exact (hCol (hf0.trans hf1.symm)).elim
      | some j =>
        simp only [Matrix.submatrix_apply, D, Matrix.of_apply, hf0, hf1, Option.elim_none,
          Option.elim_some, one_mul]
        convert sub_ne_zero.mpr hRow using 1
        ring
    | some i =>
      cases hf1 : f 1 with
      | none =>
        simp only [Matrix.submatrix_apply, D, Matrix.of_apply, hf0, hf1, Option.elim_none,
          Option.elim_some, mul_one]
        convert sub_ne_zero.mpr hRow.symm using 1
        ring
      | some j =>
        have hY : y i ≠ y j := fun h => hCol (hf0.trans ((congrArg some (hy h)).trans hf1.symm))
        simp only [Matrix.submatrix_apply, D, Matrix.of_apply, hf0, hf1, Option.elim_some]
        convert mul_ne_zero (sub_ne_zero.mpr hRow) (sub_ne_zero.mpr hY) using 1
        ring
  · intro e f
    rw [det_scaled_submatrix]
    have hD : (D.submatrix e f).det = 0 := by
      let V : Matrix (Fin 3) (Fin 2) F := Matrix.of fun i j => ![1, x (e i)] j
      let W : Matrix (Fin 2) (Fin 3) F := Matrix.of fun i j =>
        (f j).elim (![1, 0] i) (fun j => ![y j, -1] i)
      have heq : D.submatrix e f = V * W := by
        ext i j
        cases hf : f j <;>
          simp only [D, V, W, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hf, Option.elim_none,
            Option.elim_some, one_mul, mul_zero, add_zero, mul_neg_one, sub_eq_add_neg]
      by_contra h
      have hRank := Matrix.rank_of_det_ne_zero h
      rw [heq, Fintype.card_fin] at hRank
      have hle : (V * W).rank ≤ 2 := (Matrix.rank_mul_le_right _ _).trans W.rank_le_height
      omega
    rw [hD, mul_zero, mul_zero]

end Cslib.ForMathlib.Matrix
