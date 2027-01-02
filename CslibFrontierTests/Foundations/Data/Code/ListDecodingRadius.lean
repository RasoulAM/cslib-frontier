/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Data.Code.HammingListDecoding
import CslibFrontier.Foundations.Data.Code.KoetterVardyJohnson
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests: list decoding of Hamming and Reed–Solomon codes

The numerical examples of Chapter 9 of [R. M. Roth, *Introduction to Coding Theory*][Roth2006] and
the forms of Problems 9.2, 9.3 and 9.5 in the book.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.ListDecodingRadius

open Cslib.Code Polynomial
open scoped Polynomial.Bivariate

/-! ### Problem 9.1 -/

/-- The `[7, 4, 3]` Hamming code has at most four codewords in a ball of radius two. -/
example (e : Fin 7 ≃ SimplexPoint (ZMod 2) 3) :
    IsListDecodable (parityCheckCode (projectiveCheckMatrix e) : Set (Fin 7 → ZMod 2)) (2 / 7) 4 :=
  isListDecodable_projectiveHamming e

/-! ### Example 9.1 and Problems 9.5 and 9.6 -/

example (R : ℝ) : gsRadius 1 1 R = (1 - R) / 2 := gsRadius_self le_rfl R

example (R : ℝ) : gsRadius 2 1 R = 2 / 3 - R := by norm_num [gsRadius]

example (R : ℝ) (h : 1 / 3 < R) : gsRadius 2 1 R < gsRadius 1 1 R :=
  lt_of_not_ge fun h' => absurd ((gsRadius_le_succ_left_iff le_rfl R).mp h') (by norm_num; linarith)

/-- Problem 9.5. -/
example {l : ℕ} (hl : 1 ≤ l) (R : ℝ) :
    gsRadius (l - 1) 1 R ≤ gsRadius l 1 R ↔ R ≤ 2 / (l * (l + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Nat.add_sub_cancel, gsRadius_le_succ_left_iff le_rfl]
  push_cast
  norm_num [add_assoc]

/-- The equivalence of Problem 9.6(2) fails for `r = l = 2` at `R = 0`. -/
example : gsRadius 1 1 0 ≤ gsRadius 2 2 0 ∧ ¬ (2 * (2 - 1) / (2 * (2 + 1)) : ℝ) ≤ 0 := by
  norm_num [gsRadius]

/-! ### The example on p. 283

For `q = 64`, `R = 1 / 7` and lists of size `102`, the radii of the Guruswami–Sudan and the
Koetter–Vardy decoder at length `63` lie on different sides of `39`. -/

example : 63 * gsRadiusMax 102 (1 / 7) < 39 := by
  have : Nonempty (Set.Icc 1 102) := ⟨⟨1, by simp⟩⟩
  have : Finite (Set.Icc 1 102) := Set.finite_Icc 1 102
  obtain ⟨i, h⟩ := exists_eq_ciSup_of_finite (f := fun r : Set.Icc 1 102 => gsRadius 102 r (1 / 7))
  rw [gsRadiusMax, ← h]
  generalize hi : (i : ℕ) = r
  have hr : (0 : ℝ) < r := by exact_mod_cast hi ▸ i.property.1
  simp only [gsRadius]
  rw [← sub_pos]
  have e : 39 - 63 * (1 - ((r : ℝ) + 1) / (2 * ((102 : ℕ) + 1)) - (102 : ℕ) / (2 * r) * (1 / 7)) =
      (63 * r ^ 2 - 4881 * r + 94554) / (206 * r) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact div_pos (by nlinarith [sq_nonneg (126 * (r : ℝ) - 4881)]) (by positivity)

example : 39 < 63 * kvRadiusMax 102 64 (1 / 7) :=
  lt_of_lt_of_le (by norm_num [kvRadius, Nat.choose])
    (mul_le_mul_of_nonneg_left
      (kvRadius_le_kvRadiusMax (l := 102) (r := 39) (s := 1) (by norm_num) (by norm_num) 64 (1 / 7))
      (by norm_num))

/-! ### Problems 9.2 and 9.3 -/

section Bivariate

variable {F : Type*} [Field F]

example {a : F[X][Y]} (ha : a.Monic) (Q : F[X][Y]) :
    a.map (algebraMap F[X] (RatFunc F)) ∣ Q.map (algebraMap F[X] (RatFunc F)) ↔ a ∣ Q :=
  map_dvd_map _ (IsFractionRing.injective F[X] (RatFunc F)) ha

example {Q : F[X][Y]} {f : F[X]} (hf : Q.IsRoot f) :
    (f = 0 → Q.coeff 0 = 0) ∧ (f ≠ 0 → f ∣ Q.coeff 0) :=
  ⟨fun h => zero_dvd_iff.mp (h ▸ hf.dvd_coeff_zero), fun _ => hf.dvd_coeff_zero⟩

end Bivariate

/-! ### Example 9.2 -/

private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The received word of Example 9.2. -/
private def y : Fin 18 → ZMod 19 := ![5, 5, 1, 10, 10, 7, 2, 18, 6, 6, 1, 15, 13, 5, 14, 3, 1, 0]

/-- Two of the roots are at distance `12` from the received word, and the third at distance `15`. -/
example : hammingDist y (fun j => 18 + 14 * ((j : ℕ) + 1)) = 12 ∧
    hammingDist y (fun j => 8 + 8 * ((j : ℕ) + 1)) = 12 ∧
    hammingDist y (fun j => 14 + 16 * ((j : ℕ) + 1)) = 15 := by
  decide +kernel

/-- Both interpolation polynomials vanish at the points `(j, y_j)`. -/
example (j : Fin 18) : let x : ZMod 19 := (j : ℕ) + 1
    (4 + 12 * x + 5 * x ^ 2 + 11 * x ^ 3 + 8 * x ^ 4 + 13 * x ^ 5 +
      (14 + 14 * x + 9 * x ^ 2 + 16 * x ^ 3 + 8 * x ^ 4) * y j +
      (14 + 13 * x + x ^ 2) * y j ^ 2 + (2 + 11 * x + x ^ 2) * y j ^ 3 + 17 * y j ^ 4 = 0) ∧
    8 + 12 * x ^ 2 + 9 * x ^ 3 + 8 * x ^ 4 +
      (5 + 14 * x + 7 * x ^ 2 + 15 * x ^ 3 + 4 * x ^ 4) * y j +
      (12 + 12 * x + 15 * x ^ 2 + 4 * x ^ 3) * y j ^ 2 + (9 + 10 * x + 14 * x ^ 2) * y j ^ 3 +
      (13 + x) * y j ^ 4 = 0 := by
  revert j
  decide +kernel

local notation "x" => (C X : (ZMod 19)[X][Y])

private noncomputable def Q : (ZMod 19)[X][Y] :=
    4 + 12 * x ^ 1 + 5 * x ^ 2 + 11 * x ^ 3 + 8 * x ^ 4 + 13 * x ^ 5 + 14 * Y ^ 1 +
    14 * x ^ 1 * Y ^ 1 + 9 * x ^ 2 * Y ^ 1 + 16 * x ^ 3 * Y ^ 1 + 8 * x ^ 4 * Y ^ 1 +
    14 * Y ^ 2 + 13 * x ^ 1 * Y ^ 2 + 1 * x ^ 2 * Y ^ 2 + 2 * Y ^ 3 + 11 * x ^ 1 * Y ^ 3 +
    1 * x ^ 2 * Y ^ 3 + 17 * Y ^ 4

private noncomputable def Q' : (ZMod 19)[X][Y] :=
    8 + 12 * x ^ 2 + 9 * x ^ 3 + 8 * x ^ 4 + 5 * Y ^ 1 + 14 * x ^ 1 * Y ^ 1 +
    7 * x ^ 2 * Y ^ 1 + 15 * x ^ 3 * Y ^ 1 + 4 * x ^ 4 * Y ^ 1 + 12 * Y ^ 2 +
    12 * x ^ 1 * Y ^ 2 + 15 * x ^ 2 * Y ^ 2 + 4 * x ^ 3 * Y ^ 2 + 9 * Y ^ 3 +
    10 * x ^ 1 * Y ^ 3 + 14 * x ^ 2 * Y ^ 3 + 13 * Y ^ 4 + 1 * x ^ 1 * Y ^ 4

private theorem nineteen_eq_zero : (19 : (ZMod 19)[X][Y]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 19)[X][Y] 19

private theorem Q_eq : Q = 17 * (Y - C (18 + 14 * X)) * (Y - C (8 + 8 * X)) * (Y - C (14 + 16 * X))
    *
    (Y - C (18 + 15 * X + 10 * X ^ 2)) := by
  simp only [Q, map_add, map_mul, map_pow, map_ofNat]
  linear_combination ((-32468) + (-121884) * x ^ 1 + (-188281) * x ^ 2 + (-157559) * x ^ 3 +
    (-74728) * x ^ 4 +
    (-16033) * x ^ 5 + 9986 * Y ^ 1 + 27870 * x ^ 1 * Y ^ 1 + 30239 * x ^ 2 * Y ^ 1 +
    16600 * x ^ 3 * Y ^ 1 + 4152 * x ^ 4 * Y ^ 1 + (-1098) * Y ^ 2 + (-2025) * x ^ 1 * Y ^ 2 +
    (-1283) * x ^ 2 * Y ^ 2 + (-340) * x ^ 3 * Y ^ 2 + 52 * Y ^ 3 + 48 * x ^ 1 * Y ^ 3 +
    9 * x ^ 2 * Y ^ 3) * nineteen_eq_zero

private theorem Q'_eq : Q' = (Y - C (18 + 14 * X)) * (Y - C (8 + 8 * X)) *
    (C (13 + X) * Y ^ 2 + C (5 + 18 * X + 17 * X ^ 2) * Y + C (18 + 6 * X + 15 * X ^ 2)) := by
  simp only [Q', map_add, map_mul, map_pow, map_ofNat]
  linear_combination ((-136) + (-288) * x ^ 1 + (-300) * x ^ 2 + (-237) * x ^ 3 + (-88) * x ^ 4 +
    (-13) * Y ^ 1 +
    (-174) * x ^ 1 * Y ^ 1 + (-373) * x ^ 2 * Y ^ 1 + (-317) * x ^ 3 * Y ^ 1 +
    (-100) * x ^ 4 * Y ^ 1 + (-92) * Y ^ 2 + (-152) * x ^ 1 * Y ^ 2 + (-46) * x ^ 2 * Y ^ 2 +
    14 * x ^ 3 * Y ^ 2 + 18 * Y ^ 3 + 16 * x ^ 1 * Y ^ 3 + 1 * x ^ 2 * Y ^ 3) * nineteen_eq_zero

/-- The three roots in the message space and the fourth root, of degree two. -/
example (f : (ZMod 19)[X]) : Q.IsRoot f ↔
    f = 18 + 14 * X ∨ f = 8 + 8 * X ∨ f = 14 + 16 * X ∨ f = 18 + 15 * X + 10 * X ^ 2 := by
  have h17 : (17 : (ZMod 19)[X]) ≠ 0 := by
    rw [show (17 : (ZMod 19)[X]) = C 17 from rfl]; exact C_ne_zero.mpr (by decide)
  rw [Q_eq, IsRoot.def]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, eval_ofNat, h17,
    false_or, or_assoc]

private theorem coeff_zero_one (a b c : (ZMod 19)[X]) :
    (C a * Y ^ 2 + C b * Y + C c : (ZMod 19)[X][Y]).coeff 0 = c ∧
      (C a * Y ^ 2 + C b * Y + C c : (ZMod 19)[X][Y]).coeff 1 = b := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- The third factor of the second polynomial. -/
private noncomputable def T : (ZMod 19)[X][Y] :=
  C (13 + X) * Y ^ 2 + C (5 + 18 * X + 17 * X ^ 2) * Y + C (18 + 6 * X + 15 * X ^ 2)

/-- The third factor has no root: Problem 9.3(1) bounds the degree of a root by one. -/
private theorem not_isRoot_T (f : (ZMod 19)[X]) : ¬ T.IsRoot f := by
  intro hf
  have hc : (13 + X : (ZMod 19)[X]).natDegree = 1 := by compute_degree!
  have hc0 : (13 + X : (ZMod 19)[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hd : T.natDegree = 2 := natDegree_quadratic hc0
  have hl : T.leadingCoeff = 13 + X := leadingCoeff_quadratic hc0
  have hdeg : f.natDegree ≤ 1 := by
    rcases eq_or_ne f 0 with rfl | h0
    · simp
    obtain ⟨t, ht, -, h⟩ :=
      Cslib.ForMathlib.Polynomial.Bivariate.exists_natDegree_add_le_of_isRoot
        (ne_zero_of_natDegree_gt (n := 1) (by omega)) hf h0
    rw [hd] at ht h
    rw [hl, hc] at h
    have hb : (T.coeff t).natDegree ≤ 2 := by
      interval_cases t
      · rw [T, (coeff_zero_one _ _ _).1]
        compute_degree
      · rw [T, (coeff_zero_one _ _ _).2]
        compute_degree
    interval_cases t <;> omega
  obtain ⟨b, a, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have h (v : ZMod 19) : (13 + v) * (b * v + a) ^ 2 + (5 + 18 * v + 17 * v ^ 2) * (b * v + a) +
      (18 + 6 * v + 15 * v ^ 2) = 0 := by
    simpa [T] using congrArg (eval v) hf.eq_zero
  clear hf hd hl hdeg
  revert a b
  decide +kernel

/-- The second polynomial has only two roots, of any degree. -/
example (f : (ZMod 19)[X]) : Q'.IsRoot f ↔ f = 18 + 14 * X ∨ f = 8 + 8 * X := by
  have hT := not_isRoot_T f
  rw [IsRoot.def] at hT ⊢
  rw [Q'_eq, ← T, eval_mul, eval_mul, mul_eq_zero, mul_eq_zero, or_iff_left hT]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero]

end CslibFrontierTests.Foundations.Data.Code.ListDecodingRadius
