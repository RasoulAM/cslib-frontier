/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution

/-!
# Loosening an integer system of linear inequalities

An integer system `A x ≤ b` is solvable if and only if the loosened system `A x ≤ b + ε 𝟙` is, as
long as `ε` is small compared with the size of a Farkas certificate. If it is solvable, the loosened
system contains a whole box around a solution with small entries. This is how the ellipsoid method
decides feasibility of systems whose solutions may form a set of volume zero: it searches the
loosened system instead, which is either empty or contains a ball of known radius.

## Main results

For an integer matrix `A` and vector `b` with entries of absolute value at most `B`, over any
linearly ordered field:

* `Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff`: if `0 ≤ ε` and `m C ε < 1`, where
  `C = m! ((n + 1)(B + 1)² + 1)ᵐ` bounds a Farkas certificate, then `A x ≤ b + ε 𝟙` has a solution
  if and only if `A x ≤ b` has one.
* `Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add`: if `0 ≤ ε` and `A x ≤ b` has a
  solution, then it has one with entries of absolute value at most
  `S = (2n + m)! (m (B + 1)² + 1)^(2n + m)` such that every `z`
  with `|z j - x j| ≤ ε / (n (B + 1))` for all `j` solves `A z ≤ b + ε 𝟙`.

## Differences from the source

This is Proposition 4.17 of [KorteVygen2008], which goes back to [Khachiyan1979] and
[GacsLovasz1981].

* **Integer data.** The source has rational `A` and `b` and works in `ℝⁿ`. Here they are integer
  matrices with entries of absolute value at most `B`; a rational system becomes one by clearing
  denominators. Solutions may lie in any linearly ordered field.
* **Bounds.** The source states its bounds through the encoding length: `1 / ε = 2n 2^(4 s)` with
  `s = size(A) + size(b)`, and box constraints `-R ≤ x ≤ R` with `R = 1 + 2^(4 s)`. Here the bounds
  are the existing ones on small solutions (`Matrix.exists_int_mulVec_le`) and small Farkas
  certificates (`Matrix.exists_int_farkas_certificate`), in terms of `m`, `n` and the largest entry
  `B`. Both are polynomial in the encoding length after taking logarithms.
* **Box constraints.** The source adds `-R ≤ x ≤ R` to the loosened system, so that it is bounded.
  Here they are left out of the equivalence, and the second result instead gives the center of the
  box with entries at most `S`, which bounds it in the same way.
* **Volume.** The source bounds the volume of the loosened system from below. Here the second result
  gives the box itself, which is what its proof shows and what the ellipsoid method uses.

## References

* [B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2008],
  Proposition 4.17
* [L. G. Khachiyan, *A polynomial algorithm in linear programming*][Khachiyan1979]
* [P. Gács and L. Lovász, *Khachiyan's algorithm for linear programming*][GacsLovasz1981]
-/

public section

open Finset
open scoped Nat

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {m n K : Type*} [Fintype m] [Fintype n]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Loosening creates no solutions.** For an integer system `A x ≤ b` with entries of absolute
value at most `B`, and `0 ≤ ε` with `m C ε < 1` where `C = m! ((n + 1)(B + 1)² + 1)ᵐ`, the loosened
system `A x ≤ b + ε 𝟙` has a solution if and only if `A x ≤ b` has one (Proposition 4.17 of
[KorteVygen2008]). -/
theorem exists_mulVec_le_add_iff {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B) {ε : K} (hε : 0 ≤ ε)
    (hεC : (Fintype.card m : K) *
      ((Fintype.card m)! * ((Fintype.card n + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card m : ℕ) * ε < 1) :
    (∃ x : n → K, A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K) + ε) ↔
      ∃ x : n → K, A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K) := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ⟨x, fun i => (hx i).trans (le_add_of_nonneg_right hε)⟩⟩
  by_contra h
  obtain ⟨y, hy, hyA, hyb, hyC⟩ := exists_int_farkas_certificate hA hb h
  set C : ℕ := (Fintype.card m)! * ((Fintype.card n + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card m
  set yK : m → K := fun i => (y i : K)
  -- `yᵀ A x = 0`, since `yᵀ A = 0`
  have hzero : yK ⬝ᵥ (A.map (Int.cast : ℤ → K) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    have : yK ᵥ* A.map (Int.cast : ℤ → K) = 0 := by
      ext j
      have := congrFun hyA j
      simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
      simp only [map_apply, yK]
      exact_mod_cast this
    rw [this, zero_dotProduct]
  -- `yᵀ (b + ε 𝟙) ≤ -1 + m C ε < 0`
  have hle : yK ⬝ᵥ (A.map (Int.cast : ℤ → K) *ᵥ x) ≤ ∑ i, yK i * ((b i : K) + ε) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx i)
        (by simpa [yK] using (show (0 : K) ≤ y i by exact_mod_cast hy i))
  have hyb' : (∑ i, yK i * (b i : K)) ≤ -1 := by
    have : y ⬝ᵥ b ≤ -1 := by omega
    simpa [yK, dotProduct] using (show ((y ⬝ᵥ b : ℤ) : K) ≤ -1 by exact_mod_cast this)
  have hyε : (∑ i, yK i) * ε ≤ (Fintype.card m : K) * C * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε
    calc ∑ i, yK i ≤ ∑ _i : m, (C : K) :=
          Finset.sum_le_sum fun i _ => by
            simpa [yK] using (show (y i : K) ≤ C by exact_mod_cast hyC i)
      _ = (Fintype.card m : K) * C := by simp
  have hsplit : ∑ i, yK i * ((b i : K) + ε) = ∑ i, yK i * (b i : K) + (∑ i, yK i) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **A box of solutions of the loosened system.** If an integer system `A x ≤ b` with entries of
absolute value at most `B` has a solution, then it has one with entries of absolute value at most
`S = (2n + m)! (m (B + 1)² + 1)^(2n + m)`, and every `z` within `ε / (n (B + 1))` of it in each
entry solves `A z ≤ b + ε 𝟙` (Proposition 4.17 of [KorteVygen2008]). -/
theorem exists_box_subset_mulVec_le_add {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (h : ∃ x : n → K, A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K)) {ε : K} (hε : 0 ≤ ε) :
    ∃ x : n → K, (A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K)) ∧
      (∀ j, |x j| ≤ ((2 * Fintype.card n + Fintype.card m)! *
        (Fintype.card m * (B + 1) ^ 2 + 1) ^ (2 * Fintype.card n + Fintype.card m) : ℕ)) ∧
      ∀ z : n → K, (∀ j, |z j - x j| ≤ ε / (Fintype.card n * (B + 1))) →
        A.map (Int.cast : ℤ → K) *ᵥ z ≤ fun i => (b i : K) + ε := by
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨d, p, hd, hAp, -, hpS⟩ := exists_int_mulVec_le hA hb hx₀
  have hdK : (1 : K) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : K) < d := one_pos.trans_le hdK
  set x : n → K := fun j => (p j : K) / d
  -- `x = p / d` solves the system
  have hAx : A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K) := by
    intro i
    have hi : ((A *ᵥ p) i : K) ≤ d * b i := by exact_mod_cast hAp i
    have : (A.map (Int.cast : ℤ → K) *ᵥ x) i = ((A *ᵥ p) i : K) / d := by
      simp only [mulVec, dotProduct, map_apply, x, Int.cast_sum, Int.cast_mul, div_eq_mul_inv,
        Finset.sum_mul, mul_assoc]
    rw [this, div_le_iff₀ hd0]
    linarith
  refine ⟨x, hAx, fun j => ?_, fun z hz i => ?_⟩
  · -- `|p j / d| ≤ |p j|` since `d ≥ 1`
    calc |x j| = |(p j : K)| / d := by rw [abs_div, abs_of_pos hd0]
      _ ≤ |(p j : K)| := div_le_self (abs_nonneg _) hdK
      _ ≤ _ := by exact_mod_cast hpS j
  · -- `(A z) i = (A x) i + (A (z - x)) i ≤ b i + n B ε / (n (B + 1))`
    have hsplit : (A.map (Int.cast : ℤ → K) *ᵥ z) i =
        (A.map (Int.cast : ℤ → K) *ᵥ x) i + ∑ j, (A i j : K) * (z j - x j) := by
      simp only [mulVec, dotProduct, map_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB : (0 : K) < B + 1 := by positivity
    have hterm (j : n) : (A i j : K) * (z j - x j) ≤ ε / (Fintype.card n : K) := by
      rcases (Fintype.card n).eq_zero_or_pos with hn | hn
      · exact absurd (Fintype.card_pos_iff.2 ⟨j⟩) (by omega)
      have hn' : (0 : K) < Fintype.card n := by exact_mod_cast hn
      have hAij : |(A i j : K)| ≤ B + 1 := by
        have := hA i j
        have : |(A i j : K)| ≤ B := by exact_mod_cast this
        linarith
      calc (A i j : K) * (z j - x j) ≤ |(A i j : K)| * |z j - x j| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ (B + 1) * (ε / (Fintype.card n * (B + 1))) :=
            mul_le_mul hAij (hz j) (abs_nonneg _) hB.le
        _ = ε / (Fintype.card n : K) := by field_simp
    have hsum : ∑ j, (A i j : K) * (z j - x j) ≤ ε := by
      rcases (Fintype.card n).eq_zero_or_pos with hn | hn
      · rw [Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hn), Finset.sum_empty]
        exact hε
      calc ∑ j, (A i j : K) * (z j - x j) ≤ ∑ _j : n, ε / (Fintype.card n : K) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
    rw [hsplit]
    linarith [hAx i]

end Cslib.ForMathlib.Matrix
