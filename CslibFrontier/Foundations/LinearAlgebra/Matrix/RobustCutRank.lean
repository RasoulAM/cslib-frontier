/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/Rank.lean`)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RobustBlockRank

/-!
# Rank of a matrix of identity blocks under a norm error and a divisible error

The flattening of a product of shared indices across a cut is, after deleting zero rows and
columns, an all-ones matrix tensored with the identity of size `r`
[OpenAI2026ArithmeticTensorGeometry, §2]. This module abstracts that normal form.

A real matrix `Y` has *identity blocks* of size `r` indexed by a nonempty finite type `B` if:
* each block `β` is an `r × r` submatrix of `Y` equal to the identity;
* no entry of `Y` lies in two blocks;
* the blocks carry all of the squared Frobenius norm of `Y`, which is then `r · |B|`.

For such a `Y`, write `Y = Z + G + E`, where `Z` has entries in `2 ^ (-b) ℤ`, `G` has entries in
`2 ^ q ℤ`, and `‖E‖_F ≤ ε ‖Y‖_F` with `0 ≤ ε < 1`. The squared error on some block is at most
`ε ^ 2 r`. On that block, the identity-block bound `rank_bound_of_two_errors` applies, and the
rank of a submatrix is at most the rank of the whole. So the rank `R` of `Z` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1].

## Main results

* `Cslib.ForMathlib.Matrix.rank_bound_of_identity_blocks`: the rank bound above.
* `Cslib.ForMathlib.Matrix.le_rank_of_submatrix_eq_one`: with no denominators and no norm error
  and `q ≥ 1`, a single `r × r` identity block forces `rank Z ≥ r`. An arbitrarily large divisible
  error does not reduce the cut rank.

## References

* [OpenAI2026ArithmeticTensorGeometry], §2 and Theorem 2.1.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {m n B τ : Type*} [Fintype m] [Fintype n] [Fintype B] [Fintype τ] [DecidableEq τ]

/-- The matrix form of **rank under a norm error and a divisible error**
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1], for a matrix `Y` of disjoint `r × r` identity
blocks indexed by a nonempty `B` that carry its squared Frobenius norm. If `Y = Z + G + E` with
`Z ∈ 2 ^ (-b) ℤ` and `G ∈ 2 ^ q ℤ` entrywise, `‖E‖_F ≤ ε ‖Y‖_F` and `0 ≤ ε < 1`, then every
`R ≥ rank Z` satisfies `(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. -/
theorem rank_bound_of_identity_blocks [Nonempty B] {Y : Matrix m n ℝ}
    (ρ : B → τ → m) (κ : B → τ → n)
    (hinj : ∀ β i j β' i' j', ρ β i = ρ β' i' → κ β j = κ β' j' → β = β' ∧ i = i' ∧ j = j')
    (hblock : ∀ β, Y.submatrix (ρ β) (κ β) = 1)
    (hnorm : ∑ i, ∑ j, Y i j ^ 2 ≤ Fintype.card τ * Fintype.card B)
    {Z G : Matrix m n ℤ} {E : Matrix m n ℝ} {b q R : ℕ} {ε : ℝ}
    (hY : ((2 : ℝ) ^ b)⁻¹ • Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) +
      E = Y)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hE : ∑ i, ∑ j, E i j ^ 2 ≤ ε ^ 2 * ∑ i, ∑ j, Y i j ^ 2)
    (hR : (Z.map (Int.cast : ℤ → ℝ)).rank ≤ R) :
    (1 - ε ^ 2) * Fintype.card τ * (q - Real.logb 2 (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) * R := by
  classical
  -- the squared errors on the blocks sum to at most `‖E‖_F ^ 2`
  have hsplit : ∑ β, ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2 ≤ ∑ i, ∑ j, E i j ^ 2 := by
    calc ∑ β, ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2
        = ∑ x : B × τ × τ, (fun p : m × n => E p.1 p.2 ^ 2) (ρ x.1 x.2.1, κ x.1 x.2.2) := by
          simp only [Fintype.sum_prod_type]
      _ ≤ ∑ p : m × n, E p.1 p.2 ^ 2 := by
          refine sum_le_sum_of_injOn _ (fun x _ y _ hxy => ?_) (subset_univ _)
            (fun _ _ => le_rfl) fun p _ _ => sq_nonneg _
          obtain ⟨β, i, j⟩ := x
          obtain ⟨β', i', j'⟩ := y
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨h1, h2, h3⟩ := hinj β i j β' i' j' hxy.1 hxy.2
          rw [h1, h2, h3]
      _ = ∑ i, ∑ j, E i j ^ 2 := Fintype.sum_prod_type' fun i j => E i j ^ 2
  -- hence some block has squared error at most `ε ^ 2 r`
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (univ : Finset B),
      ∑ i, ∑ j, E (ρ β i) (κ β j) ^ 2 ≤ ε ^ 2 * (Fintype.card τ : ℝ) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    nlinarith [hsplit, hE, hnorm, sq_nonneg ε]
  have hYβ : ((2 : ℝ) ^ b)⁻¹ • (Z.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ) +
      (2 : ℝ) ^ q • (G.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ) +
      E.submatrix (ρ β) (κ β) = 1 := by
    rw [← hblock β, ← hY]
    rfl
  have hRβ : ((Z.submatrix (ρ β) (κ β)).map (Int.cast : ℤ → ℝ)).rank ≤ R :=
    (rank_submatrix_le_of_finite_width (Z.map (Int.cast : ℤ → ℝ)) (ρ β) (κ β)).trans hR
  exact rank_bound_of_two_errors hYβ hε0 hε1 hβ hRβ

omit [Fintype m] [Fintype n] in
/-- **Undiminished cut rank.** With no denominators and no norm error, a single identity block of
`Y = Z + 2 ^ q • G` indexed by `τ`, with `q ≥ 1`, forces `rank Z ≥ |τ|`, however large `G` is. -/
theorem le_rank_of_submatrix_eq_one [Finite n] {Y : Matrix m n ℝ} (ρ : τ → m) (κ : τ → n)
    (hblock : Y.submatrix ρ κ = 1) {Z G : Matrix m n ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hY : Z.map (Int.cast : ℤ → ℝ) + (2 : ℝ) ^ q • G.map (Int.cast : ℤ → ℝ) = Y) :
    Fintype.card τ ≤ (Z.map (Int.cast : ℤ → ℝ)).rank := by
  have hYs : ((2 : ℝ) ^ 0)⁻¹ • (Z.submatrix ρ κ).map (Int.cast : ℤ → ℝ) +
      (2 : ℝ) ^ q • (G.submatrix ρ κ).map (Int.cast : ℤ → ℝ) + 0 = 1 := by
    rw [← hblock, ← hY]
    simp only [pow_zero, inv_one, one_smul, add_zero]
    rfl
  have h := rank_bound_of_two_errors (ε := 0) hYs le_rfl one_pos (by simp) le_rfl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_mul, Real.sqrt_one, div_one, add_zero, Real.logb_one, CharP.cast_eq_zero] at h
  have h' : (Fintype.card τ : ℝ) ≤ ((Z.submatrix ρ κ).map (Int.cast : ℤ → ℝ)).rank :=
    le_of_mul_le_mul_left (by linarith) hq'
  exact (Nat.cast_le.mp h').trans
    (rank_submatrix_le_of_finite_width (Z.map (Int.cast : ℤ → ℝ)) ρ κ)

/-- The normal form of the flattening of two shared indices of size two across a cut, one
crossing and one internal to the column side: the `2 × 4` matrix `[I₂ I₂]` with two identity
blocks of size `r = 2`, whose row maps coincide. It satisfies the hypotheses of
`rank_bound_of_identity_blocks`. -/
private example :
    (∀ (β : Fin 2) (i j : Fin 2) (β' : Fin 2) (i' j' : Fin 2), i = i' → (β, j) = (β', j') →
      β = β' ∧ i = i' ∧ j = j') ∧
    (∀ β : Fin 2, (Matrix.of fun (i : Fin 2) (x : Fin 2 × Fin 2) =>
      if i = x.2 then (1 : ℝ) else 0).submatrix (fun i => i) (fun j => (β, j)) = 1) ∧
    ∑ i : Fin 2, ∑ x : Fin 2 × Fin 2,
      (Matrix.of fun (i : Fin 2) (x : Fin 2 × Fin 2) => if i = x.2 then (1 : ℝ) else 0) i x ^ 2 ≤
      (2 : ℕ) * Fintype.card (Fin 2) := by
  refine ⟨fun β i j β' i' j' hi hj => ?_, fun β => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hj
    exact ⟨hj.1, hi, hj.2⟩
  · ext i j
    simp [_root_.Matrix.one_apply]
  · simp only [of_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    norm_num

end Cslib.ForMathlib.Matrix
