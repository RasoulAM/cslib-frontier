/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubWeights
import Mathlib.Algebra.Polynomial.Expand
import CslibFrontier.Foundations.Algebra.Polynomial.LinearPower

/-!
# Exact boundary counts

The proof extracts the odd column count first, then the number of selected stubs.
Each even column contributes pairs of stubs. Each odd column contributes one extra stub.
See [HeckettCostaWaldchen2026, p. 32] for the generating polynomial. The cases of zero
and one odd column enter the kernel and singleton counts on pp. 36 and 33 respectively.

Singleton estimates use one odd column. Kernel counts use none.

## Main results

* `card_oddStubs_eq`
* `mean_empty_stubBoundary`
* `card_oddStubs_empty`
* `card_oddStubs_singleton`

## References

* [HeckettCostaWaldchen2026, A.2, (2), p. 32 and A.6, p. 36]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

open Polynomial
open Cslib.ForMathlib.Polynomial (coeff_C_mul_X_add_C_pow)

private theorem extract (N m j : ℕ) :
    #{T ∈ powersetCard m (univ : Finset (Fin N × Fin 3)) | #(oddStubs T) = j} =
    (((3 * X + X ^ 3) ^ j * (1 + 3 * X ^ 2) ^ (N - j) : ℕ[X]).coeff m) * N.choose j := by
  let p : ℕ[X][X] := C (3 * X + X ^ 3) * X + C (1 + 3 * X ^ 2)
  have hp : p = 1 + 3 * C X * X + 3 * C X ^ 2 + C X ^ 3 * X := by
    simp only [p, map_add, map_pow, map_mul, map_ofNat, map_one]
    ring
  have h := sum_oddStubs_weight N (C (X : ℕ[X])) X
  rw [← hp] at h
  have hc := congrArg (fun q : ℕ[X][X] => (q.coeff j).coeff m) h
  dsimp only [p] at hc
  rw [coeff_C_mul_X_add_C_pow, coeff_mul_natCast] at hc
  refine Eq.trans ?_ hc
  simp only [finsetSum_coeff, ← C_pow, coeff_C_mul_X_pow, apply_ite (fun q : ℕ[X] => q.coeff m),
    coeff_zero, coeff_X_pow]
  have he : (powersetCard m (univ : Finset (Fin N × Fin 3))).filter
      (fun T => #(oddStubs T) = j) =
      univ.filter (fun T : Finset (Fin N × Fin 3) => j = #(oddStubs T) ∧ m = #T) := by
    ext
    simp [eq_comm, and_comm]
  rw [he, card_filter]
  apply Finset.sum_congr rfl
  intro T _
  split_ifs <;> simp_all

private theorem extract_pairs (N m j : ℕ) :
    #{T ∈ powersetCard m (univ : Finset (Fin N × Fin 3)) | #(oddStubs T) = j} =
      (if j ≤ m ∧ 2 ∣ m - j then
        (((X + 3) ^ j * (3 * X + 1) ^ (N - j) : ℕ[X]).coeff ((m - j) / 2)) * N.choose j
      else 0) := by
  have he : ((3 * X + X ^ 3) ^ j * (1 + 3 * X ^ 2) ^ (N - j) : ℕ[X]) =
      X ^ j * expand ℕ 2 ((X + 3) ^ j * (3 * X + 1) ^ (N - j)) := by
    rw [map_mul, map_pow, map_pow, map_add, map_add, map_mul, expand_X, map_one,
      map_ofNat, add_comm (_ * X ^ 2) 1, ← mul_assoc, ← mul_pow]
    ring_nf
  rw [extract, he, coeff_X_pow_mul', coeff_expand (by decide : 0 < 2)]
  split_ifs <;> simp_all

private theorem pair_power (n k : ℕ) :
    ((3 * X + 1 : ℕ[X]) ^ n).coeff k = 3 ^ k * n.choose k := by
  simpa using coeff_C_mul_X_add_C_pow (3 : ℕ) 1 n k

/-- Equation (2) on p. 32 with the sum indexed by the numbers of full and double columns.
The two tests require a nonnegative integral number of pairs. -/
theorem card_oddStubs_eq (N m j : ℕ) :
    #{T ∈ powersetCard m (univ : Finset (Fin N × Fin 3)) | #(oddStubs T) = j} =
      if j ≤ m ∧ 2 ∣ m - j then
        N.choose j * ∑ p ∈ antidiagonal ((m - j) / 2),
          j.choose p.1 * (N - j).choose p.2 * 3 ^ (j - p.1 + p.2)
      else 0 := by
  rw [extract_pairs]
  split_ifs
  · rw [mul_comm, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := coeff_X_add_C_pow (3 : ℕ) j p.1
    rw [map_ofNat, Nat.cast_id] at h
    rw [h, pair_power, pow_add]
    ring
  · rfl

/-- At zero odd columns, the nonempty columns each contain two stubs. -/
theorem card_oddStubs_empty (N m : ℕ) :
    #{T ∈ powersetCard m (univ : Finset (Fin N × Fin 3)) | oddStubs T = ∅} =
      if 2 ∣ m then 3 ^ (m / 2) * N.choose (m / 2) else 0 := by
  simpa only [card_eq_zero, Nat.zero_le, Nat.sub_zero, true_and, pow_zero, one_mul,
    Nat.choose_zero_right, mul_one, pair_power] using extract_pairs N m 0

/-- For one odd column, separate the cases of one and three selected stubs in that column.
Here the total number of selected stubs is `2 * (l + 1) + 1`. -/
theorem card_oddStubs_singleton (N l : ℕ) :
    #{T ∈ powersetCard (2 * (l + 1) + 1) (univ : Finset (Fin N × Fin 3)) |
      #(oddStubs T) = 1} =
      N * (3 ^ (l + 2) * (N - 1).choose (l + 1) + 3 ^ l * (N - 1).choose l) := by
  rw [extract_pairs, ite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_one,
    add_mul, coeff_add, coeff_X_mul, Nat.choose_one_right]
  have h (p : ℕ[X]) : (3 * p).coeff (l + 1) = 3 * p.coeff (l + 1) := by
    simp
  rw [h, pair_power, pair_power, pow_succ, pow_succ]
  ring

/-- The total number of pairs of a permutation and an empty-boundary set of
`2 * t` rows. Dividing this total by `(3 * N)!` gives the mean on p. 36.
The total vanishes for `3 * t > N`, since each occupied column needs two stubs. -/
theorem mean_empty_stubBoundary (N t : ℕ) :
    ∑ σ : Equiv.Perm (Fin N × Fin 3),
      #{C ∈ powersetCard (2 * t) univ | stubBoundary σ C = ∅} =
      N.choose (2 * t) * N.choose (3 * t) * 27 ^ t * (6 * t).factorial *
        (3 * N - 6 * t).factorial := by
  rw [stubBoundary_firstMoment N (2 * t) (fun U => U = ∅), card_oddStubs_empty,
    show 3 * (2 * t) = 2 * (3 * t) by omega, ite_eq_left (dvd_mul_right 2 _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul,
    show 2 * (3 * t) = 6 * t by omega]
  ring

end

end Cslib.GameTheory.Debate.SAT
