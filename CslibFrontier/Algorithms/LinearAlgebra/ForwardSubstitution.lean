/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Row-oriented forward substitution

## Main definitions

* `forwardSubstituteRows` overwrites a prefix of the right-hand side, checking each pivot.
* `forwardSubstitute` processes all rows in increasing order.

## Main results

* `forwardSubstituteRows_spec` gives the solved prefix and untouched suffix after each row.
* `forwardSubstitute_spec` characterizes failure and gives uniqueness on success.

## References

[GolubVanLoan2013], §3.1.1, Algorithm 3.1.1, p. 106. We generalize from the reals to
exact fields with decidable equality, extending the algorithm to reject zero pivots.
The finite sum specifies the dot product without fixing a rounding order.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
  (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Perform the first `k` rows of forward substitution. A zero pivot stops the loop
before division. Each step reads only earlier solution entries and the current RHS. -/
def forwardSubstituteRows : (k : ℕ) → k ≤ n → Option (Fin n → F)
  | 0, _ => some b
  | k + 1, hk => do
    let x ← forwardSubstituteRows k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    if L i i = 0 then none
    else return Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)

/-- Solve a lower triangular system by row-oriented forward substitution. -/
def forwardSubstitute : Option (Fin n → F) :=
  forwardSubstituteRows L b n le_rfl

omit [DecidableEq F] in
private theorem solveRow (hL : L.IsLowerTriangular) (i : Fin n) (x : Fin n → F)
    (hi : L i i ≠ 0) :
    (L *ᵥ Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)) i = x i := by
  let y := Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)
  change ∑ j, L i j * y j = x i
  rw [← sum_subset (subset_univ (insert i (Iio i))) (fun j _ hj => by
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [hL (i := i) (j := j) hij, zero_mul]), sum_insert (by simp)]
  have hsum : ∑ j ∈ Iio i, L i j * y j = ∑ j ∈ Iio i, L i j * x j :=
    sum_congr rfl fun j hj => by rw [show y j = x j from Function.update_of_ne
      (ne_of_lt (mem_Iio.mp hj)) _ _]
  rw [hsum, show y i = _ from Function.update_self .., mul_div_cancel₀ _ hi, sub_add_cancel]

/-- A failed prefix contains a zero pivot. Otherwise all processed pivots are nonzero,
the corresponding equations hold and the remaining entries still equal the input. -/
theorem forwardSubstituteRows_spec (hL : L.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) :
    match forwardSubstituteRows L b k hk with
    | none => ∃ i : Fin n, i.val < k ∧ L i i = 0
    | some x => (∀ i : Fin n, i.val < k → L i i ≠ 0 ∧ (L *ᵥ x) i = b i) ∧
        ∀ i : Fin n, k ≤ i.val → x i = b i := by
  induction k with
  | zero => simp [forwardSubstituteRows]
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    rw [forwardSubstituteRows]
    let i : Fin n := ⟨k, hk⟩
    cases hx : forwardSubstituteRows L b k (Nat.le_of_succ_le hk) with
    | none =>
      rw [hx] at ih
      obtain ⟨j, hj, hz⟩ := ih
      exact ⟨j, Nat.lt_succ_of_lt hj, hz⟩
    | some x =>
      rw [hx] at ih
      obtain ⟨hp, hs⟩ := ih
      simp only [Option.bind_eq_bind, Option.bind_some, pure]
      split_ifs with hi
      · exact ⟨i, Nat.lt_succ_self k, hi⟩
      constructor
      · intro j hj
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he | hlt
        · have hji : j = i := Fin.ext he
          subst j
          exact ⟨hi, (solveRow L hL i x hi).trans (hs i le_rfl)⟩
        refine ⟨(hp j hlt).1, Eq.trans ?_ (hp j hlt).2⟩
        unfold mulVec dotProduct
        apply sum_congr rfl
        intro t _
        by_cases ht : t = i
        · subst t
          simp only [hL (i := j) (j := i) hlt, zero_mul]
        rw [Function.update_of_ne ht]
      · intro j hj
        have hij : i < j := hj
        rw [Function.update_of_ne hij.ne', hs j (Nat.le_of_succ_le hj)]

/-- On a lower triangular input, rejection certifies singularity. On success the
matrix is nonsingular and the result uniquely solves the system. -/
theorem forwardSubstitute_spec (hL : L.IsLowerTriangular) :
    match forwardSubstitute L b with
    | none => L.det = 0
    | some x => L.det ≠ 0 ∧ ∀ y, L *ᵥ y = b ↔ y = x := by
  have h := forwardSubstituteRows_spec L b hL n le_rfl
  unfold forwardSubstitute
  cases hx : forwardSubstituteRows L b n le_rfl with
  | none =>
    rw [hx] at h
    obtain ⟨i, _, hi⟩ := h
    exact Classical.byContradiction fun hd => hL.det_ne_zero_iff.mp hd i hi
  | some x =>
    rw [hx] at h
    obtain ⟨hp, _⟩ := h
    have hd := hL.det_ne_zero_iff.mpr fun i => (hp i i.isLt).1
    have hu := L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    have he : L *ᵥ x = b := funext fun i => (hp i i.isLt).2
    exact ⟨hd, fun y => ⟨fun hy => mulVec_injective_of_isUnit hu (hy.trans he.symm),
      fun hy => hy.symm ▸ he⟩⟩

private example : (forwardSubstitute (0 : Matrix (Fin 0) (Fin 0) ℚ) 0).isSome := by
  decide

private example : (forwardSubstitute !![(2 : ℚ)] ![6]).map (· 0) = some 3 := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 4] ![6, 5]).map (fun x => (x 0, x 1)) =
      some (3, -1) := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 0] ![6, 5]).isNone := by
  decide

end Cslib.LinearAlgebra
