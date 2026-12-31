/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ProjectiveHamming
public import CslibFrontier.Init

/-!
# Parameters of projective Hamming codes

The columns of `projectiveCheckMatrix` are the normalized projective points. No nonzero
word in the kernel has weight below three, and `e₀`, `e₁`, `e₀ + e₁` are three dependent columns,
so the code has minimum distance three. The length is given by `card_simplexPoint_mul`.

## Main results

* `Cslib.Code.finrank_parityCheckCode_projectiveCheckMatrix_add`,
  `Cslib.Code.minDist_parityCheckCode_projectiveCheckMatrix`: the dimension and minimum distance
  of the Hamming code over a finite field.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Example 2.9][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {F : Type*} [Field F] {n k : ℕ}

/-- The Hamming code with `k` checks and length `n` has dimension `n - k`, [Roth2006],
Example 2.9, p. 32. -/
theorem finrank_parityCheckCode_projectiveCheckMatrix_add (e : Fin n ≃ SimplexPoint F k) :
    Module.finrank F (parityCheckCode (projectiveCheckMatrix e)) + k = n := by
  have h := finrank_parityCheckCode_add_rank (projectiveCheckMatrix e)
  rwa [Matrix.mulVec_surjective_iff_rank_eq_card.mp
    (mulVec_projectiveCheckMatrix_surjective e), Fintype.card_fin, Fintype.card_fin,
    add_comm] at h

/-- The Hamming code with at least two checks has minimum distance three, [Roth2006],
Example 2.9, p. 32. -/
theorem minDist_parityCheckCode_projectiveCheckMatrix [DecidableEq F] (hk : 2 ≤ k)
    (e : Fin n ≃ SimplexPoint F k) :
    minDist (parityCheckCode (projectiveCheckMatrix e) : Set (Fin n → F)) = 3 := by
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr fun x hx hx0 =>
    Nat.cast_le.mpr (three_le_card_ne_zero_of_projectiveCheckMatrix_mulVec_eq_zero e
      (mem_parityCheckCode.mp hx) hx0))
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := Nat.zero_lt_one
  let a : SimplexPoint F k := ⟨Pi.single i₀ 1, i₀, by simp, fun j hj => by simp [hj.ne]⟩
  let b : SimplexPoint F k := ⟨Pi.single i₁ 1, i₁, by simp, fun j hj => by simp [hj.ne]⟩
  let c : SimplexPoint F k := ⟨Pi.single i₀ 1 + Pi.single i₁ 1, i₀, by simp [h01.ne], fun j hj =>
    absurd hj (Nat.not_lt_zero _)⟩
  let x : Fin n → F :=
    Pi.single (e.symm a) 1 + Pi.single (e.symm b) 1 - Pi.single (e.symm c) 1
  have hac : a ≠ c := fun h => by
    simpa [a, c, h01.ne'] using congrFun (congrArg Subtype.val h) i₁
  have hab : a ≠ b := fun h => by
    simpa [a, b, h01.ne'] using congrFun (congrArg Subtype.val h) i₁
  have hx : x ∈ parityCheckCode (projectiveCheckMatrix e) := by
    rw [mem_parityCheckCode]
    ext j
    simp [x, Matrix.mulVec_sub, Matrix.mulVec_add, col_projectiveCheckMatrix_symm, a, b, c]
  have hx0 : x ≠ 0 := fun h => by
    simpa [x, hab, hac] using congrFun h (e.symm a)
  refine ((le_minDist_iff_hammingNorm _).mp le_rfl x hx hx0).trans (Nat.cast_le.mpr ?_)
  refine (card_le_card (t := {e.symm a, e.symm b, e.symm c}) fun j hj => ?_).trans card_le_three
  by_contra hj'
  simp only [mem_insert, mem_singleton, not_or] at hj'
  exact (mem_filter.mp hj).2 (by simp [x, hj'.1, hj'.2.1, hj'.2.2])

end Cslib.Code
