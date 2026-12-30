/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int

/-!
# Integer difference inequalities from nondecreasing first differences

A function on the integers with nondecreasing first differences gives a submodular cost
when applied to the difference of two integer coordinates.
-/

public section

namespace Cslib.ForMathlib

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Preorder G] [AddLeftMono G]

private theorem increment_mono {ψ : ℤ → G}
    (hψ : Monotone fun z => ψ (z + 1) - ψ z) {a b : ℤ} (hab : a ≤ b) (n : ℕ) :
    ψ (a + n) - ψ a ≤ ψ (b + n) - ψ b := by
  have telescope (x : ℤ) :
      (∑ k ∈ Finset.range n, (ψ (x + k + 1) - ψ (x + k))) = ψ (x + n) - ψ x := by
    simpa only [Int.natCast_add, Int.ofNat_one, Int.ofNat_zero, add_assoc, add_zero] using
      (Finset.sum_range_sub (fun k => ψ (x + (k : ℤ))) n)
  rw [← telescope a, ← telescope b]
  exact Finset.sum_le_sum fun k _ => hψ (add_le_add_left hab (k : ℤ))

/-- Nondecreasing first differences give the meet and join inequality for the cost of an
oriented difference. The two endpoint pairs of the meet and join are formed by taking the
minimum and maximum at each endpoint, respectively. -/
theorem min_max_sub_add_le_of_monotone_first_differences {ψ : ℤ → G}
    (hψ : Monotone fun z => ψ (z + 1) - ψ z) (a b c d : ℤ) :
    ψ (min c d - min a b) + ψ (max c d - max a b) ≤ ψ (c - a) + ψ (d - b) := by
  wlog hab : a ≤ b generalizing a b c d
  · simpa only [min_comm, max_comm, add_comm] using this b a d c (le_of_not_ge hab)
  rcases le_total c d with hcd | hdc
  · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd, le_rfl]
  rw [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc]
  have h := increment_mono hψ (show d - b ≤ d - a by omega) (c - d).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hdc),
    show d - b + (c - d) = c - b by omega, show d - a + (c - d) = c - a by omega] at h
  rw [add_comm (ψ (d - a))]
  rwa [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le] at h

end Cslib.ForMathlib
