/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.PerfectWeightCounts
import CslibFrontier.Foundations.Data.Hamming

/-!
# Attaining the constant-weight packing bound

A perfect code translated to contain zero gives a constant-weight code
attaining the bound on a Hamming sphere at its minimum distance.
-/

public section

namespace Cslib.Code.TietavainenGolay

open Finset

private theorem isPerfectCode_map_addRight {α : Type*} [AddGroup α] [DecidableEq α]
    {n t : ℕ} {D : Finset (Fin n → α)} (hD : IsPerfectCode t D) (a : Fin n → α) :
    IsPerfectCode t (D.map (Equiv.addRight a).toEmbedding) := by
  let f := Equiv.addRight a
  intro y
  apply f.bijective.existsUnique_iff.mpr
  have hdist (x : Fin n → α) : codeWordDist y (f x) = codeWordDist (f.symm y) x := by
    nth_rw 1 [← f.apply_symm_apply y]
    exact hammingDist_add_right (f.symm y) x a
  change ∃! x, f x ∈ D.map f.toEmbedding ∧ codeWordDist y (f x) ≤ t
  simpa only [hdist, mem_map_equiv, Equiv.symm_apply_apply] using hD (f.symm y)

variable {α : Type*} [Fintype α] [AddGroup α] [DecidableEq α] {n t : ℕ}

/-- The constant-weight packing bound is attained whenever a `t`-perfect code has at
least two words. The constructed code consists of the words at distance `2 * t + 1` from
one of its codewords, translated to have weight `2 * t + 1`.
[Roth2006], Problem 4.10(2), pp. 121–122, with the author's 2009 correction. -/
theorem exists_constantWeight_code_attaining_packing_of_isPerfectCode
    {D : Finset (Fin n → α)} (hperf : IsPerfectCode t D) (hD : 1 < D.card) :
    ∃ C : Finset (Fin n → α), C.Nonempty ∧
      (∀ c ∈ C, hammingNorm c = 2 * t + 1) ∧
      (↑(2 * t + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → α)) ∧
      C.card * (2 * t + 1).choose t = n.choose (t + 1) * (Fintype.card α - 1) ^ (t + 1) := by
  obtain ⟨c, hc, d, hd, hcd⟩ := exists_codeWordDist_eq_of_isPerfectCode hperf hD
  let f := Equiv.addRight (-c)
  let D₀ := D.map f.toEmbedding
  let C := D₀.filter fun x => codeWordWeight x = 2 * t + 1
  have hperf₀ : IsPerfectCode t D₀ := isPerfectCode_map_addRight hperf (-c)
  have hc₀ : (0 : Fin n → α) ∈ D₀ := mem_map.mpr ⟨c, hc, add_neg_cancel c⟩
  have hd₀ : f d ∈ C := by
    refine mem_filter.mpr ⟨mem_map_of_mem _ hd, ?_⟩
    change codeWordWeight (d + -c) = _
    rw [← sub_eq_add_neg, ← codeWordDist_sub, codeWordDist_comm, hcd]
  refine ⟨C, ⟨f d, hd₀⟩, fun x hx => (mem_filter.mp hx).2, ?_,
    card_filter_weight_eq_minDist_of_isPerfectCode hperf₀ hc₀⟩
  refine le_minDist_iff.mpr fun x hx y hy hxy => Nat.cast_le.mpr ?_
  exact minDist_of_isPerfectCode hperf₀ (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy

end Cslib.Code.TietavainenGolay
