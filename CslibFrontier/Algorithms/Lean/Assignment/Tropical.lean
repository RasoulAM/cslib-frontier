/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Tropical.BigOperators
import CslibFrontier.Foundations.Algebra.Tropical

/-!
# Tropical determinants and the Hungarian method

The tropical determinant of [MaclaganSturmfels2014], (1.2.6) and Remark 1.2.5, p. 14,
is the permanent over the min-plus semiring. Rows are jobs and columns are workers.
We transpose when expanding Mathlib's permanent, which permutes rows instead of columns.

For finite costs, any minimum-cost perfect matching gives the permanent. For integer costs
the Hungarian method supplies such a matching. The singularity criterion of §1.3, pp. 15–16,
then asks whether a different perfect matching has the same cost.
-/

public section

namespace Cslib.Algorithms.Lean.Assignment

open MaxFlow MinTropical Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Two distinct permutation terms attain the tropical determinant. -/
@[expose] def IsTropicallySingular {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    (A : Matrix ι ι (MinTropical R)) : Prop :=
  ∃ σ τ : Equiv.Perm ι, σ ≠ τ ∧
    (∏ i, A i (σ i)) = A.permanent ∧ (∏ i, A i (τ i)) = A.permanent

variable [AddCancelCommMonoid α]

/-- Complete assignment costs as a min-plus matrix. All entries are finite. -/
@[expose] def tropicalCostMatrix (c : ι × ι → α) : Matrix ι ι (MinTropical (WithTop α)) :=
  Matrix.of fun i j => trop (c (i, j) : WithTop α)

private theorem prod_eq_cost (c : ι × ι → α) (σ : Equiv.Perm ι) :
    (∏ i, tropicalCostMatrix c i (σ i)) =
      trop (↑(matchingCost c (permMatching σ)) : WithTop α) := by
  rw [matchingCost_permMatching]
  change _ = trop (WithTop.addHom (∑ i, c (i, σ i)))
  rw [map_sum, trop_sum]
  rfl

variable [LinearOrder α] [IsOrderedAddMonoid α]

/-- The tropical determinant equals the cost of any optimal assignment, including for the
empty matrix. -/
theorem permanent_eq_matchingCost {c : ι × ι → α} {M : Finset (ι × ι)}
    (hM : IsMinCostPerfectMatching (fun _ => true) c M) :
    (tropicalCostMatrix c).permanent = trop (↑(matchingCost c M) : WithTop α) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, prod_eq_cost]
  apply le_antisymm
  · obtain ⟨σ, rfl⟩ := exists_eq_permMatching hM.1
    exact ForMathlib.MinTropical.sum_le_of_mem
      (fun τ => trop (↑(matchingCost c (permMatching τ)) : WithTop α)) (mem_univ σ)
  · obtain ⟨σ, _, hσ⟩ := ForMathlib.MinTropical.exists_sum_eq univ_nonempty
      (fun τ : Equiv.Perm ι => trop (↑(matchingCost c (permMatching τ)) : WithTop α))
    rw [hσ, ← untrop_le_iff]
    exact WithTop.coe_le_coe.mpr (hM.2 _ (isPerfectMatching_permMatching σ))

/-- A finite matrix is nonsingular precisely when one permutation strictly beats all
other assignments. This cost form is convenient for proving lower bounds on factor width. -/
theorem not_isTropicallySingular_iff (c : ι × ι → α) :
    ¬ IsTropicallySingular (tropicalCostMatrix c) ↔
      ∃ σ : Equiv.Perm ι, ∀ τ : Equiv.Perm ι, τ ≠ σ →
        ∑ i, c (i, σ i) < ∑ i, c (i, τ i) := by
  let cost (σ : Equiv.Perm ι) := ∑ i, c (i, σ i)
  let f (σ : Equiv.Perm ι) := trop (cost σ : WithTop α)
  have he : (tropicalCostMatrix c).permanent = ∑ σ, f σ := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    simp only [Matrix.transpose_apply, prod_eq_cost, matchingCost_permMatching, f, cost]
  obtain ⟨σ, _, hs⟩ := ForMathlib.MinTropical.exists_sum_eq univ_nonempty f
  have low (τ : Equiv.Perm ι) : cost σ ≤ cost τ := by
    have h := ForMathlib.MinTropical.sum_le_of_mem f (mem_univ τ)
    rw [hs] at h
    exact WithTop.coe_le_coe.mp (untrop_le_iff.mpr h)
  simp only [IsTropicallySingular, he, hs, prod_eq_cost, matchingCost_permMatching, f, cost,
    trop_inj_iff, WithTop.coe_eq_coe]
  constructor
  · exact fun h => ⟨σ, fun τ hn => (low τ).lt_of_ne fun e => h ⟨τ, σ, hn, e.symm, rfl⟩⟩
  · rintro ⟨π, hp⟩ ⟨u, v, huv, hu, hv⟩
    have eq (t : Equiv.Perm ι) (ht : cost t = cost σ) : t = π := by
      by_contra h
      exact (hp t h).not_ge (ht.le.trans (low π))
    exact huv ((eq u hu).trans (eq v hv).symm)

variable {n : ℕ}

/-- The Hungarian method computes the tropical determinant of an integer cost matrix. -/
theorem permanent_eq_hungarian (c : Fin n × Fin n → ℤ) :
    (tropicalCostMatrix c).permanent =
      trop (↑(matchingCost c (hungarian c).matching) : WithTop ℤ) :=
  permanent_eq_matchingCost (hungarian_correct c).1

/-- Singularity is witnessed by a perfect matching different from the one returned by the
Hungarian method but with the same total cost. -/
theorem isTropicallySingular_iff_hungarian (c : Fin n × Fin n → ℤ) :
    IsTropicallySingular (tropicalCostMatrix c) ↔
      ∃ M, IsPerfectMatching (fun _ => true) M ∧ M ≠ (hungarian c).matching ∧
        matchingCost c M = matchingCost c (hungarian c).matching := by
  simp only [IsTropicallySingular, prod_eq_cost, permanent_eq_hungarian, trop_inj_iff,
    WithTop.coe_eq_coe]
  obtain ⟨π, hπ⟩ := exists_eq_permMatching (hungarian_correct c).1.1
  constructor
  · rintro ⟨σ, τ, hne, hσ, hτ⟩
    by_cases h : permMatching σ = (hungarian c).matching
    · refine ⟨_, isPerfectMatching_permMatching τ, fun ht => hne ?_, hτ⟩
      apply Equiv.ext
      intro i
      exact mem_permMatching.mp ((ht.trans h.symm) ▸
        (show (i, τ i) ∈ permMatching τ from mem_permMatching.mpr rfl))
    · exact ⟨_, isPerfectMatching_permMatching σ, h, hσ⟩
  · rintro ⟨M, hM, hne, heq⟩
    obtain ⟨σ, rfl⟩ := exists_eq_permMatching hM
    exact ⟨σ, π, fun h => hne (h ▸ hπ.symm), heq, congrArg (matchingCost c) hπ.symm⟩

-- The empty assignment is unique, whereas two zero-cost jobs can swap workers.
private example (c : Fin 0 × Fin 0 → ℤ) : ¬ IsTropicallySingular (tropicalCostMatrix c) := by
  rintro ⟨σ, τ, hne, _⟩
  exact hne (Subsingleton.elim σ τ)

private example : IsTropicallySingular (tropicalCostMatrix (fun _ : Fin 2 × Fin 2 => (0 : ℤ))) := by
  refine ⟨1, Equiv.swap 0 1, ?_, ?_, ?_⟩
  · intro h
    have := DFunLike.congr_fun h 0
    simp at this
  all_goals
    rw [prod_eq_cost, permanent_eq_hungarian]
    simp [matchingCost]

end Cslib.Algorithms.Lean.Assignment
