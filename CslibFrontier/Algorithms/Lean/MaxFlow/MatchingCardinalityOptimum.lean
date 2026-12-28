/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.MatchingCardinalityHull
import Mathlib.Data.Finset.Max

/-!
# Linear optimization over sparse partial assignments

This independent formulation gives the exact feasibility threshold for attaining a fractional
optimum by a size-`k` bipartite matching. It serves the rectangular and sparse weighted matching
direction in `roadmap/algorithms.md` (Chapters 17–18, flows and matching).

## Main results

* `bipartiteMatching_card_ge_iff_exists_isGreatest` characterizes integral attainment.

## References

* `bipartiteMatching_correct` in `BipartiteMatching.lean`.
* The fixed-cardinality hull and nonemptiness criterion in `MatchingCardinalityHull.lean`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset

/-- The maximum matching has at least `k` edges exactly when some size-`k` matching
attains the greatest objective value on the fractional slice of total weight `k`. -/
theorem bipartiteMatching_card_ge_iff_exists_isGreatest {m n : ℕ}
    (G : Fin m × Fin n → Bool) (k : ℕ) (objective : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ) :
    k ≤ (bipartiteMatching G).matching.card ↔
      ∃ M, IsMatching G M ∧ M.card = k ∧
        IsGreatest (objective '' {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)})
          (objective (matchingIndicator M)) := by
  have hmax := (bipartiteMatching_correct G).1
  constructor
  · intro hk
    obtain ⟨N, hsub, hcard⟩ := exists_subset_card_eq hk
    obtain ⟨hedge, hleft, hright⟩ := hmax.1
    have hN : IsMatching G N :=
      ⟨fun e he => hedge e (hsub he),
        fun u v₁ v₂ h₁ h₂ => hleft u v₁ v₂ (hsub h₁) (hsub h₂),
        fun u₁ u₂ v h₁ h₂ => hright u₁ u₂ v (hsub h₁) (hsub h₂)⟩
    let candidates := univ.filter fun M : Finset (Fin m × Fin n) => IsMatching G M ∧ M.card = k
    have mem_candidates (M) : M ∈ candidates ↔ IsMatching G M ∧ M.card = k := by
      simp [candidates]
    obtain ⟨M, hM, hbest⟩ := exists_max_image candidates
      (fun M => objective (matchingIndicator M)) ⟨N, (mem_candidates N).mpr ⟨hN, hcard⟩⟩
    rcases (mem_candidates M).mp hM with ⟨hmatching, hsize⟩
    have hvertex : matchingIndicator M ∈ matchingIndicator '' {N | IsMatching G N ∧ N.card = k} :=
      ⟨M, ⟨hmatching, hsize⟩, rfl⟩
    rw [matchingPolytope_cardinality_eq_convexHull]
    refine ⟨M, hmatching, hsize, ⟨_, subset_convexHull ℝ _ hvertex, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine convexHull_min ?_ (convex_halfSpace_le objective.isLinear _) hx
    rintro _ ⟨N, hN, rfl⟩
    exact hbest N ((mem_candidates N).mpr hN)
  · rintro ⟨M, _, _, hopt⟩
    obtain ⟨x, hx, _⟩ := hopt.1
    obtain ⟨N, hN, hsize⟩ := (matchingPolytope_cardinality_nonempty_iff G k).mp ⟨x, hx⟩
    exact hsize ▸ hmax.2 N hN

end Cslib.Algorithms.Lean.MaxFlow
