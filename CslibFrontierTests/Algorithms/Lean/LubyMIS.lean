/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.LubyMIS
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for Luby's randomized maximal independent set algorithm

Concrete runs of `CslibFrontier.Algorithms.Lean.LubyMIS`:

* phases of the path `0 - 1 - 2` under the identity ranking: vertex `0` joins and `1` drops, then
  `2` joins and nothing is live, so the chosen set `{0, 2}` is maximal while the intermediate
  `{0}` is not;
* on the triangle, every ranking finishes in one phase with exactly one chosen vertex;
* on the path `0 - 1 - 2 - 3`, the identity ranking keeps one of the three edges live, so a phase
  need not remove every edge; over all `24` rankings, exactly `2` live edges remain in total;
* the refined edge bound is exact on the triangle and gives a strict improvement on a triangle
  with a two-edge tail, where the identity ranking leaves the last edge alive;
* the support of the algorithm is nonempty and its outputs are maximal (nonvacuity of the Las
  Vegas statement), and an instance of the high-probability bound.
-/

namespace CslibFrontierTests.Algorithms.Lean.LubyMIS

open Cslib Cslib.Algorithms.Lean.LubyMIS SimpleGraph
open scoped ENNReal

/-- The identity ranking of `Fin n`. -/
def idRanking (n : ℕ) : Ranking (Fin n) := finCongr (Fintype.card_fin n).symm

/-! ### The path `0 - 1 - 2` -/

/-- Under the identity ranking, vertex `0` joins first. -/
example : (step (pathGraph 3) init (idRanking 3)).chosen = {0} := by decide

/-- Its neighbour `1` drops out and `2` stays live. -/
example : (step (pathGraph 3) init (idRanking 3)).live = {2} := by decide

/-- In the second phase `2` joins. -/
example :
    (step (pathGraph 3) (step (pathGraph 3) init (idRanking 3)) (idRanking 3)).chosen = {0, 2} := by
  decide

/-- After the second phase nothing is live. -/
example :
    (step (pathGraph 3) (step (pathGraph 3) init (idRanking 3)) (idRanking 3)).live = ∅ := by
  decide

/-- The final chosen set `{0, 2}` is a maximal independent set. -/
example : Maximal (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  have h := ((invariant_init (pathGraph 3)).step _ (idRanking 3)).step _ (idRanking 3)
  have hlive :
      (step (pathGraph 3) (step (pathGraph 3) init (idRanking 3)) (idRanking 3)).live = ∅ := by
    decide
  have hchosen :
      (step (pathGraph 3) (step (pathGraph 3) init (idRanking 3)) (idRanking 3)).chosen =
        {0, 2} := by
    decide
  rw [← hchosen]
  exact h.maximal_iff.2 hlive

/-- The intermediate chosen set `{0}` is independent but not maximal: `2` is still live. -/
example : ¬ Maximal (pathGraph 3).IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
  have h := (invariant_init (pathGraph 3)).step _ (idRanking 3)
  have hchosen : (step (pathGraph 3) init (idRanking 3)).chosen = {0} := by decide
  have hlive : (step (pathGraph 3) init (idRanking 3)).live = {2} := by decide
  rw [← hchosen, h.maximal_iff, hlive]
  decide

/-! ### The triangle and the path `0 - 1 - 2 - 3` -/

/-- On the triangle every ranking finishes in one phase, choosing exactly one vertex. -/
example : ∀ σ : Ranking (Fin 3), (step (⊤ : SimpleGraph (Fin 3)) init σ).live = ∅ ∧
    (step (⊤ : SimpleGraph (Fin 3)) init σ).chosen.card = 1 := by
  decide

/-- The triangle has three edges. -/
example : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide

/-- On the triangle, the two corrections exhaust the edge budget. The bound alone proves
that the sum of the surviving edge counts across all six rankings is zero. -/
example : ∑ σ : Ranking (Fin 3),
    liveEdges (⊤ : SimpleGraph (Fin 3)) (step ⊤ init σ) = 0 := by
  have h := four_mul_sum_liveEdges_step_add_le (⊤ : SimpleGraph (Fin 3)) init
  change 4 * ∑ σ : Ranking (Fin 3), liveEdges (⊤ : SimpleGraph (Fin 3)) (step ⊤ init σ) +
    24 + 12 ≤ 36 at h
  omega

/-- On the path `0 - 1 - 2 - 3`, which has three edges, the identity ranking keeps the edge
`{2, 3}` live: a phase need not finish. -/
example : liveEdges (pathGraph 4) init = 3 ∧
    liveEdges (pathGraph 4) (step (pathGraph 4) init (idRanking 4)) = 1 := by
  decide

/-- The counting form of edge removal on the path `0 - 1 - 2 - 3`, over all `24` rankings: only
the rankings `0 < 1 < 2 < 3` and `3 < 2 < 1 < 0` keep an edge, so `2` live edges remain in total,
against the bound `24 * 3 / 2 = 36` of `two_mul_sum_liveEdges_step_le`. -/
example : Fintype.card (Ranking (Fin 4)) = 24 ∧
    ∑ σ : Ranking (Fin 4), liveEdges (pathGraph 4) (step (pathGraph 4) init σ) = 2 := by
  decide

/-- An instance of `two_mul_sum_liveEdges_step_le`. -/
example : 2 * ∑ σ : Ranking (Fin 4), liveEdges (pathGraph 4) (step (pathGraph 4) init σ) ≤
    Fintype.card (Ranking (Fin 4)) * liveEdges (pathGraph 4) init :=
  two_mul_sum_liveEdges_step_le (pathGraph 4) init

/-! ### A triangle with a two-edge tail -/

private abbrev triangleTail : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v => (u.val < 3 ∧ v.val < 3) ∨ v.val = u.val + 1)

/-- The half bound is strict even though the identity ranking leaves the edge `{3, 4}` alive. -/
example :
    liveEdges triangleTail (step triangleTail init (idRanking 5)) = 1 ∧
    2 * ∑' t, ProbComp.eval (phase triangleTail init) t * (liveEdges triangleTail t : ℝ≥0∞) <
      liveEdges triangleTail init :=
  ⟨by decide, two_mul_expect_liveEdges_phase_lt triangleTail init (by decide)⟩

/-- The vertex degrees are `2, 2, 3, 2, 1` and the three triangle edges have overlap ratios
`1/3`, `1/4`, and `1/4`. Across the 120 rankings the resulting bound on the sum of the surviving
edge counts improves from 300 to 55. -/
example : ∑ σ : Ranking (Fin 5), liveEdges triangleTail (step triangleTail init σ) ≤ 55 := by
  let H := liveGraph triangleTail init.live
  have h := four_mul_sum_liveEdges_step_add_le triangleTail init
  dsimp only at h
  have hcard : Fintype.card (Ranking (Fin 5)) = 120 := by decide
  have he : liveEdges triangleTail init = 5 := by decide
  have hself : ∑ v, 120 / (H.degree v + 1) * H.degree v = 390 := by decide
  have hsum : ∑ v, ∑ u ∈ H.neighborFinset v,
      120 / (H.neighborFinset u ∪ H.neighborFinset v).card *
        (H.neighborFinset u ∩ H.neighborFinset v).card = 200 := by decide
  rw [hcard, he, hself, hsum] at h
  exact (show ∀ k : ℕ, 4 * k + 2 * 390 + 200 ≤ 2 * (120 * 5) → k ≤ 55 by omega) _ h

/-! ### The algorithm -/

/-- The Las Vegas statement is not vacuous: some output exists, and it is maximal. -/
example : ∃ S ∈ (ProbComp.eval (lubyMIS (pathGraph 3) (Fintype.card (Fin 3)))).support,
    Maximal (pathGraph 3).IsIndepSet (S : Set (Fin 3)) := by
  obtain ⟨S, hS⟩ := ProbComp.support_nonempty (lubyMIS (pathGraph 3) (Fintype.card (Fin 3)))
  rw [← ProbComp.support_eval] at hS
  exact ⟨S, hS, maximal_of_mem_support_lubyMIS _ le_rfl hS⟩

/-- On the triangle (`|E| = 3 ≤ 2 ^ 2`), four phases succeed with probability at least `1/2`. -/
example : 1 - (2 ^ 1 : ℝ≥0∞)⁻¹ ≤
    (ProbComp.eval (lubyMIS (⊤ : SimpleGraph (Fin 3)) (2 + 1 + 1))).toOuterMeasure
      {S | Maximal (⊤ : SimpleGraph (Fin 3)).IsIndepSet (S : Set (Fin 3))} :=
  one_sub_le_toOuterMeasure_maximal_lubyMIS (⊤ : SimpleGraph (Fin 3)) (m := 2) (by decide) 1

/-- Non-vacuous high-probability failure bound on a nonempty graph (`Fin 3`), where the RHS is
the finite bound `3⁻¹ < ⊤`. -/
example :
    (ProbComp.eval
        (lubyMIS (⊤ : SimpleGraph (Fin 3))
          ((1 + 2) * Nat.clog 2 (Fintype.card (Fin 3)) + 1))).toOuterMeasure
      {S | ¬ Maximal (⊤ : SimpleGraph (Fin 3)).IsIndepSet (S : Set (Fin 3))} ≤
        ((Fintype.card (Fin 3) : ℝ≥0∞) ^ 1)⁻¹ ∧
      ((Fintype.card (Fin 3) : ℝ≥0∞) ^ 1)⁻¹ = (3 : ℝ≥0∞)⁻¹ :=
  ⟨toOuterMeasure_not_maximal_lubyMIS_le_inv_pow (⊤ : SimpleGraph (Fin 3)) 1, by simp⟩

end CslibFrontierTests.Algorithms.Lean.LubyMIS
