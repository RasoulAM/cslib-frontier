/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.BranchAndBound.Basic

/-!
# Collected results: General branch-and-bound certificate tree size and hardness bounds
-/

register_result "branch-and-bound-rank-le-hardness" where
  title := "Branch-and-bound rank lower bounds branch-and-bound hardness"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemma 1",
      locator := "§2, Lemma 1, p. 7 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.BBrank_le_BBhardness
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Dey, Dubey, \
    and Molinaro arXiv:2103.09807v2 (SHA-256 12964b7ec923eda9), Section 2, Definitions 1-3 (pp. \
    6-7) and Lemma 1 (p. 7). Verified BBrank_le_BBhardness and all underlying tree/pruning \
    definitions match Definition 1 and Lemma 1 while cleanly generalizing from polytopes to \
    bounded sets P in R^n; scope accurately excludes Sections 4.1-7."
  scope := "Generalizes Dey–Dubey–Molinaro Lemma 1 from polytopes to arbitrary bounded sets \
    P ⊆ ℝⁿ in the abstract integral split-disjunction certificate-tree model (BBTree.size counts \
    all tree nodes; BBTree.Solves matches Definition 1's three-clause pruning condition on \
    bounded sets). For every bounded P, exhibits a linear objective c with BBrank P ≤ \
    BBminSize P c ≤ BBhardness P (all valued in ℕ∞). Covers the §2 framework lemma; the paper's \
    downstream exponential lower-bound constructions (§§4.1–7) are not formalized here."

register_result "branch-and-bound-affine-reduction" where
  title := "Monotonicity and integral affine hardness transfer for general branch-and-bound trees"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemmas 4–6 and Corollaries 2–4",
      locator := "§3, Lemma 4 and Corollary 2, p. 8; Lemma 5, pp. 8–9; Corollaries 3–4, p. 9; \
        Lemma 6, pp. 9–10 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.BBTree.eval_mono,
    Cslib.Algorithms.BranchAndBound.BBdepth_mono,
    Cslib.Algorithms.BranchAndBound.affine_simulation,
    Cslib.Algorithms.BranchAndBound.BBhardness_affine_le,
    Cslib.Algorithms.BranchAndBound.BBdepth_affine_le,
    Cslib.Algorithms.BranchAndBound.BBrank_affine_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    DeyDubeyMolinaro2023 (arXiv:2103.09807v2, 19 Jan 2022, SHA-256 12964b7ec923eda9, §2 \
    Definitions 1-3 pp. 6-7 and §3 Lemmas 4-6 & Corollaries 2-4 pp. 8-10). Verified all six \
    theorems and opened BBTree/IntegralAffineMap/ENat complexity definitions match the source \
    lemmas and exact page locators, generalizing cleanly from polytopes to arbitrary sets."
  scope := "Generalizes §3 of Dey–Dubey–Molinaro from polytopes to arbitrary sets P ⊆ ℝⁿ, T ⊆ ℝᵐ \
    under integral affine maps f(x) = C x + d, using ℕ∞-valued BBdepth, BBrank, and BBhardness \
    (so infeasible or unbounded instances yield ⊤ and boundedness hypotheses are no longer needed \
    for BBdepth_mono, BBhardness_affine_le, BBdepth_affine_le, or BBrank_affine_le). \
    BBhardness_affine_le drops the implied integer-infeasibility of P (derived from f(P) ∩ ℤᵐ = ∅ \
    via f.isIntegerPoint_eval), and BBdepth_mono and BBdepth_affine_le hold for all x : Fin n → ℝ. \
    Covers the §3 reduction framework; concrete Flipping, Embedding, Duplication reductions and \
    exponential lower-bound instances (§§4.1–7) are not formalized here."

register_result "branch-and-bound-generalized-dadush-tiwari" where
  title := "Helly-based leaf and tree-size lower bound for branch-and-bound infeasibility proofs \
    (Generalized Dadush–Tiwari Lemma)"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemma 7 (Generalized Dadush–Tiwari Lemma)",
      locator := "§4, Lemma 7, p. 11 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.helly_infeas_leaf_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    DeyDubeyMolinaro2023 (arXiv:2103.09807v2, 19 Jan 2022, SHA-256 12964b7ec923eda9, §4 Lemma 7 \
    Generalized Dadush-Tiwari Lemma, p. 11). Verified helly_infeas_leaf_lower_bound proves 0 < n, \
    D.card <= n * t.numLeaves, and 2 * (D.card : R) / (n : R) - 1 <= (t.size : R) over finite \
    intersections of convex sets, faithfully generalizing Lemma 7."
  scope := "Generalizes Lemma 7 of Dey–Dubey–Molinaro (itself generalizing the Helly-based \
    branching lower bound of Dadush and Tiwari, CCC 2020) from polytopes to finite intersections \
    ⋂₀ C_P of arbitrary convex sets in ℝⁿ. Proves 0 < n, D.card ≤ n * t.numLeaves, and \
    2 * D.card / n - 1 ≤ t.size for every integral split-disjunction certificate tree t \
    certifying integer-infeasibility of ⋂₀ C_P when dropping any constraint in a critical \
    subfamily D ⊆ C_P restores integer feasibility. Covers the §4 framework lemma; the packing, \
    set-cover, cross-polytope, smoothed cross-polytope, and TSP lower bounds (§§4.1–7) are not \
    formalized here."
