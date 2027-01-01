/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Approximation.MaxCut.ExactAndThreshold

/-!
# Collected results: Max-Cut `(1, 1)`-approximation and `(β, β)`-hardness (O'Donnell §7.3, §7.5)
-/

register_result "odonnell-max-cut-exact-approx" where
  title := "Polynomial-time (1, 1)-approximation and bipartiteness decision for Max-Cut"
  topic := "approximation algorithms"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.14 (efficient (1, 1)-approximation algorithm for Max-Cut)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 197" }
  ]
  theorems := [
    Cslib.Complexity.SimpleMaxCut.computableInPolyTime_bipartiteCut,
    Cslib.Complexity.SimpleMaxCut.card_interedges_bipartiteCut_eq_of_bipartite,
    Cslib.Complexity.GapSimpleMaxCut_one_mem_PromiseP,
    Cslib.Complexity.bipartite_simpleMaxCut_mem_P
  ]
  scope := "All binary-encoded simple graphs `G : Cslib.Complexity.Graph` under `encGraph`. \
    Compresses declared vertices into a Unique-Games(2) flip instance and runs polynomial-time \
    label propagation (`UniqueGames.Propagation`) to output an explicit cut `bipartiteCut G` \
    crossing every edge whenever `maxCut G = G.induced.edgeFinset.card`, and decides both \
    `GapSimpleMaxCut 1 s ∈ PromiseP encGraph` and exact bipartiteness in `P encGraph`."

register_result "odonnell-maxcut-e3lin-beta-hardness" where
  title := "NP-hardness of (β, β)-approximating Max-E3-Lin and Max-Cut for every β ∈ (1/2, 1)"
  topic := "hardness of approximation"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 7.34 ((β, β)-approximating Max-E3-Lin and Max-Cut is NP-hard \
        for β ∈ (1/2, 1))",
      locator := "arXiv:2105.10386v1, §7.3, printed p. 189" }
  ]
  theorems := [
    Cslib.Complexity.GapExactThreeLin_npHard_of_mem_Ioo,
    Cslib.Complexity.ExactThreeLinThreshold_npHard,
    Cslib.Complexity.P_eq_NP_of_maxExactThreeLin_beta_approx,
    Cslib.Complexity.GapSimpleMaxCut_npHard_of_mem_Ioo,
    Cslib.Complexity.SimpleMaxCutThreshold_npHard,
    Cslib.Complexity.P_eq_NP_of_simpleMaxCut_beta_approx
  ]
  scope := "All real thresholds `β ∈ (1 / 2, 1)`. Establishes gap NP-hardness, fixed-threshold \
    `(β, β)`-distinguishing NP-hardness, and `P = NP` from any deterministic \
    polynomial-time `(β, β)`-approximation algorithm for both distinct-variable Max-E3-Lin \
    (`GapExactThreeLin`) and unweighted simple Max-Cut on simple graphs only (`GapSimpleMaxCut`, \
    via constant-ratio disjoint even-clique padding)."
