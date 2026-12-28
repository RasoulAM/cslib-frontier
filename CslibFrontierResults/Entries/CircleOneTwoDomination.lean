/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.NPComplete

/-! # `NP`-completeness of `[1, 2]`-domination on circle graphs -/

register_result "circle-one-two-domination-np-complete" where
  title := "NP-completeness of [1, 2]-domination on circle graphs"
  topic := "NP-completeness"
  sources := [
    { paper := AlambardarMeybodiPoureidi2024,
      theorem := "Theorem 2",
      locator := "§3, pp. 18–22, Figs. 10–13, Lemmas 12–13" }
  ]
  theorems := [Cslib.Complexity.CircleOneTwoDomination_npComplete]
  corollaries := [
    Cslib.Complexity.CircleOneTwoDomination.mem_NP,
    Cslib.Complexity.polyTimeReducible_EUThreeSAT_CircleOneTwoDomination,
    Cslib.Complexity.CircleOneTwoDomination_npHard
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    AlambardarMeybodiPoureidi2024 (published DMTCS 26:3 #6 PDF, \
    dmtcs.episciences.org/articles/14343/download, SHA-256 b6ed78eda37533a7): verified §1.1 (pp. \
    2-3) and §3 Theorem 2, Figs. 10-13, and Lemmas 12-13 (pp. 18-22). \
    CircleOneTwoDomination_npComplete and its corollaries faithfully match Theorem 2 in the native \
    multi-tape NP model with general graph encoding. Pinned source: \
    https://dmtcs.episciences.org/articles/14343/download (Alambardar Meybodi and Poureidi, On [1, \
    2]-Domination in Interval and Circle Graphs, DMTCS vol. 26:3 #6, 2024, 24 pp.; SHA-256 \
    b6ed78eda37533a7)."
  scope := "An instance is a pair (graph, bound) encoded under encCircleOneTwoDomination \
    (encGraph for the undirected graph's vertex and edge lists, encNat for the binary target \
    bound k). Membership requires that graph.induced is a circle graph (IsCircleChordGraph, \
    admitting a discrete circle-chord placement) and that graph admits a [1, 2]-dominating \
    set D (every unselected declared vertex has 1 or 2 neighbors in D) of size at most k. \
    NP membership certifies a canonical chord placement in [0, 2|V|) and a selection bitmask. \
    NP-hardness certifies ComputableInPolyTime for the total guarded reduction from EUThreeSAT \
    (using reductionGraph and reductionBound on syntactically valid exact-three \
    distinct-variable formulas, and a fixed non-member on malformed inputs). The paper's \
    interval-graph algorithm (§2) is not formalized here. Positive and negative instance and \
    reduction witnesses are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/GraphAndCSP.lean."
