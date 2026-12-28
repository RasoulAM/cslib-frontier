/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Linear

register_result "khanna-putterman-song-linear-msf-comparisons" where
  title := "The deterministic comparison complexity of minimum spanning forests is linear"
  topic := "graph algorithms"
  sources := [
    { paper := KhannaPuttermanSong2026,
      theorem := "Theorem 4.1",
      locator := "§4, p. 25 (T* defined in §1.1, p. 5); final.pdf at commit 0072335" }
  ]
  theorems := [
    Cslib.Query.exists_msf_program_countQueries_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KhannaPuttermanSong2026 final.pdf at commit 0072335 \
    (https://raw.githubusercontent.com/Louiealbp/DLMST/0072335/final.pdf, SHA-256 \
    540d35c93648a61f): verified Section 1.1 p. 5 [PDF p. 7], Section 2 p. 11 [PDF p. 13], and \
    Section 4 Theorem 4.1 p. 25 [PDF p. 27]. All 6 criteria pass: exact quantifier order for T*(m, \
    n) = O(m) in FreeM (LEQuery E) over finite multigraphs with distinct weights, with \
    running-time Theorem 1.1 / Corollary 4.2 kept open."
  scope := "One absolute constant C : ℕ such that for every finite multigraph \
    ends : E → Sym2 V with edge set S : Finset E (parallel edges, self-loops and disconnected \
    graphs allowed) there is a comparison program p : FreeM (LEQuery E) (Finset E), chosen \
    before the weights, that for every injective w : E → W into a linear order (W : Type) \
    returns Cslib.Multigraph.msf ends w S against LEQuery.keyOracle w with at most C * #S \
    comparisons on its path. Branches of p that no distinct-weight assignment reaches can be \
    pruned without changing the output, so a correct comparison tree of depth at most C * #S \
    exists: T*(m, n) = O(m) for the decision-tree model of p. 5, over multigraphs, which contain \
    the paper's simple graphs; free computation between comparisons as in that model. Distinct \
    weights as in §2 (p. 11). W : Type is no restriction: injective weights in any universe \
    induce, by LinearOrder.lift', an order on E with the same comparison answers, path and msf; \
    nor is injectivity on all of E, which can be taken to be the graph's edge set. No \
    tie-breaking corollary is registered. The word-sized natural-weight Word-RAM composition \
    (combining this bound with \
    Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSF_simpleGraph_isMST_spec in \
    Algorithms.WordRAM.MinimumSpanningForest.LinearTime) and that driver theorem itself remain \
    unregistered because their Program .standard statements assume word-sized natural weights \
    (Fits w e.weight) rather than an opaque-key comparison-only interface; the comparison-only \
    Theorem 1.1 / Corollary 4.2 running-time objective (and Remark 2.7's pointer-machine \
    realization) stays open in #8624."
