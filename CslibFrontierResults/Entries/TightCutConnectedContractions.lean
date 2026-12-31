/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TightCutMatching

/-!
# Connected edge-covered contractions across a tight cut
-/

register_result "schrijver-tight-cut-connected-contractions" where
  title := "Tight-cut contraction preserves connectivity and edge coverage by perfect matchings"
  topic := "combinatorics"
  sources := [
    { paper := Schrijver2003,
      theorem := "Preservation observation in the proof of Corollary 37.2a",
      locator := "Springer 2003, Vol. A, Chapter 37, §37.2, printed p. 611 \
        (proof of Corollary 37.2a)" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.connected_edge_covered_contractShore_of_isTightCut
  ]
  review := .recorded
  reviewNote := "Author checked printed pp. 609–611 in the local Springer 2003 PDF. \
    The independent Luna scout run 20261231-071349-859773-scout recorded a six-point \
    primary-source check based on extracted text from those pages. Page rendering was \
    unavailable to the scout, so its inspection was limited to the extracted text."
  scope := "Covers only the preservation of connectivity and matching-coveredness when the \
    proof contracts both shores of a chosen nontrivial tight cut in a finite connected \
    matching-covered graph. The source permits parallel edges in the input. Lean takes \
    simple input and uses its unordered vertex pairs as edge IDs. Each nonempty shore \
    becomes one vertex, loops are deleted, and parallel edges retain distinct IDs in \
    the multigraph output. The simple graph on the actual contracted vertex set tests \
    connectivity, while coverage quantifies over multigraph edges. The source requires \
    an odd cut met exactly once by every perfect matching. Lean's tightness predicate \
    requires the same crossing condition with no separate oddness hypothesis. It holds \
    vacuously in the absence of a perfect matching. \
    Lean allows infinite simple input and trivial shores. For a connected edgeless input \
    both contractions have a single vertex, and coverage is vacuous despite the absence \
    of a perfect matching. The dimension formula and the rest of Corollary 37.2a are \
    outside this entry's scope."
