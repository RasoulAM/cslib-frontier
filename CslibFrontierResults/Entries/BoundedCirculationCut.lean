/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.MaxFlow.BoundedCirculationCut

/-!
# Bounded circulation feasibility and rounding

`Schrijver2003` is the bibliographic key for the print volume. The locators identify the
electronic edition used for the independent source check.
-/

register_result "schrijver-integral-bounded-circulation-cut" where
  title := "Hoffman's cut criterion for signed integral circulation bounds"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 11.2 (Hoffman's circulation theorem)",
      locator := "Springer-Verlag electronic edition (© 2004, ISBN 3-540-20456-3), \
        Vol. A, §11.2, printed p. 171, condition (11.4)" }
  ]
  theorems := [Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork.exists_bounded_circulation_iff]
  review := .agentReviewed
  reviewNote := "Independent agent va-scout-a6e51b checked commit \
    148c569daaf9c47b2532e2455811675a1fbe37a7 against extracted text from the electronic \
    edition in the locator. The six-point check and its definition locators are in \
    manual/sources/schrijver-bounded-circulation-cut.md#schrijver-bounded-circulation-cut."
  scope := "This is the integral specialization of (11.4). It assumes compatible signed integer \
    bounds on a finite arc index type over finite ambient vertices and concludes existence of an \
    integer circulation. Entering and leaving sums use the corresponding ordered endpoint \
    functions. The two functions retain parallel arcs and loops, as allowed in Section 3.2. \
    Necessity uses conservation across the cut. Sufficiency uses the existing indexed max-flow \
    min-cut theorem with lower-bound shifting and two fresh terminals. The general real-bound \
    case of Theorem 11.2 is outside this correspondence."

register_result "schrijver-circulation-floor-ceil" where
  title := "Floor and ceiling rounding of a real circulation"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Corollary 11.2a",
      locator := "Springer-Verlag electronic edition (© 2004, ISBN 3-540-20456-3), \
        Vol. A, §11.2, printed p. 172" }
  ]
  theorems := [Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork.exists_circulation_floor_ceil]
  review := .agentReviewed
  reviewNote := "Independent agent va-scout-a6e51b checked commit \
    148c569daaf9c47b2532e2455811675a1fbe37a7 against extracted text from the electronic \
    edition in the locator. The six-point check and its definition locators are in \
    manual/sources/schrijver-bounded-circulation-cut.md#schrijver-bounded-circulation-cut."
  scope := "For a real circulation on a finite indexed digraph, the integer circulation lies \
    between the input's floor and ceiling on every original arc. The proof instantiates the \
    integral specialization of (11.4) with those bounds and derives its cut inequalities from \
    conservation of the real input. The correspondence concerns circulation rounding."
