/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentHull

register_result "schrijver-bounded-transshipment-hull" where
  title := "Bounded transshipment hull with signed integral bounds"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 13.11",
      locator := "Section 13.2c, printed pp. 207–208, display (13.24)" }
  ]
  theorems := [Cslib.Matrix.TotalUnimodularity.bounded_transshipment_eq_convexHull]
  scope := "This generalizes Theorem 13.11 to signed bounds and arbitrary ambient vertices \
    with finitely many arc indices. When balances away from the endpoints vanish, the proof \
    reduces the balance equations to the finite subtype of endpoints. A nonzero balance \
    elsewhere makes both feasible sets empty. The printed theorem quantifies over integral \
    bounds and balances. Specializing to the source's finite vertex set and nonnegative bounds \
    gives the feasible set in (13.24), and the equality asserts that it is an integer polytope. \
    Section 5.15, printed p. 74, defines integer polyhedra by the convex hull of their integer \
    vectors. Section 3.2 describes arcs as a family of ordered pairs. Lean \
    uses a finite arc index with separate endpoint functions to retain parallel arcs. The \
    incoming-minus-outgoing incidence of (3.73) uses a zero column for a loop. Lean uses the \
    net-outflow incidence constructor with the endpoints exchanged. The set equality includes \
    empty feasible sets."
