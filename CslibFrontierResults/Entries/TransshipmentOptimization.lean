/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentOptimization

register_result "schrijver-bounded-transshipment-integral-optimum" where
  title := "Integral attainment of real linear costs for bounded transshipments"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Corollary derived from Theorem 13.11 and the linear \
        optimization property of integer polyhedra",
      locator := "Section 13.2c, printed pp. 207–208, display (13.24), and Section 5.15, \
        printed p. 74" }
  ]
  theorems := [Cslib.Matrix.TotalUnimodularity.exists_integral_minimizer_bounded_transshipment]
  scope := "Theorem 13.11 supplies integrality of the bounded transshipment polytope. Lean \
    uses its signed-bound generalization, allowing negative integral lower and upper bounds \
    in place of the nonnegative bounds in the source setup. The source uses a finite vertex \
    set. Lean applies the hull theorem on arbitrary ambient vertices with finitely many arc \
    indices. The hull proof reduces to the finite subtype of arc endpoints. A real feasible flow \
    forces zero balance at all other vertices. Separate endpoint maps retain parallel arcs, \
    and passing the head before the tail to signedIncidence gives net inflow, with zero incidence \
    for a loop. \
    As in Section 5.15, a minimum among the finitely many integral feasible flows also minimizes \
    the real linear objective over their convex hull."
