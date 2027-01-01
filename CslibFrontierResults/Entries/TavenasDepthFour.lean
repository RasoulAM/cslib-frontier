/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.TavenasDepthFour

register_result "tavenas-depth-four-determinant" where
  title := "Tavenas: tight depth-four determinant bounds with restricted multiplication fan-in"
  topic := "algebraic complexity"
  sources := [
    { paper := Tavenas2015,
      theorem := "Corollary 3",
      locator := "arXiv:1304.5777v2, Section 7, PDF p. 14" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.det_depthFour_tight
  ]
  scope := "Over any nontrivial commutative ring, the formal n by n determinant admits \
    homogeneous depth-four circuits of size 2^O(sqrt(n) log n) with both product fan-ins \
    O(sqrt(n)). The matching lower bound holds if every top product has fan-in O(sqrt(n)) \
    or every bottom product has fan-in Omega(sqrt(n)). Neither lower-bound case requires \
    syntactic homogeneity. The paper invokes its homogeneous Theorem 3 for the second case. \
    Here the degree bound on the output alone suffices. Bottom products count variable \
    occurrences, sums carry scalar weights, and size counts gates excluding variable inputs."
