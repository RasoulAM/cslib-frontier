/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TightCutAffineDimension

/-!
# Affine dimension across a tight cut

`Schrijver2003` is the bibliographic key for the print volume. The locator identifies the
electronic edition used for the source check. The author also checked the definitions of
parallel edges and perfect matchings in §3.1, printed pp. 16 and 23, of that edition.
-/

register_result "schrijver-tight-cut-affine-dimension" where
  title := "The two-contraction formula for the dimension of a perfect matching polytope"
  topic := "combinatorics"
  sources := [
    { paper := Schrijver2003,
      theorem := "Theorem 37.1, equation (37.2)",
      locator := "Springer-Verlag electronic edition (© 2004, ISBN 3-540-20456-3), \
        Vol. A, Chapter 37, §37.1, printed p. 610" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.finrank_perfectMatching_of_isTightCut
  ]
  review := .agentReviewed
  reviewNote := "Independent agent va-scout-21e684 checked Lean commit \
    051598296e20b4a72f600efb9964758b5328a798 against extracted text from the electronic \
    edition in the locator. The six-point record is in the repository at \
    manual/sources/schrijver-tight-cut-affine-dimension.md#schrijver2003. \
    The scout checked the polytope in \
    §25.1 (printed p. 438) and edge coverage, odd and tight cuts, contraction, and the formula in \
    §37.1 (printed pp. 609–610). Independent agent va-scout-65290a checked the graph and \
    perfect matching definitions in §3.1 (printed pp. 16 and 23) at commit \
    61aee66f50fc8dd2b3bf5e18333d036d75340dbb. Both checks used extracted text."
  scope := "Covers equation (37.2) for finite simple input and a nonempty tight cut. Each edge \
    belongs to some perfect matching, and every perfect matching uses exactly one crossing \
    edge. The explicit nonempty cut premise is equivalent to existence of a perfect matching \
    given these conditions and makes both shores nonempty. Such a matching pairs all but \
    one vertex of each shore internally, which gives the source's oddness requirement. \
    Singleton shores and disconnected inputs are allowed. Contraction deletes loops and \
    retains the original edge IDs of parallel edges. The affine span of real incidence \
    vectors gives the dimension of their convex hull, and the equation is written with the \
    cut cardinality added to the left in natural numbers. The source permits parallel \
    input edges. The empty-polytope case and the subsequent brick decomposition are outside \
    the entry's scope."
