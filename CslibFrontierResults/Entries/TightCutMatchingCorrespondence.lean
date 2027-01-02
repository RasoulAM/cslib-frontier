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
# Fixed-edge perfect matching correspondence across a tight cut
-/

register_result "beckenbach-hatzel-wiederrecht-tight-cut-matching-correspondence" where
  title := "Fixed-edge perfect matching correspondence across a tight cut"
  topic := "combinatorics"
  sources := [
    { paper := BeckenbachHatzelWiederrecht2019,
      theorem := "Fixed-edge projection and gluing in the proof of Proposition 1.8",
      locator := "arXiv:1812.05461v3, §1.2, printed pp. 6–7 (proof of Proposition 1.8)" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.nonempty_perfectMatchingAdjEquiv_of_isTightCut
  ]
  review := .recorded
  reviewNote := "The author checked the arXiv title and version record and extracted PDF text \
    for §1.1 and Definitions 1.2, 1.4, 1.5 and 1.7 and the proof of Proposition 1.8 \
    (printed pp. 3–7)."
  scope := "The proof projects each perfect matching through both contractions and glues two \
    perfect matchings that select images of the same original crossing edge. The entry fixes \
    that edge in the correspondence and covers only this part of the proof. There is no \
    algorithmic resource bound, adversary, randomness or security claim. The paper defines \
    finite hypergraphs and works in a matching-covered setting. Definition 1.4 requires \
    connectedness, a nonempty edge set and coverage of every edge by some perfect matching. \
    Definition 1.5 presents tightness for matching-covered uniformable hypergraphs, and \
    Proposition 1.8 assumes a perfect matching and a tight cut. Lean takes simple 2-uniform input \
    on an arbitrary vertex type and drops the three matching-covered requirements. In a finite \
    loopless 2-uniform graph or contraction with vertex set V, disjoint matching edges each \
    cover two vertices. A spanning matching therefore has |V|/2 edges and is maximum, so it \
    meets Definition 1.2's maximum-cardinality requirement for a perfect matching. The conditions \
    u ∈ S and v ∉ S make both shores nonempty. Contracting Sᶜ retains S, and contracting S \
    retains Sᶜ. Both contractions use the original unordered pair as the ID for its image, \
    preserving distinct parallel edges. Tightness is the same unique-crossing condition. Lean \
    permits a graph with no perfect matching, in which case tightness is vacuous and both sides \
    of the equivalence are empty. Adjacency of the endpoints follows from any inhabitant, so \
    the correspondence also covers empty fibers for absent or unusable edges. The product count \
    is a derived consequence."
