# Tight-cut affine dimension source check

<a id="schrijver2003"></a>
## schrijver2003

Independent non-author AI check by Luna (`va-scout-21e684`), run `20261231-205631-138172-scout`, recorded on 2026-12-31.
The source findings below cover the cited matching result and its definitions.

**Edition and source access.**
I inspected the coordinator-provided `pdftotext -layout` extraction.
Its front matter identifies Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Volumes A–C, Springer-Verlag, ©2004, ISBN 3-540-20456-3 (also lists print-edition ISBN 3-540-44389-4).
The extraction contains §25.1, printed p. 438, and §37.1, printed pp. 609–610.

- §25.1, p. 438, defines the perfect matching polytope as the convex hull of incidence vectors of perfect matchings in the real vector space indexed by the edges.
- §37.1, p. 609, defines the edge set E₀ as the edges covered by some perfect matching and calls the resulting graph matching-covered when every edge belongs to at least one perfect matching.
  It defines an odd cut as the cut of a vertex set with odd cardinality, and a tight cut as an odd cut intersected exactly once by every perfect matching.
  It defines the quotient graph G/U by contracting the vertex set U, with contracted edges treated as a subset of original edges.
- §37.1, p. 610, Theorem 37.1 (equation 37.2) gives the two-contraction dimension formula.
  Its proof states that a vector belongs to the original polytope iff its projections belong to both contracted polytopes, and that the projection onto the cut has dimension one less than the number of cut edges.

**Independent definition supplement.**
Luna (`va-scout-65290a`), run `20261231-213049-237886-scout`, checked commit `61aee66f50fc8dd2b3bf5e18333d036d75340dbb` against the same electronic edition’s extracted text.
In §3.1, printed p. 16, the source allows loops and parallel edges in the edge family and excludes both for simple graphs.
Lean starts with a finite simple graph and contracts by discarding loops while retaining original edge IDs, which can have parallel contracted endpoints.
On printed p. 23, a perfect matching is a set of disjoint edges covering every vertex.
Lean uses Mathlib’s perfect matching predicate on the input and requires exactly one surviving incident edge at each contracted vertex.

**Lean correspondence and boundary.**
At immutable commit `051598296e20b4a72f600efb9964758b5328a798`, `TightCutAffineDimension.lean` defines `perfectMatchingVectors` (line 62) and `contractedPerfectMatchingVectors` (line 69), and `finrank_perfectMatching_of_isTightCut` (line 398) proves the affine-span version of (37.2).
The definitions in `TightCutMatching.lean` make `IsTightCut` mean exactly one crossing edge for each perfect matching and `IsContractedPerfectMatching` require edge containment plus unique incident-edge coverage.

The Lean theorem requires finite vertices, a tight cut, edge coverage, and a nonempty cut.
It does **not** assume connectedness or separately state oddness: with a perfect matching, the crossing-edge condition forces each shore odd; with no perfect matching, tightness is vacuous, but edge coverage and nonempty cut rule out that vacuity.
Singleton shores are allowed.
The Lean input is simple, while contraction uses original edge IDs and can retain parallel edges; Schrijver permits parallel input edges.
The six-cycle witness supplies a nontrivial finite example.

**Six policy answers:** (1) adversary/resource: N/A; (2) randomness: N/A; (3) proved object: dimension of the perfect-matching polytope, represented by affine span of incidence generators; (4) quantifiers/parameters: finite graph, all perfect matchings, tight cut, edge coverage, nonempty cut; (5) assumptions: none beyond these hypotheses; (6) deviations: finite simple input, affine-span formulation, explicit nonempty-cut premise, and original-edge-ID multigraph contractions.

**Limit:** source inspection is from extracted text, not a fresh visual PDF inspection.
No edits or builds were made.
