/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.HyperplaneSeparation
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetComplexity

/-!
# Collected results: hyperplane separation and facet extension complexity

Registers two extended-formulation endpoints across
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.HyperplaneSeparation`,
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension`, and
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetComplexity`:

* `fiorini-hyperplane-separation`: Fiorini's hyperplane separation lower bound on nonnegative
  factorizations and nonnegative rank ([Rothvoss2017], Section 2, Lemma 5, pp. 6-7), with the
  polytope extended-formulation bounds (combining Lemma 5 with Yannakakis's factorization theorem)
  as corollaries.
* `fmptw-facet-extension-complexity`: the full three-way `(i) <-> (ii) <-> (iii)` equivalence of
  [FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3, pp. 8-9] proved in
  `FacetExtension.lean` (authored by Phillipp Schoppmann, building on the `(i) <-> (iii)`
  equivalence in `ExtendedFormulation.lean`), paired with the `ℕ∞`-valued `facetExtensionComplexity`
  equalities and valid-inequality lower bounds added in `FacetComplexity.lean` as corollaries.

## References

* Christian Reitwiessner and Samuel Schlesinger, `CslibFrontierResults.Registry`
* Phillipp Schoppmann,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension`
* Erik Demaine and Samuel Schlesinger,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction`
* [Rothvoss2017], Section 2, Lemma 5 (pp. 6-7, `arXiv:1311.2369v4`)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1, Theorem 3 (pp. 8-9, `arXiv:1111.0837v4`)
-/

open Cslib.ForMathlib in
register_result "fiorini-hyperplane-separation" where
  title := "Fiorini hyperplane separation lower bound for nonnegative rank and extension complexity"
  topic := "combinatorial optimization"
  sources := [
    { paper := Rothvoss2017,
      theorem := "Lemma 5",
      locator := "Section 2, pp. 6-7 (arXiv:1311.2369v4)" }
  ]
  theorems := [
    frobeniusInner_le_of_hasNonnegFactorization,
    frobeniusInner_le_of_nonnegRank_le,
    frobeniusInner_div_le_of_nonnegRank_le,
    frobeniusInner_le_of_forall_rectangle
  ]
  corollaries := [
    frobeniusInner_slackMatrix_le_of_hasExtendedFormulation,
    frobeniusInner_slackMatrix_div_le_of_hasExtendedFormulation
  ]
  review := .recorded
  scope := "Over any linearly ordered field K and finite index types mu, nu, for matrices \
    W, S : Matrix mu nu K, 0 <= B with S i j <= B everywhere, and alpha : K: if every \
    combinatorial rectangle supported in supp(S) satisfies frobeniusInner W rec.toMatrix <= alpha \
    (or every combinatorial rectangle unconditionally in frobeniusInner_le_of_forall_rectangle), \
    and S admits a rank-r nonnegative factorization (or S.nonnegRank <= r), then \
    frobeniusInner W S <= r * B * alpha, and frobeniusInner W S / (B * alpha) <= r when 0 < B \
    and 0 < alpha. Keeping W K-valued and restricting rectangles via rec.SupportedIn S avoids \
    extended-real -infinity entries while strictly generalizing the unrestricted form; 0 <= alpha \
    follows from the empty rectangle and 0 <= S i j from HasNonnegFactorization, while 0 <= B \
    handles empty index types. The two frobeniusInner_slackMatrix_* corollaries combine Lemma 5 \
    with Yannakakis's factorization theorem via \
    nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le for any valid inequality family \
    A *ᵥ x <= b on a nontrivial polytope P = convexHull K (Set.range V)."

open Cslib.ForMathlib in
register_result "fmptw-facet-extension-complexity" where
  title := "FMPTW Theorem 3: facet-count extension complexity equivalence"
  topic := "combinatorial optimization"
  sources := [
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Theorem 3",
      locator := "Section 3.1, pp. 8-9 (arXiv:1111.0837v4)" }
  ]
  theorems := [
    hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le,
    hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
  ]
  corollaries := [
    facetExtensionComplexity_eq_extensionComplexity_of_isPolytope,
    facetExtensionComplexity_eq_nonnegRank_slackMatrix,
    nonnegRank_slackMatrix_le_facetExtensionComplexity_of_forall_le,
    HasPolytopeExtension.nonnegRank_slackMatrix_le_of_forall_le
  ]
  review := .recorded
  scope := "Registers the full three-way (i) <-> (ii) <-> (iii) equivalence of FMPTW Theorem 3 \
    over R^iota ([Fintype ι], [Finite μ], [Finite ν]) proved in FacetExtension.lean (authored by \
    Phillipp Schoppmann, atop the (i) <-> (iii) equivalence in ExtendedFormulation.lean): for \
    every polytope P = {x | A *ᵥ x <= b} = convexHull ℝ (Set.range V), HasExtendedFormulation P r, \
    HasPolytopeExtension P r, and (slackMatrix A b V).nonnegRank <= r are equivalent for every \
    0 < r without a dimension restriction \
    (hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le) and for every r : ℕ when \
    P.Nontrivial, equivalently 1 <= affineDim P \
    (hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial). \
    FacetComplexity.lean adds the ENat-valued invariant facetExtensionComplexity P and proves the \
    cross-module corollaries facetExtensionComplexity P = extensionComplexity P for every compact \
    convex polytope (IsPolytope P), facetExtensionComplexity P = (slackMatrix A b V).nonnegRank \
    for nontrivial polytopes, and valid-inequality lower bounds (listed under corollaries because \
    Registry.lean requires primary theorems to share one defining module). The singleton {0} fails \
    only at r = 0, and unbounded sets such as Set.univ on Fin 1 -> ℝ have extensionComplexity = 0 \
    but facetExtensionComplexity = top. Historical credit for the factorization theorem goes to \
    Yannakakis (1991), kept in scope because Yannakakis1991 is paywalled (HTTP 403) per \
    manual/sources.md#yannakakis91."
