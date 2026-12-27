/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.CoveringCocycle
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.CosetAmalgam

/-!
# Collected results: high-dimensional expanders and non-abelian coboundary/cosystolic expansion

Registers the headline theorems of `CslibFrontier/Foundations/Combinatorics/HighDimExpander/`
with explicit dimension, metric, and scope annotations relative to the cited arXiv preprints.
-/

register_result "hdx-swap-walk-spectral-bounds" where
  title := "Sharp swap-walk spectral norm, expander mixing, and up-down sampling bounds on \
    two-sided HDXs"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := AlevJeronimoTulsiani2019,
      theorem := "Definition 4.3 and Theorem 4.5 (background; explicit sqrt(a*b)*lambda \
        proved here)",
      locator := "arXiv:1907.07833v1, Section 4" },
    { paper := DiksteinDinur2019,
      theorem := "Definition 4.8 and Claim 4.9 (background; sharper constant proved here)",
      locator := "arXiv:1909.00638v1, Section 4" }
  ]
  theorems := [
    Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le_sharp,
    Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le,
    Cslib.HighDimExpander.WeightedPureComplex.swapWalk_expander_mixing,
    Cslib.HighDimExpander.WeightedPureComplex.upOp_normSq_le,
    Cslib.HighDimExpander.WeightedPureComplex.downOp_normSq_le,
    Cslib.HighDimExpander.WeightedPureComplex.downOp_variance_indicator_le,
    Cslib.HighDimExpander.WeightedPureComplex.complete_isTwoSidedHDX
  ]
  review := .recorded
  reviewNote := "Metadata and section locators checked against arXiv:1907.07833v1 and \
    arXiv:1909.00638v1 (0 human reviews)."
  scope := "Finite nonempty pure d-uniform weighted simplicial complexes (faces indexed by \
    cardinality, so d = topological dimension + 1) with full-support top-level probability \
    measure and induced uniform-subset marginals. IsTwoSidedHDX assumes two-sided spectral \
    expansion (max(|lambda_2|, |lambda_n|) <= lambda for the non-lazy 1-skeleton walk on every \
    codimension >= 2 link; Oppenheim's trickling-down theorem is not formalized). Proves the \
    double-inductive bound 1 - (1 - lambda^2)^(a * b) for lambda in [0, 1], the linear bound \
    sqrt(a * b) * lambda for all lambda >= 0, two-level swap-walk expander mixing, the \
    inclusion-sampling variance bound (a^2 / m + a * lambda) for all 1 <= a <= m <= d (without \
    Garland's method or general high-order up-down spectral gaps), and the exact complete-complex \
    expansion parameter lambda = 1 / (|s| - d + 1)."

register_result "hdx-complete-complex-coboundary-expansion" where
  title := "Non-abelian 1-coboundary expansion of uniform complete simplicial complexes"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := ChapmanLubotzky2024II,
      theorem := "Section 3.1 and Theorem 1.6 (discrete 0-1 metric variant for arbitrary groups)",
      locator := "arXiv:2311.06706v3, Section 3.1" }
  ]
  theorems := [
    Cslib.HighDimExpander.WeightedPureComplex.complete_hasCoboundaryExpansion,
    Cslib.HighDimExpander.WeightedPureComplex.complete_isCocycle_isCoboundary
  ]
  review := .recorded
  reviewNote := "Metadata and section locators checked against arXiv:2311.06706v3 \
    (0 human reviews)."
  scope := "For every finite set s, integer d with 3 <= d <= |s|, and arbitrary group Gamma \
    (finite or infinite, abelian or non-abelian), the uniform d-uniform complete simplicial \
    complex on s satisfies HasCoboundaryExpansion Gamma (|s| / (|s| - 2)) under the discrete \
    0-1 edge Hamming metric, and every 1-cocycle is a 1-coboundary. Uses the discrete 0-1 \
    metric rather than Chapman-Lubotzky's normalized Hamming metric on Sym(n); degree k >= 2 \
    cochains are not formalized."

register_result "hdx-local-to-global-nonabelian-cosystolic-expansion" where
  title := "Local-to-global non-abelian 1-cosystolic and 1-coboundary expansion on two-sided HDXs"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := DiksteinDinur2024,
      theorem := "Section 2.1, Definitions 2.4-2.5, Theorem 1.2, and Theorem 3.1 (independent \
        two-sided k = 1 formulation with explicit constants)",
      locator := "arXiv:2304.01608v3, Sections 2.1 and 3" }
  ]
  theorems := [
    Cslib.HighDimExpander.WeightedPureComplex.exists_cocycle_close_of_local_coboundary_expansion,
    Cslib.HighDimExpander.WeightedPureComplex.hasCosystolicExpansion_of_local_coboundary_expansion,
    Cslib.HighDimExpander.WeightedPureComplex.hasCoboundaryExpansion_of_h1_trivial
  ]
  corollaries := [
    Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_le_of_h1_trivial,
    Cslib.HighDimExpander.hasCoboundaryExpansion_perm_of_local_and_no_covering
  ]
  review := .recorded
  reviewNote := "Independent two-sided k = 1 proof; definitions and scope compared against \
    arXiv:2304.01608v3 Section 2.1, Definitions 2.4-2.5, Theorem 1.2, Theorem 3.1, and Remark \
    3.12 (0 human reviews)."
  scope := "Independent two-sided k = 1 local-to-global proof for arbitrary group Gamma on any \
    finite pure d-uniform weighted simplicial complex (d >= 4, i.e., topological dimension >= 3) \
    satisfying IsTwoSidedHDX lambda with lambda <= min(10^-11, beta_0 * sqrt(alpha) / \
    (80 * sqrt 3)) (alpha = 1 / (4 * 10^7)) and vertex-link 1-coboundary expansion at least \
    beta_0 > 0. Yields global 1-cosystolic expansion min(3 * alpha / 4, beta_0 * alpha / 80) in \
    the cocycle-expansion sense of Dikstein-Dinur (arXiv:2304.01608v3, Section 2.1) under the \
    discrete 0-1 edge metric, upgrading to global 1-coboundary expansion when \
    Z^1(X; Gamma) = B^1(X; Gamma). Does not prove Dikstein-Dinur's stronger one-sided all-k bound \
    h^1 >= beta_0 * beta_1 / 24 - e * lambda, does not prove an Evra-Kaufman large-cosystole \
    lower bound on Z^1 \\ B^1, and does not formalize bounded-degree Ramanujan/LSV constructions."

register_result "hdx-covering-cocycle-equivalence" where
  title := "Simplicial covering-cocycle equivalence and cosystolic-to-coboundary collapse for Sym_r"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := DinurMeshulam2019,
      theorem := "Theorem 3 and Theorem 4 (discrete 0-1 metric covering-cocycle correspondence)",
      locator := "arXiv:1909.08507v1, Theorems 3 and 4" },
    { paper := ChapmanLubotzky2024I,
      theorem := "Section 5.5 Fact 5.10 and Section 6.1 (discrete-metric analogue, cf. \
        Section 5.2 fn. 20)",
      locator := "arXiv:2310.17474v2, Sections 5.2, 5.5, and 6.1" }
  ]
  theorems := [
    Cslib.HighDimExpander.isCoboundary_of_no_connected_covering,
    Cslib.HighDimExpander.exists_nonCoboundary_cocycle_of_covering,
    Cslib.HighDimExpander.forall_isCoboundary_iff_noConnectedCovering,
    Cslib.HighDimExpander.hasCoboundaryExpansion_of_noConnectedCovering,
    Cslib.HighDimExpander.WeightedPureComplex.IsTwoSidedHDX.isConnected_of_lt_one
  ]
  review := .recorded
  reviewNote := "Definitions and theorems compared against arXiv:1909.08507v1 Theorems 3-4 and \
    arXiv:2310.17474v2 Sections 5.2, 5.5, and 6.1 (0 human reviews)."
  scope := "On any connected finite pure d-uniform simplicial complex (1 <= d), Z^1(X; Sym_r) = \
    B^1(X; Sym_r) for all 2 <= r <= M iff X admits no connected unramified m-sheeted simplicial \
    covering for 2 <= m <= M (in the same universe as the vertex type). Also proves that two-sided \
    local spectral expansion with lambda < 1 and 2 <= d implies 1-skeleton connectivity, and \
    upgrades small-defect cosystolic expansion to global 1-coboundary expansion for Sym_r. Uses \
    the discrete 0-1 edge metric on Sym_r (matching Dinur-Meshulam), not Chapman-Lubotzky's \
    normalized Hamming metric for permutation stability."

register_result "hdx-coset-amalgam-monodromy" where
  title := "Coset-complex amalgam monodromy criterion for non-abelian 1-cocycles"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := KaufmanOppenheim2018,
      theorem := "Sections 1-2 and Definition 2.2 (coset complex X(G; (H_i)) and amalgam \
        monodromy only)",
      locator := "arXiv:1710.05304v4, Sections 1 and 2" }
  ]
  theorems := [
    Cslib.HighDimExpander.monodromyHom_eq_one_iff_isCoboundary,
    Cslib.HighDimExpander.cosetComplex_isCoboundary_of_trivial_hom
  ]
  review := .recorded
  reviewNote := "Coset complex definition checked against arXiv:1710.05304v4 Sections 1-2 \
    (0 human reviews)."
  scope := "For any finite group G, integer r_0 >= 1 (r_0 >= 3 for non-vacuous triangles), \
    generating subgroups H_0, ..., H_{r_0 - 1} <= G (sup_i H_i = top), and arbitrary group Gamma, \
    every 1-cocycle phi on cosetComplex H induces a monodromy homomorphism from the amalgam kernel \
    ker(AmalgamGroup H -> G) into Gamma that vanishes iff phi is a 1-coboundary. Does not \
    formalize Kaufman-Oppenheim's subgroup geometry axioms (A1)-(A3), EL_{n+1}(R) constructions, \
    or spectral expansion of coset complexes."
