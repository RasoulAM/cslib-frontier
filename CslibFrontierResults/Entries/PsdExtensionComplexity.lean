/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.ConicExtension.PsdCone
import CslibFrontier.Foundations.Analysis.Convex.ConicExtension.PsdExtension

/-!
# Semidefinite extension complexity, PSD Yannakakis, and one-way quantum protocols

## Attribution

Registers theorems from
`CslibFrontier.Foundations.Analysis.Convex.ConicExtension.PsdCone` (Samuel Schlesinger) and
`CslibFrontier.Foundations.Analysis.Convex.ConicExtension.PsdExtension` (Samuel Schlesinger)
using `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
-/

register_result "psd-cone-faces-nice" where
  title := "Self-duality, facial classification, and niceness of real symmetric PSD cones"
  topic := "combinatorial optimization"
  sources := [
    { paper := GouveiaParriloThomas2013,
      theorem := "Paragraph immediately after Corollary 2.6 (niceness of S^r_+); \
        Example 4.2(2) (closed face family)",
      locator := "arXiv:1111.3164v2, Section 2 p. 5 and Section 4.1 p. 12" },
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Self-duality (S^r_+)* = S^r_+ under the Frobenius trace inner product",
      locator := "arXiv:1111.0837v4, Section 4, p. 16" }
  ]
  theorems := [
    Cslib.ForMathlib.ConicExtension.exists_isometry_face_psdProperCone,
    Cslib.ForMathlib.ConicExtension.isNiceCone_psdProperCone
  ]
  corollaries := [
    Cslib.ForMathlib.ConicExtension.innerDual_psdProperCone,
    Cslib.ForMathlib.ConicExtension.mem_interior_psdProperCone_iff
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against pinned GouveiaParriloThomas2013 \
    arXiv:1111.3164v2 (manual/sources/conic-extension.md, SHA-256 \
    adf0457e622dee32f9b7d470c2bfa83a2ee578726b67cc5542429b0793ffe00f) and \
    FioriniMassarPokuttaTiwaryDeWolf2015 arXiv:1111.0837v4 (manual/sources.md#fmptw15, SHA-256 \
    0f887f8042fe42fbb665834ce306954e2c619fa553bea184905013f5a9ecf55b). Pending separate source \
    review; not yet separately human-reviewed."
  scope := "Real symmetric r x r matrices (symMatrixSpace r) equipped with the Frobenius trace \
    inner product <A, B> = Tr(A * B) and proper cone S^r_+ (psdProperCone r), matching both \
    GouveiaParriloThomas2013 (arXiv:1111.3164v2, Section 2 p. 5 and Section 4.1 p. 12) and \
    FioriniMassarPokuttaTiwaryDeWolf2015 (arXiv:1111.0837v4, Section 4, p. 16). In \
    GouveiaParriloThomas2013, Corollary 2.6 (Section 2, p. 5) derives cone factorizations from \
    niceness, while the paragraph immediately following Corollary 2.6 (p. 5) states that S^r_+ is \
    nice, and Example 4.2(2) (Section 4.1, p. 12) records that every face of S^r_+ is isomorphic \
    to S^k_+ for some k <= r. For every r : Nat (including r = 0), establishes self-duality \
    (innerDual_psdProperCone), topological interior equals positive definite matrices \
    (mem_interior_psdProperCone_iff), orthogonal congruence of every cone face to a top-left \
    copy of S^k_+ with k <= r (exists_isometry_face_psdProperCone), and niceness \
    S^r_+ + (span F)^perp closed for every cone face F (isNiceCone_psdProperCone)."

register_result "psd-yannakakis-factorization" where
  title := "PSD Yannakakis theorem and convex-body PSD cone-rank equality"
  topic := "combinatorial optimization"
  sources := [
    { paper := GouveiaParriloThomas2013,
      theorem := "Theorems 3.3 and 4.4 (with Propositions 2.8 and 2.9 stability and polarity \
        corollaries)",
      locator := "arXiv:1111.3164v2, Sections 2, 3, and 4.1, pp. 6-7, 9, and 13" },
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Lemma 15 and Corollary 16",
      locator := "arXiv:1111.0837v4, Section 4, pp. 15-16" }
  ]
  theorems := [
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_eq_realPsdRank_slackOperator,
    Cslib.ForMathlib.ConicExtension.hasPsdExtension_iff_hasRealPsdFactorization_slackMatrix,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_eq_realPsdRank_slackMatrix
  ]
  corollaries := [
    Cslib.ForMathlib.ConicExtension.hasKFactorization_psdProperCone_iff,
    Cslib.ForMathlib.ConicExtension.realPsdRank_slackMatrix_le_psdExtensionComplexity_of_forall_le,
    Cslib.ForMathlib.ConicExtension.realPsdRank_slackMatrix_eq_of_eq,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_le_extensionComplexity,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_image_linearMap_le,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_exposedFace_le,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_image_affine_le,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_prod_le,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_add_le,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_realPolar
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against pinned GouveiaParriloThomas2013 \
    arXiv:1111.3164v2 (manual/sources/conic-extension.md, SHA-256 \
    adf0457e622dee32f9b7d470c2bfa83a2ee578726b67cc5542429b0793ffe00f) and \
    FioriniMassarPokuttaTiwaryDeWolf2015 arXiv:1111.0837v4 (manual/sources.md#fmptw15, SHA-256 \
    0f887f8042fe42fbb665834ce306954e2c619fa553bea184905013f5a9ecf55b). Pending separate source \
    review; not yet separately human-reviewed."
  scope := "Real symmetric PSD cones S^r_+ with Frobenius trace inner product (realPsdRank over \
    R), matching both GouveiaParriloThomas2013 (arXiv:1111.3164v2, Sections 2-4.1) and \
    FioriniMassarPokuttaTiwaryDeWolf2015 (arXiv:1111.0837v4, Section 4, p. 16); for complex \
    Hermitian PSD rank comparisons, RealPsdRank.lean gives psdRank <= realPsdRank <= 2 * psdRank. \
    Convex-body equality (Theorem 4.4, Section 4.1, p. 13) assumes IsConvexBody C (compact, \
    convex, 0 in interior C) in a finite-dimensional nontrivial real inner product space F. \
    Polytope Yannakakis (Theorem 3.3 p. 9; Corollary 16 p. 16), slack-matrix invariance \
    (Lemma 15, pp. 15-16), valid-inequality lower bound, and xc_SDP <= xc_LP assume \
    P = {x | A *ᵥ x <= b} = conv(range V) in R^ι with finite ι and finite V-index ν (arbitrary \
    H-index μ) and P.Nontrivial (necessary at r = 0, since {1} has extensionComplexity = 0 and \
    zero slack matrix yet psdExtensionComplexity {1} = 1). Stability corollaries cover linear \
    images, exposed faces, products, and Minkowski sums over real vector spaces (Proposition \
    2.8(1),(3)-(5), p. 6; Section 4.1, p. 13); affine images assume compact nontrivial sets \
    (Proposition 2.9, pp. 6-7); the polarity corollary psdExtensionComplexity_realPolar \
    (Proposition 2.8(2) and the following self-duality remark, Section 2, p. 6) equates \
    xc_SDP(realPolar C) = xc_SDP(C) for every IsConvexBody C in a finite-dimensional real inner \
    product space via self-duality and niceness of S^r_+ and bipolar involution on convex bodies."

register_result "psd-rank-zero-one-and-orthant" where
  title := "PSD rank bounds for 0/1-slack polytopes and orthant-corner lower bounds"
  topic := "combinatorial optimization"
  sources := [
    { paper := GouveiaParriloThomas2013,
      theorem := "Proposition 4.8, Theorem 5.2 (proof), and Remark 5.3(1), (3)",
      locator := "arXiv:1111.3164v2, Section 4.1 p. 14 and Section 5.1 p. 19" },
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Corollary 20 and Theorem 19 rank ingredient (Section 5.2); explicit \
        rank-(n + 1) shifted-square factorization following Corollary 22 and PSD rank \
        upper-bound ingredient of Theorem 21 and Corollary 22 (Section 5.3)",
      locator := "arXiv:1111.0837v4, Section 5.2 p. 18 and Section 5.3 pp. 18-19" }
  ]
  theorems := [
    Cslib.ForMathlib.ConicExtension.realPsdRank_le_rank_of_zero_one,
    Cslib.ForMathlib.ConicExtension.psdExtensionComplexity_le_finrank_add_one_of_zero_one_slack,
    Cslib.ForMathlib.ConicExtension.card_add_one_le_psdExtensionComplexity_of_orthantCorner
  ]
  corollaries := [
    Cslib.ForMathlib.ConicExtension.realPsdRank_entrywiseSq_le_rank,
    Cslib.ForMathlib.ConicExtension.realPsdRank_one_sub_dotProduct_sq_le,
    Cslib.ForMathlib.ConicExtension.card_add_one_le_realPsdRank_of_orthantBlock
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against pinned GouveiaParriloThomas2013 \
    arXiv:1111.3164v2 (manual/sources/conic-extension.md, SHA-256 \
    adf0457e622dee32f9b7d470c2bfa83a2ee578726b67cc5542429b0793ffe00f) and \
    FioriniMassarPokuttaTiwaryDeWolf2015 arXiv:1111.0837v4 (manual/sources.md#fmptw15, SHA-256 \
    0f887f8042fe42fbb665834ce306954e2c619fa553bea184905013f5a9ecf55b). Pending separate source \
    review; not yet separately human-reviewed."
  scope := "Real symmetric PSD rank (realPsdRank over R), matching both GouveiaParriloThomas2013 \
    (arXiv:1111.3164v2, Section 4.1 p. 13) and FioriniMassarPokuttaTiwaryDeWolf2015 \
    (arXiv:1111.0837v4, Section 4 p. 16); for complex Hermitian PSD rank comparisons, \
    RealPsdRank.lean gives psdRank <= realPsdRank <= 2 * psdRank. Entrywise-square and \
    0/1-matrix rank bounds (realPsdRank <= rank, Proposition 4.8 p. 14 and proof of Theorem 19 \
    Section 5.2 p. 18) assume finite column index n to prevent infinite-dimensional finrank = 0 \
    degeneracy, with arbitrary row index m. Shifted squared inner-product bound \
    (realPsdRank_one_sub_dotProduct_sq_le) formalizes the explicit rank-(|α| + 1) factorization \
    immediately following Corollary 22 (Section 5.3, p. 19), generalized from {0, 1}^n to \
    arbitrary real families x : m -> α -> R and y : n -> α -> R for finite α (supplying the PSD \
    rank upper-bound ingredient of Theorem 21 and Corollary 22, Section 5.3 pp. 18-19; the \
    exponential nonnegative-rank lower bound and correlation-polytope separation are not in this \
    module). The 0/1-slack polytope bound gives xc_SDP(P) <= dim(P) + 1 for \
    P = {x | A *ᵥ x <= b} = conv(range V) with finite ι and ν without a nontriviality hypothesis \
    (Remark 5.3(3), Section 5.1 p. 19; sharpening Section 5.2 Corollary 20's dim(P) + 2 on p. 18, \
    matching the normalization remark immediately above Corollary 20). Orthant-block and \
    orthant-corner lower bounds give |ι| + 1 <= realPsdRank / xc_SDP(P) for finite nonempty ι \
    (Section 5.1, Theorem 5.2 proof and Remark 5.3(1), p. 19; nonemptiness is necessary since \
    {0} in Fin 0 -> R has xc_SDP = 0 < 1; the STAB(G) specialization of Theorem 5.2 is not yet \
    instantiated in this module)."

register_result "one-way-quantum-psd-factorization" where
  title := "Equivalence of real PSD factorizations and one-way quantum protocols in expectation"
  topic := "communication complexity"
  sources := [
    { paper := FioriniMassarPokuttaTiwaryDeWolf2015,
      theorem := "Theorem 17 and Corollary 18 (Section 5.1); Theorem 19 dimension bound for \
        general density matrices with pure-state property still open (Section 5.2)",
      locator := "arXiv:1111.0837v4, Section 5 (footnote 7) p. 17, Section 5.1 pp. 17-18, and \
        Section 5.2 p. 18" }
  ]
  theorems := [
    Cslib.ForMathlib.ConicExtension.HasOneWayQuantumProtocol.hasRealPsdFactorization,
    Cslib.ForMathlib.ConicExtension.hasOneWayQuantumProtocol_succ_of_factorization,
    Cslib.ForMathlib.ConicExtension.HasPsdExtension.hasOneWayQuantumProtocol_slackMatrix_succ,
    Cslib.ForMathlib.ConicExtension.HasOneWayQuantumProtocol.hasPsdExtension_of_slackMatrix,
    Cslib.ForMathlib.ConicExtension.hasOneWayQuantumProtocol_entrywiseSq_of_rank
  ]
  corollaries := [
    Cslib.ForMathlib.ConicExtension.hasOneWayQuantumProtocol_succ_of_hasRealPsdFactorization
  ]
  review := .recorded
  reviewNote := "Recorded from module docstrings against pinned \
    FioriniMassarPokuttaTiwaryDeWolf2015 arXiv:1111.0837v4 (manual/sources.md#fmptw15, SHA-256 \
    0f887f8042fe42fbb665834ce306954e2c619fa553bea184905013f5a9ecf55b). Pending separate source \
    review; not yet separately human-reviewed."
  scope := "One-way quantum protocols over real symmetric r x r density matrices (PSD, unit \
    trace) and per-column finite nonnegative-outcome POVMs computing a real matrix in \
    expectation (OneWayQuantumProtocol). The pinned preprint FioriniMassarPokuttaTiwaryDeWolf2015 \
    (arXiv:1111.0837v4) also works over the reals in its protocol section (Section 5, p. 17, \
    footnote 7: restricts to real rather than complex entries), so this formalization matches \
    the source model directly (for complex Hermitian PSD rank conventions, RealPsdRank.lean \
    gives psdRank <= realPsdRank <= 2 * psdRank); complexity is parameterized by Hilbert-space \
    dimension r rather than qubit count ceil(log2 r). In Section 5.1 (Theorem 17 p. 17, \
    Corollary 18 pp. 17-18), the forward direction (protocol to size-r real PSD factorization) \
    requires no finiteness on row or column indices; the converse (size r to dimension r + 1 via \
    1x1 scalar block padding and uniform trace normalization of Alice's states) assumes a finite \
    row index set m (and finite inequality index μ in the polytope corollary, alongside finite \
    ι, finite ν, and P.Nontrivial). For hasOneWayQuantumProtocol_entrywiseSq_of_rank (Section \
    5.2, Theorem 19, p. 18), Theorem 19 specifies (r + 1)-dimensional pure-state (rank-1) \
    messages, whereas this theorem assumes finite row and column index sets m and n and proves \
    the (N.rank + 1) Hilbert-space dimension bound for general density matrices \
    (HasOneWayQuantumProtocol) with the pure-state property still open."
