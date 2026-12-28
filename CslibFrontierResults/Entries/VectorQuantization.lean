/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.MeasureTheory.Function.ConditionalExpectation
import CslibFrontier.Probability.VectorQuantization

/-!
# Vector quantization
-/

register_result "vector-quantization" where
  title := "The optimality conditions for vector quantizers and the Lloyd iteration"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The nearest neighbor, centroid and zero probability boundary conditions; \
        Lemmas 11.2.2, 11.3.1 and 11.3.2; the optimal encoder of partitioned vector quantization",
      locator := "Section 11.2, pp. 350-357; Section 11.3, pp. 363-368; Section 12.8, p. 434" }
  ]
  theorems := [
    Cslib.Probability.quantizationError_nearestPtInd_le,
    Cslib.Probability.quantizationError_centroid_le,
    Cslib.Probability.quantizationError_lloyd_le,
    Cslib.Probability.exists_quantizationError_iterate_lloyd_eq,
    Cslib.Probability.measure_tie_eq_zero,
    Cslib.Probability.norm_sub_toLp_le
  ]
  corollaries := [
    Cslib.Probability.condExp_comap_ae_eq,
    Cslib.Probability.integral_centroid,
    Cslib.Probability.integral_inner_centroid,
    Cslib.Probability.integral_norm_sq_eq_add_centroid
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 8781c29257fc against the page \
    images of the book. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23505#issuecomment-8130649342 It then \
    checked the later changes at commit bef03c859d1d. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23505#issuecomment-8130649725 After \
    the change to real normed spaces it checked all registered statements that this affects, the \
    definitions and the scope at commit 98a1a1fcc93c. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23505#issuecomment-8134403101"
  scope := "The squared error only; the book also has other distortion measures. The error is \
    the root of the mean squared error. The random vector has values in a real inner product \
    space, complete for the results on centroids, and the measure is finite. The formula for the \
    conditional expectation given a variable with countably many values and the mean of the \
    output hold in any real Banach space. For a given finite codebook, the encoder that takes a \
    nearest code vector, with the least index if there are several, has the least error. For a \
    given encoder with countably many cells, the means over the cells are the best codebook, for \
    an integrable vector; the output then has the same mean as the vector, and for finite second \
    moments its error is orthogonal to it and the second moments of the output and of the error \
    add up to that of the vector. One Lloyd iteration does not increase the error. On a finite \
    probability space, such as a training set, the error is constant after finitely many \
    iterations; this does not say that the codebook is then optimal. Cells of probability zero \
    are allowed, with the code vector zero. Correction: the zero probability boundary condition \
    is stated for ties of the code vector that is sent with a different one. Without this \
    restriction it fails, for equal code vectors and for an input that has the same distance to \
    two code vectors that are not nearest; the module has an example of each. The last theorem \
    says that the parts of a vector can be coded one by one, each with its own codebook."
