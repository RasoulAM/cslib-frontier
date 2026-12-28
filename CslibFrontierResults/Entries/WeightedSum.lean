/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedSum

register_result "tensor-weighted-price-sum-bound" where
  title := "Weighted price of a sum in a common tensor format"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemma 11.1, Equation (11.2)",
      locator := "openai/math 3344da5, build/packing.tex#L13-L44,L74-L83" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.weightedPrice_sum_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OpenAI2026HamiltonianPermanent (openai/math 3344da5999, build/packing.tex SHA-256 \
    3c67ab59b597a23c L13-44 & L74-83, compiled Lemma 11.1 Equation (11.2) in paper.pdf). Verified \
    weightedPrice_sum_le and PricedSpace/weightedPrice definitions across all 6 points. Abstract \
    placement scale and common real upper bound handling zero arrays are accurately stated in \
    scope. Pinned source: \
    https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/\
    preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/\
    packing.tex \
    (SHA-256 3c67ab59b597a23c), paper.pdf (SHA-256 a7bab8a78dfe73c3)."
  scope := "For a nonempty finite family of arrays with the same finite set of \
    parties, placement and letter weights, a common real upper bound on their weighted \
    prices increases by at most the placement scale times the logarithm of the number of \
    arrays under summation. The scale specializes to the diagonal rate in a spectral \
    space. The common-bound formulation also permits zero arrays."
