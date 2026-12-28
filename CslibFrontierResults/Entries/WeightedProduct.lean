/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedProduct

register_result "tensor-weighted-price-product-bounds" where
  title := "Monotonicity and product bounds for weighted tensor prices"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemma 11.1, monotonicity and product clauses",
      locator := "openai/math 3344da5, build/packing.tex#L13-L72" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.weightedPrice_mono,
    Cslib.PartyTensor.PricedSpace.add_le_weightedPrice_mul,
    Cslib.PartyTensor.PricedSpace.weightedPrice_mul_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OpenAI2026HamiltonianPermanent (openai/math 3344da5999, build/packing.tex SHA-256 \
    3c67ab59b597a23c L13-72, compiled Lemma 11.1 in paper.pdf). Verified weightedPrice_mono, \
    add_le_weightedPrice_mul, weightedPrice_mul_le, and mulWt/weightedPrice definitions across all \
    6 points. Splitting additivity into lower/upper bounds for finite factor prices is accurately \
    explained in scope. Pinned source: \
    https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/\
    preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/\
    packing.tex \
    (SHA-256 3c67ab59b597a23c), paper.pdf (SHA-256 a7bab8a78dfe73c3)."
  scope := "Weight-preserving local restrictions do not increase the weighted price. When \
    letter weights add on products, the sum of the two extended prices is a lower \
    bound on the product price. Real upper bounds on the factors add to an upper \
    bound on the product. Together the bounds give equality for finite factor \
    prices. The other clauses of Lemma 11.1 are outside this entry."
