/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Closed

register_result "tensor-price-sublevels-closed" where
  title := "Zariski closure of tensor price sublevels"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemmas 2.1 and 11.1, closedness clauses",
      locator := "openai/math 3344da5, build/prices.tex#L71-L104 and build/packing.tex#L13-L59" }
  ]
  theorems := [
    Cslib.PartyTensor.PricedSpace.price_le_of_vanish,
    Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_vanish
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OpenAI2026HamiltonianPermanent (openai/math 3344da5999, build/prices.tex SHA-256 \
    200774b8b4ed7975 L66-105, build/packing.tex SHA-256 3c67ab59b597a23c L13-59, and compiled \
    paper.pdf Lemmas 2.1 and 11.1). Verified price_le_of_vanish, weightedPrice_le_of_vanish, and \
    PricedSpace/sector/weightedPrice definitions across all 6 points. Polynomial-vanishing \
    formulation over arbitrary fields and nonzero-array guard for ordinary prices are accurately \
    disclosed in scope. Pinned source: \
    https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/\
    preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/\
    prices.tex \
    (SHA-256 200774b8b4ed7975), build/packing.tex (SHA-256 3c67ab59b597a23c), paper.pdf (SHA-256 \
    a7bab8a78dfe73c3)."
  scope := "At a fixed placement of a nonempty finite set of legs, polynomial vanishing \
    transfers every real price bound over an arbitrary field. For ordinary prices \
    the bound concerns nonzero arrays and the target is nonzero. For weighted \
    prices the supremum over nonzero sectors handles the zero array as well. This \
    gives the closedness clauses over the algebraically closed field of the \
    paper."
