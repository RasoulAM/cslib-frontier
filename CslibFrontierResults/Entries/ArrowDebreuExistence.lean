/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Market.ProductionExistence

/-!
# Collected results: Arrow–Debreu competitive equilibrium existence with production

Registers the Arrow–Debreu First Existence Theorem ([ArrowDebreu1954]; primary PDF unverified,
`manual/sources.md` marks internal theorem and page locators unverified) formalized in
`CslibFrontier.GameTheory.Market.ProductionExistence`.
-/

section
open Cslib.GameTheory.Market

register_result "arrow-debreu-production-equilibrium-existence" where
  title := "Arrow–Debreu First Existence Theorem for private-ownership production economies"
  topic := "game theory"
  sources := [
    { paper := ArrowDebreu1954,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    ProductionEconomy.isBounded_attainableProduction,
    ProductionEconomy.isBounded_attainableConsumption,
    ProductionEconomy.exists_isCompetitiveEquilibrium
  ]
  review := .recorded
  reviewNote := "Source unavailable: ArrowDebreu1954 (Econometrica 22(3):265-290, DOI \
    10.2307/1907353) is paywalled on JSTOR (OpenAlex is_oa=false); tried Stanford, Cowles, and \
    EliScholar PDF links with no accessible copy. Not yet verified against primary source."
  scope := "Finite consumer type [Fintype I], finite firm type [Fintype J], and nonempty finite \
    commodity type [Fintype G] [Nonempty G] over ℝ in ProductionEconomy I J G (which encodes \
    nonnegative profit shares summing to 1 per firm). Assumes closed convex production sets \
    containing 0, aggregate no-free-production (aggregateProduction ∩ ℝ_+^G = {0}), aggregate \
    irreversibility (aggregateProduction ∩ (-aggregateProduction) = {0}), closed convex \
    consumption sets bounded below, continuous nonsatiated utilities satisfying \
    strict-improvement convex preferences (u_i y < u_i x → 0 < t < 1 → \
    u_i y < u_i (t x + (1 - t) y)), and interiority of each consumer's endowment relative to \
    their consumption set (∃ x₀ ∈ X_i, ∀ g, x₀ g < endowment i g). Yields a price vector \
    p ∈ priceSimplex G and competitive equilibrium (x, y, p) satisfying profit maximization, \
    utility maximization within wealth, unit simplex price normalization, and free-disposal \
    complementary-slack clearing. Uses the cube-truncation excess-demand proof via Berge's \
    maximum theorem and the set-valued Gale–Nikaido–Debreu theorem rather than an abstract-economy \
    fixed-point construction. Exact theorem and page locators in ArrowDebreu1954 (Econometrica \
    22(3):265–290, DOI 10.2307/1907353) remain unverified pending direct inspection of the journal \
    PDF."

end
