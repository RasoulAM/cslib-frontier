/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.LinearAdvice

/-!
# Collected result: P-selectivity with exact linear advice
-/

register_result "hemaspaandra-torenvliet-psel-linear-advice" where
  title := "P-selective binary languages are in NP/(n + 1) and coNP/(n + 1)"
  topic := "complexity classes"
  sources := [
    { paper := HemaspaandraTorenvliet1994OptimalAdvice,
      theorem := "Definition 2.1 and Corollary 3.2",
      locator := "Rochester TR 527 (July 1994), §2 Definition 2.1 p. 3 and §3 Corollary 3.2 p. 4" }
  ]
  theorems := [
    Cslib.Complexity.PSel_subset_WithAdvice_NP_succ,
    Cslib.Complexity.PSel_subset_WithAdvice_coNP_succ
  ]
  scope := "All binary languages with a deterministic polynomial-time selector (PSel encBits). \
    Each inclusion uses its own nonuniform advice family of exactly n + 1 bits at every length \
    n, including length zero. The library uses advice-first framing instead of the report's \
    input-first pairing. The NP verifier checks two winner-to-loser comparisons toward an \
    advised member using one n-bit witness; the report uses the opposite edge convention and \
    paths of length at most n. The coNP verifier complements the NP pair language built for the \
    complement. The report's lower bound is not covered; the 1996 journal version was not checked."
  review := .agentReviewed
  reviewNote := "Agent source check by zoo-linear-advice-source at \
    2b66d2c2906f0f90c03988e4e38c872480dcb56e against Hemaspaandra–Torenvliet, \
    Rochester TR 527 (July 1994), Definition 2.1 and Corollary 3.2: \
    https://github.com/cslib-community/cslib-frontier/pull/25148#issuecomment-8261063020"
