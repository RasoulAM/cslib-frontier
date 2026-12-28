/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal

/-!
# Collected results: Fourier concentration and approximate parity at bounded depth
-/

register_result "odonnell-lmn-fourier-concentration" where
  title := "LMN Fourier concentration with degree exponent d − 1"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014, theorem := "LMN Theorem",
      locator := "arXiv:2105.10386v1, §4.5, printed p. 106" }
  ]
  theorems := [Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_andOrCost]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b33577351, Section 4.5, LMN Theorem, printed p. 106). Verified \
    sum_fourierCoeff_sq_le_of_andOrCost and fourierCoeff normalization: all 6 points match (via \
    Tal's sharper bound)."
  scope := "For AND/OR depth at most d ≥ 1 and AND/OR gate count at most M, the Fourier \
    weight strictly above degree 272 (340 max(1,⌈log₂ M⌉))^(d−1) max(1,⌈log₂(2d/ε)⌉) is at \
    most ε for every ε > 0, using natural ceilings and clog(0) = 0. For the layered circuits \
    in the book M = s + 1, including the output. This follows from Tal's sharper bound."

register_result "odonnell-approximate-parity-size" where
  title := "An exponential circuit size lower bound for approximating parity"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014, theorem := "Corollary 4.32",
      locator := "arXiv:2105.10386v1, §4.5, printed p. 107" }
  ]
  theorems := [Cslib.Circuits.Boolean.Unbounded.exists_two_pow_lt_cost_of_agree_parity]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b33577351, Section 4.5, Corollary 4.32, printed p. 107). \
    Verified exists_two_pow_lt_cost_of_agree_parity and Unbounded.signature/andOrCost definitions: \
    all 6 points match."
  scope := "For every d ≥ 2 and ε > 0 there is K > 0 such that agreement at least 1/2 + ε \
    with parity under uniform inputs forces more than 2^k AND/OR gates at depth at most d \
    whenever k ≥ 1 and K k^(d−1) ≤ n. Discarding the output from the count still leaves \
    size at least 2^k. Choosing the largest such k gives exponent Ω(n^(1/(d−1)))."
