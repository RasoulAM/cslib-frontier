/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.GapHammingCompletions

/-!
# Collected results: complex-analytic lower bounds for completions of Gap Hamming
-/

register_result "hosseini-gap-hamming-completion-lower-bounds" where
  title := "Complex-analytic exponential trace-norm, γ₂, rank, and γ₂^α lower bounds for Gap \
    Hamming completions"
  topic := "communication complexity"
  sources := [
    { paper := Hosseini2026GapHamming, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Communication.traceNorm_div_two_pow_ge_of_isGapHammingCompletion,
    Cslib.Communication.gamma2Norm_ge_of_isGapHammingCompletion
  ]
  corollaries := [
    Cslib.Communication.exp_le_l1Coeff_of_X_add_one_pow_dvd,
    Cslib.Communication.two_rpow_le_traceNorm_div_signMatrix_of_gapHammingRel,
    Cslib.Communication.two_rpow_le_gamma2Norm_signMatrix_of_gapHammingRel,
    Cslib.Communication.two_rpow_le_rank_signMatrix_of_gapHammingRel,
    Cslib.Communication.Protocol.depth_ge_of_solves_gapHammingRel,
    Cslib.Communication.gamma2Approx_ge_of_gapHammingRel,
    Cslib.Communication.sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): all \
    definitions (IsGapHammingCompletion, GapHammingRel, gamma2Norm, gamma2Approx) and nine \
    registered theorems/corollaries have no visible internal Lean defects, but ECCC TR26-344 \
    (Hosseini2026GapHamming) could not be retrieved during the Weizmann outage. Not human review."
  scope := "Unconditional. Clean-room complex-analytic proof via Jensen's formula and Taylor \
    remainder at `w = -1`, hypercube symmetrization, and Walsh–Hadamard trace-norm duality. \
    Covers arbitrary real completions of `IsGapHammingCompletion t₁ t₂ a b` (`a ≠ b`), total \
    Boolean completions of `GapHammingRel n g` (normalized trace norm, `γ₂` factorization norm, \
    matrix rank, deterministic protocol depth), and `Ω(√n)` lower bounds on `γ₂^3` at gap `√n` \
    (general `γ₂^α` for `α ≥ 1`)."
