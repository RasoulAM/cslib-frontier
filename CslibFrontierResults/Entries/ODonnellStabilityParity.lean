/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.StabilityParity

/-!
# Noise stability at negative correlation for odd and even functions
-/

register_result "odonnell-noise-stability-parity" where
  title := "Stab₋ρ[f] = −Stabρ[f] for odd f and Stab₋ρ[f] = Stabρ[f] for even f"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.36",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [
    Cslib.BitString.noiseStability_neg_of_odd,
    Cslib.BitString.noiseStability_neg_of_even
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, Exercise 2.36, printed p. 64): faithful. \
    noiseStability_neg_of_odd and noiseStability_neg_of_even match both cases of Exercise 2.36 for \
    all real f on a finite cube and all real ρ."
  scope := "For every real function f on a finite cube and every real ρ: if f(−x) = −f(x) for \
    all x then Stab₋ρ[f] = −Stabρ[f], and if f(−x) = f(x) for all x then Stab₋ρ[f] = Stabρ[f]. \
    Here −x complements every bit, and ρ is not restricted to [−1, 1]."
