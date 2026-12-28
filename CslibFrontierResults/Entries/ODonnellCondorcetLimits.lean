/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CondorcetLimits
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability

/-!
# Collected results: Guilbaud's formula and the Condorcet bound for fair voting rules
-/

register_result "odonnell-guilbaud-formula" where
  title := "Guilbaud's formula for the probability of a Condorcet winner under majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Guilbaud's Formula (unnumbered)",
      locator := "arXiv:2105.10386v1, §2.5, printed p. 60" }
  ]
  theorems := [Cslib.BitString.tendsto_condorcetWinnerProb_majority]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.5, printed p. 60, Guilbaud's Formula): verified \
    impartial-culture Condorcet winner probability limit (3/(2*pi)) arccos(-1/3) for odd majority \
    (2m + 1)."
  scope := "Under impartial culture, the probability of a Condorcet winner in the 3-candidate \
    Condorcet election using majority of 2m + 1 voters tends to (3/(2π)) arccos(−1/3) as \
    m → ∞. Limit only, with no rate."

register_result "odonnell-equal-coefficients-degree-one-weight" where
  title := "Equal degree-one coefficients force W¹ ≤ 2/π + o(1)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 2.58",
      locator := "arXiv:2105.10386v1, §2.5, printed p. 60" }
  ]
  theorems := [Cslib.BitString.eventually_levelWeight_one_le_of_fourierCoeff_singleton_eq]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.5, printed p. 60, Proposition 2.58): verified \
    uniform asymptotic bound W^1[f] <= 2/pi + eps for Boolean functions with equal degree-one \
    Fourier coefficients."
  scope := "For every ε > 0, eventually in n, every f : BooleanFunction n read as signs with all \
    degree-one coefficients equal has W¹[f] ≤ 2/π + ε (proved from the exact bound \
    n W¹[f] ≤ E[|x₁ + ⋯ + xₙ|]² in BooleanAnalysis.Majority). Exercise 2.24's rate O(1/n) is \
    not covered."

register_result "odonnell-condorcet-equal-coefficients-bound" where
  title := "Fair voting rules have a Condorcet winner with probability at most 7/9 + 4/(9π) + o(1)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 2.57",
      locator := "arXiv:2105.10386v1, §2.5, printed p. 60" }
  ]
  theorems := [Cslib.BitString.eventually_condorcetWinnerProb_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.5 Theorem 2.57, p. 60): \
    eventually_condorcetWinnerProb_le formalizes the uniform o_n(1) upper bound 7/9 + 4/(9*pi) + \
    eps for all n-voter rules with equal degree-one Fourier coefficients under impartial culture."
  scope := "For every ε > 0, eventually in n, every rule f : BooleanFunction n whose degree-one \
    Fourier coefficients (read as signs) are all equal has probability of a Condorcet winner at \
    most 7/9 + 4/(9π) + ε under impartial culture. The tight value of Chapter 11.7 is not \
    covered."
