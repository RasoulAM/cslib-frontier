/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.Sandwich

/-!
# Collected results: the sandwich lemma of the Shannon–McMillan–Breiman theorem
-/

register_result "smb-sandwich-lemma" where
  title := "A competing law beats the true block law only subexponentially, almost surely"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.3",
      locator := "§16.8, p. 648, (16.197)–(16.198); proof (16.199)–(16.211), pp. 648–649" }
  ]
  theorems := [
    Cslib.Probability.ae_eventually_log_div_le,
    Cslib.Probability.ae_eventually_log_div_condLExp_le
  ]
  corollaries := [
    Cslib.Probability.ae_eventually_log_le_of_lintegral_le_one,
    Cslib.Probability.ae_eventually_lt_sq_of_lintegral_le_one,
    Cslib.ForMathlib.MeasureTheory.lintegral_mul_condLExp
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source CoverThomas2006 (Elements of Information Theory, 2nd ed., Wiley \
    2006, DOI 10.1002/047174882X) is a paywalled textbook and could not be retrieved directly. \
    Internal Lean inspection of ae_eventually_log_div_le, ae_eventually_log_div_condLExp_le, and \
    corollaries found no defects. Not yet verified."
  scope := "First half (16.197): the source's block (X₀, …, Xₙ₋₁) of a finite-valued stationary \
    ergodic process and its k-th order Markov approximation pₖ of (16.180) are \
    generalized to any measurable random block Yₙ with countably many values on a finite \
    measure space and any family qₙ of total mass at most 1; the source's proof uses \
    only that pₖ has mass at most 1. The conclusion limsup (1/n) log (qₙ(Yₙ)/p(Yₙ)) ≤ 0 \
    is stated as: almost surely, for every ε > 0, (1/n) log (qₙ(Yₙ)/p(Yₙ)) ≤ ε for all \
    large n, with the natural logarithm Real.log (the source uses log₂, which does not \
    change the bound) and real division, so a zero ratio contributes 0. The \
    Borel–Cantelli step uses the thresholds (n + 1)² in place of the source's n² (n ≥ \
    1), to cover n = 0. The general step (16.207)–(16.210), for any nonnegative Zₙ with \
    E Zₙ ≤ 1, is stated separately, as corollaries. For n < k, where pₖ is undefined, \
    any sub-probability may stand in for qₙ. Second half (16.198): the infinite past \
    X₋₁, X₋₂, … is generalized to any sub-σ-algebra m on a probability space, and the \
    source's p(Xₙ | X₋∞) to the conditional Lebesgue expectation (condLExp) of the \
    indicator of {Yₙ = y}, one version for each of the countably many y; real division \
    and Real.log give 0 where it is 0 or ∞, which on {Yₙ = y} happens only on a null \
    set. The proof needs the integrated pull-out property of condLExp (mathlib lists the \
    pull-out property as a to-do), which is stated separately as a corollary."
