/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.ConditionalSurprisal

/-!
# Collected results: conditional entropy as an expected conditional surprisal
-/

register_result "smb-conditional-surprisal" where
  title := "Conditional entropy is the expected surprisal of the observed value"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.2, step (16.196)",
      locator := "§16.8, p. 647, (16.195)–(16.196); H∞ (16.178), p. 645" }
  ]
  theorems := [
    Cslib.Probability.integral_neg_logb_condProbObs
  ]
  corollaries := [
    Cslib.Probability.integrable_neg_logb_condProbObs,
    Cslib.Probability.setLIntegral_eq_lintegral_condExp_mul
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source CoverThomas2006 (Elements of Information Theory, 2nd ed., Wiley \
    2006, DOI 10.1002/047174882X) is a paywalled textbook and could not be retrieved directly. \
    Internal Lean inspection of integral_neg_logb_condProbObs and corollaries found no defects. \
    Not yet verified."
  scope := "The step (16.196) of the proof of Lemma 16.8.2, and the same identification for Hₖ \
    used in (16.194): Cover and Thomas define H∞ as E[−log p(X₀ | X₋₁, X₋₂, …)] (16.178) \
    and, in (16.195)–(16.196), equate it with E[∑ₓ −p(x | X₋₁, …) log p(x | X₋₁, …)], the \
    form in which smb-no-gap-lemma (condEntropy) states it; the book gives no argument for \
    that equality. It is stated here in general: X is any measurable random variable with \
    finitely many values, m any sub-σ-algebra and the measure any finite measure, with no \
    stationarity or ergodicity; the specializations to the past σ-algebras are not stated \
    separately. p(X | m) is condProbObs, mathlib's conditional expectation of the \
    indicator of {X = a} given m, evaluated at the observed value a = X; it is determined \
    up to a null set, and the statement holds for the version mathlib's condExp picks. The \
    logarithm is log₂, the book's convention from §2.1; Real.logb gives 0 at 0, which \
    almost surely does not matter here. integrable_neg_logb_condProbObs shows that E[−log₂ \
    p(X | m)] is finite, so the Bochner integral is not its junk value 0; the book does \
    not state it. The corollary setLIntegral_eq_lintegral_condExp_mul (pull-out for a \
    nonnegative m-measurable function against a conditional probability, as a lower \
    integral) is a standard fact used in the proof; the book does not state it."
