/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers

register_result "lokam-matrix-rigidity-upper-bound" where
  title := "Every n × n matrix over a field has rigidity at most (n - r)²"
  topic := "algebraic complexity"
  sources := [
    { paper := Lokam2009,
      theorem := "Upper bound on matrix rigidity after Definition 2.1 (unnumbered)",
      locator := "§2.1, printed p. 11 (PDF p. 14), after Definition 2.1" }
  ]
  theorems := [
    Matrix.rigidity_le_sq_sub,
    Matrix.rigidity_le_mul_sub
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Lokam2009 (FnT \
    TCS 2009, SHA-256 8d414a15f21b2e58, §2.1 printed p. 11 / PDF p. 14, immediately after \
    Definition 2.1). Verified Matrix.rigidity_le_sq_sub, Matrix.rigidity_le_mul_sub, and \
    Matrix.rigidity / diffCount definitions across all 6 points; Lokam §2.1 states the (n - r)^2 \
    upper bound directly without attributing that sentence to Valiant1977, and paywalled \
    Valiant1977 (LNCS 53) remains uninspected and out of sources as stated in scope. Pinned \
    source: https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf \
    (Lokam2009, SHA-256 8d414a15f21b2e58)."
  scope := "Unconditional over any field K ([Field K], [Fintype n] for rigidity_le_sq_sub and \
    [Fintype m] [Fintype n] for the rectangular generalization rigidity_le_mul_sub, with no \
    DecidableEq), where Matrix.rigidity A r = sInf (diffCount A '' {B | B.rank ≤ r}) matches \
    Definition 2.1 by writing C = B - A. Proves the non-strict inequality ≤ (n - r)² (some PDF \
    text extractors read p. 11's typeset glyph as strict < (n - r)², whereas ≤ (n - r)² is the \
    correct bound and is attained with equality by the checked 2 × 2 rational Hadamard matrix at \
    both r = 0 and r = 1). Lokam §2.1 states this upper bound directly without attributing that \
    sentence to Valiant1977; paywalled historical reference Valiant1977 (LNCS 53) was not \
    inspected directly and is kept out of sources. Outside-fleet source check \
    (reviewer-codex-edemaine): \
    https://github.com/cslib-community/cslib-frontier/pull/7534#pullrequestreview-6013720219"

register_result "lokam-random-matrix-rigidity-finite-field" where
  title := "Random n × n matrices over a finite field K have rigidity at least \
    ⌊(n - r)² / (4 ⌊log_|K| n⌋ + 6)⌋ with probability > 1 - |K|^(-⌊(n - r)² / 2⌋)"
  topic := "algebraic complexity"
  sources := [
    { paper := Lokam2009,
      theorem := "Finite-field random-matrix rigidity after Definition 2.1 (unnumbered)",
      locator := "§2.1, printed pp. 11-12 (PDF pp. 14-15), after Definition 2.1" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Lokam2009 (FnT \
    TCS 2009, SHA-256 8d414a15f21b2e58, §2.1 printed pp. 11-12 / PDF pp. 14-15, after Definition \
    2.1). Verified one_sub_inv_pow_lt_card_sq_div_log_le_rigidity and Matrix.rigidity across all 6 \
    points. Explicit non-asymptotic counting bound implies Lokam's finite-field Omega((n - r)^2 / \
    log n) with fraction tending to 1; secondary entry Valiant1977 (LNCS 53) remains paywalled and \
    uninspected as disclosed in scope. Pinned source: \
    https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf (Lokam2009, \
    SHA-256 8d414a15f21b2e58). Uninspected historical credit (Valiant1977) kept out of sources."
  scope := "Counts all square matrices Matrix n n K over any finite field K ([Field K] [Fintype K] \
    [Fintype n] [DecidableEq n]), so the normalized count is the exact uniform-matrix probability, \
    with no sampling-algorithm, circuit, or complexity assumptions. Proves the finite \
    non-asymptotic bound 1 - (|K| : ℝ)⁻¹ ^ ((|n| - r) ^ 2 / 2) < #{A | (|n| - r) ^ 2 / (4 * \
    Nat.log |K| |n| + 6) ≤ A.rigidity r} / Fintype.card (Matrix n n K) with integer floor division \
    and explicit exponential error. The probability tends to 1 whenever |n| - r → ∞, the floor is \
    positive once 4 * Nat.log |K| |n| + 6 ≤ (|n| - r) ^ 2, and for fixed field size and r ≤ (1 - \
    ε) n (fixed ε > 0) it yields Lokam's positive Ω((n - r)² / log n) order (whereas slower growth \
    such as |K| = 2, |n| = 2^(k²), r = |n| - k leaves ⌊k² / (4k² + 6)⌋ = 0). Lokam's Zariski-open \
    infinite-field remark and Open Question 2.1 are outside this entry; paywalled historical \
    reference Valiant1977 (LNCS 53) was cited through Lokam §2.1, was not inspected directly, and \
    is kept out of sources. Outside-fleet source check (reviewer-codex-edemaine): \
    https://github.com/cslib-community/cslib-frontier/pull/7534#pullrequestreview-6013720219"

register_result "alman-williams-consecutive-layer-interpolation" where
  title := "Integer multilinear interpolation on consecutive Hamming layers"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanWilliams2017, theorem := "Lemma 3.2",
      locator := "§3, arXiv v2, printed p. 6 (PDF p. 7)" }
  ]
  theorems := [Cslib.exists_multilinear_of_consecutive_weights]
  review := .externalAgentReviewed
  reviewNote := "reviewer-9a750e38-7803. Outside-fleet source check: \
    https://github.com/cslib-community/cslib-frontier/pull/7803#pullrequestreview-6016309173 \
    Audit baseline commit 054ba6cdd8e4."
  scope := "Prescribes any integer value per weight on a band of t consecutive layers. \
    The polynomial has total degree at most t - 1 and individual degree at most one. \
    Lean uses k ≤ |x| < k + t where the paper uses k + 1 ≤ |z| ≤ k + r, and drops the \
    dimension hypothesis n ≥ k + t by prescribing values only on existing layers."
