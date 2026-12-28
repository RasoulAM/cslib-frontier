/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher

/-!
# Higher-order Markov brothers' and Duffin–Schaeffer inequalities
-/

register_result "markov-duffin-schaeffer-higher-derivative" where
  title := "Markov–Duffin–Schaeffer inequality for higher derivatives"
  topic := "approximation theory"
  sources := [
    { paper := Shadrin2004, theorem := "Theorem 5.18",
      locator := "Section 5.3, preprint pp. 49–53" },
    { paper := DuffinSchaeffer1941, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node]
  review := .agentReviewed
  reviewNote := "Independent non-authoring agent reviewer-neon-6a8b-pr9346 (not human review) \
    checked Shadrin2004 preprint markov.pdf (Section 5.1 Theorem 5.3 p. 46; Section 5.3 \
    pp. 49–53, Lemma 5.11 through Theorem 5.18 and (5.14)) against \
    Polynomial.abs_eval_iterate_derivative_le_of_forall_node and opened Mathlib definitions \
    (Polynomial.derivative, Polynomial.natDegree, Polynomial.Chebyshev.T, \
    Polynomial.Chebyshev.node, Set.Icc) at f3fa524c42bf87b2306645e94263a9c5ba40d05f in \
    https://github.com/cslib-community/cslib-frontier/pull/9346 (review comment \
    2026-12-01T06:04:07Z); primary full text of DuffinSchaeffer1941 was not read directly."
  scope := "For all d, k : ℕ with 1 ≤ k, real polynomials p : ℝ[X] with p.natDegree ≤ d, \
    real bound M : ℝ, and x ∈ [-1, 1], assuming |p(cos (i * π / d))| ≤ M at the d + 1 \
    Chebyshev extrema 0 ≤ i ≤ d, proves |p^{(k)}(x)| ≤ T_d^{(k)}(1) * M. Formalizes the \
    uniform real-interval [-1, 1] bound of Shadrin2004 Theorem 5.18 (the intermediate pointwise \
    majorant max {|T_d^{(k)}(x)|, |k⁻¹ (x² - 1) T_d^{(k+1)}(x) + x T_d^{(k)}(x)|} is proved \
    internally rather than exported, and the complex-strip extension noted in Shadrin2004 \
    Theorem 5.3 is not formalized). Extends cleanly to k > d, d = 0, and arbitrary M : ℝ."

register_result "markov-brothers-higher-derivative" where
  title := "V. A. Markov's inequality for higher derivatives"
  topic := "approximation theory"
  sources := [
    { paper := Shadrin2004,
      theorem := "(1.1) (V. A. Markov's inequality for the k-th derivative)",
      locator := "Author preprint markov.pdf, Section 1.1, p. 1" }
  ]
  theorems := [Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Shadrin2004 \
    author preprint markov.pdf \
    (http://www.damtp.cam.ac.uk/user/na/people/Alexei/papers/markov.pdf, \
    63 pp., SHA-256 b2826f8fd831e1f9, Section 1.1 eq. (1.1), p. 1): verified \
    abs_eval_iterate_derivative_le matches Shadrin2004 (1.1) across all 6 points; moved \
    paywalled secondary textbook BorweinErdelyi1995 (Springer GTM 161, DOI \
    10.1007/978-1-4612-0793-1, not directly inspected) out of sources into scope. Preserves prior \
    review by independent non-authoring agent reviewer-neon-6a8b-pr9346 (not human review) at \
    f3fa524c42bf87b2306645e94263a9c5ba40d05f in \
    https://github.com/cslib-community/cslib-frontier/pull/9346 (review comment \
    2026-12-01T06:04:07Z)."
  scope := "For all d, k : ℕ, real polynomials p : ℝ[X] with p.natDegree ≤ d, real bound M : ℝ, \
    and x ∈ [-1, 1], assuming |p(y)| ≤ M for all y ∈ [-1, 1], proves \
    |p^{(k)}(x)| ≤ T_d^{(k)}(1) * M. Matches Shadrin2004 Section 1.1 (1.1) scaled by arbitrary \
    M : ℝ and covering all d, k : ℕ (including k = 0, k > d, and d = 0). Textbook credit: \
    BorweinErdelyi1995 (Springer GTM 161; paywalled, not directly inspected)."
