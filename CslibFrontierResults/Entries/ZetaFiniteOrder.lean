/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder

/-! # Collected results: Order-one growth bounds for Riemann zeta -/

register_result "zeta-finite-order" where
  title := "Order-one exponential growth bound for completed Riemann zeta (xi(x))"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §§34-38 with Part I §4 eq. (8), Part I §14 eq. (18), and Part II \
        §33 (order-<=1 exponential growth-bound step for xi(x) only; genus-0 product \
        factorization of §38 omitted)",
      locator := "J. Math. Pures Appl. (4e serie) 9 (1893), Part I §4 p. 177 (PDF p. 8) and §14 \
        eq. (18) p. 187 (PDF p. 18), Part II §33 p. 209 (PDF p. 40), Part III §§34-38 \
        pp. 210-215 (PDF pp. 41-46)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Hadamard1893 \
    (https://www.numdam.org/article/JMPA_1893_4_9__171_0.pdf, JMPA 4e serie 9, 1893, pp. 171-215, \
    46 pp. scan, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312): \
    split zeta_minus_pole_entire_growth out into zeta-minus-pole-entire-growth (original := true) \
    because Hadamard1893 §§34-38 studies exclusively xi(x) and never proves an order-<=1 bound \
    for (s - 1) zeta(s); added Part I §4 eq. (8) (p. 177 / PDF p. 8) and Part I §14 eq. (18) \
    (p. 187 / PDF p. 18) to the Hadamard1893 locator for completedRiemannZeta₀_order_one. \
    Preserves prior visual scan check notes (PR #18152; 1893 JMPA flat-top 3 confirming §§33-38 \
    and eqs. (45)-(53))."
  scope := "Intermediate order-≤ 1 growth-bound step for completedRiemannZeta₀ (Hadamard's \
    ξ(x)) only, WITHOUT constructing the genus-0 primary-factor product factorization of \
    Hadamard (1893) Part III §38 (divisor summability and general finite-order Hadamard \
    factorization are covered separately in EntireZeroCounting.lean and follow-up modules \
    #18523 / #18686). Hadamard (1893, Part III §34 eqs. (45)-(46), p. 210 / PDF p. 41) defines \
    ξ(x) = 1 / 2 - (x ^ 2 + 1 / 4) * ∫_1^∞ Ψ(t) t ^ (-3 / 4) cos ((x / 2) log t) dt with \
    Ψ(t) = ∑_{n ≥ 1} exp (-n ^ 2 π t). Under s = 1 / 2 + i x (so x ^ 2 + 1 / 4 = s (1 - s)), \
    Hadamard's ξ(x) equals (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2 everywhere on ℂ, \
    where completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) is Mathlib's \
    additive pole-removal of completedRiemannZeta s = π ^ (-s / 2) * Γ(s / 2) * riemannZeta s \
    (so ξ(x) = (1 / 2) * s * (s - 1) * completedRiemannZeta s for s ≠ 0, 1). In Hadamard \
    §§34-38 (citing §33 on p. 209, recalled as n° 33 in §38 on p. 215), Taylor coefficient \
    estimates (§§35-37, eqs. (47)-(53)) verify Part I §4 condition (8) (p. 177) with \
    α = 2 - ε, λ = 1 / 2 + ε in x ^ 2, yielding the exponential modulus bound of Part I §14 \
    eq. (18) (p. 187) and genus zero in §38. Here completedRiemannZeta₀_order_one proves the \
    global order-≤ 1 bound ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) for \
    every ε > 0 directly via functional equations, first-order Euler-Maclaurin continuation, and \
    right-half-plane Stirling bounds. Unregistered supporting bound in ZetaFiniteOrder.lean (not \
    in Hadamard §§33-38): norm_riemannZeta_le_of_re_pos proves \
    ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re for 0 < s.re and s ≠ 1."

register_result "zeta-minus-pole-entire-growth" where
  title := "Order-one exponential growth bound for pole-cleared Riemann zeta ((s - 1) zeta(s))"
  topic := "number theory"
  original := true
  sources := []
  theorems := [
    Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Hadamard1893 \
    (https://www.numdam.org/article/JMPA_1893_4_9__171_0.pdf, JMPA 4e serie 9, 1893, pp. 171-215, \
    46 pp. scan, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312; \
    PR #18152): split out from zeta-finite-order as original := true with sources := [] because \
    zeta_minus_pole_entire_growth bounds (s - 1) zeta(s) (DirichletCharacter.LFunctionTrivChar₁ \
    1), which is neither stated nor proved in Hadamard1893 §§34-38 and does not follow from an \
    upper bound on xi(x) alone; theorem proof verified sound."
  scope := "Independent formulation (original := true) proving the global order-≤ 1 exponential \
    growth bound ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ \
    (1 + ε)) for every ε > 0, where DirichletCharacter.LFunctionTrivChar₁ 1 is Mathlib's entire \
    multiplicative pole-removal of (s - 1) * riemannZeta s (taking value 1 at s = 1). Proved \
    directly via the functional equation, first-order Euler-Maclaurin continuation, cosine \
    vertical bounds, and right-half-plane Gamma bounds. Kept separate from Hadamard1893 §§34-38 \
    (which studies exclusively ξ(x) = π ^ (-s / 2) * Γ(s / 2 + 1) * (s - 1) * riemannZeta s; \
    because Γ decays exponentially along vertical lines, an upper bound on ξ does not imply one \
    on (s - 1) * riemannZeta s)."
