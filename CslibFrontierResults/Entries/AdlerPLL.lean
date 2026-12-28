/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.ODE.Adler

/-!
# Adler's equation: locking of injected oscillators and first-order phase-locked loops
-/

register_result "adler-locking-condition" where
  title := "Adler's locking condition for an oscillator with an injected signal"
  topic := "circuit theory"
  sources := [
    { paper := Adler1946, theorem := "Locking condition, Eqs. (13a) and (15c)",
      locator := "§III, Eqs. 9b and 12b p. 354, Eq. 13a p. 355; §V, Eqs. 15a and 15c \
        p. 355; §VII (unstable rest position of the pendulum model) p. 357" }
  ]
  theorems := [
    Cslib.ForMathlib.Adler.field_eq_zero_iff,
    Cslib.ForMathlib.Adler.not_isLyapunovStableAt,
    Cslib.ForMathlib.Adler.locks_iff,
    Cslib.ForMathlib.Adler.not_isLyapunovStableAt_of_abs_eq,
    Cslib.ForMathlib.Adler.not_locks_of_abs_eq,
    Cslib.ForMathlib.Adler.not_locks_of_lt_abs
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Adler (Proc. \
    IRE 34(6), June 1946, printed pp. 353-357): visually verified §III Eqs. (9b), (12b), (13a), §V \
    Eqs. (15a), (15c), and §VII unstable pendulum position (p. 357). Opened Adler.field, \
    Adler.Locks, IsLyapunovStableAt, and all six registered theorems in Adler.lean; all \
    hypotheses, quantifiers, and boundary conventions match the source and scope. Pinned source: \
    https://www.worldradiohistory.com/Archive-IRE/40s/IRE-1946-06.pdf (Proc. IRE 34(6), June 1946, \
    pp. 351-357; SHA-256 13102a20270cf9ff). Prior non-author PR #10542 checks (90f622199b77 and \
    printed pp. 354-357 at 7b96407ba654): \
    https://github.com/cslib-community/cslib-frontier/pull/10542#issuecomment-7366624804 and \
    https://github.com/cslib-community/cslib-frontier/pull/10542#pullrequestreview-6167428656."
  scope := "Global solutions (Mathlib's IsIntegralCurve, defined for all real t) of Adler's \
    equation φ̇ = Δω - K sin φ with K > 0; this is Eq. 9b, dα/dt = -B sin α + Δω₀, with K for \
    B, Δω for Δω₀ and φ for α. Adler obtains this equation for weak injection with circuit \
    time constants short relative to the beat period. His K_A = Δω₀ / B (Eq. 15a) is Δω / K. Write \
    a = arcsin (Δω / K). For |Δω| ≤ K the equilibria are exactly a + 2πk and π - a + 2πk \
    (sin a = Δω / K, Eq. 12b), and the π - a + 2πk are not Lyapunov stable (the pendulum's \
    unstable position π - α∞ in §VII). Cslib.ForMathlib.Adler.Locks K Δω φ is defined here as \
    convergence to a Lyapunov-stable equilibrium. The stability notions IsLyapunovStableAt and \
    IsExponentiallyStableAt are the standard forward ones: they quantify over solutions on \
    [0, ∞) (IsIntegralCurveOn on Ici 0) and require such a solution from every point near the \
    equilibrium. For |Δω| < K (Eq. 13a, |K_A| < 1 in Eq. 15c) a solution \
    locks iff it does not start at an unstable equilibrium; at |Δω| = K no equilibrium is \
    Lyapunov stable, so no solution locks although every solution converges to an equilibrium \
    (Cslib.ForMathlib.Adler.tendsto_equilibrium); for |Δω| > K no solution converges. Adler \
    derives the synchronization criterion from the steady-state equation. Section VII describes \
    the horizontal position at the critical speed and the two return directions on either side \
    of the unstable position. The library classifies starts exactly at the unstable position \
    and uses Lyapunov stability to classify locking at the boundary. The rate of locking is the \
    entry adler-pull-in-closed-form and the drift outside the range is adler-cycle-slipping."

register_result "adler-pull-in-closed-form" where
  title := "Adler's closed-form pull-in transient and exponential locking"
  topic := "circuit theory"
  sources := [
    { paper := Adler1946, theorem := "Eq. (20a) and footnote 13; Eqs. (14a)–(14c) at Δω₀ = 0",
      locator := "§IV, Eqs. 14a–14c p. 355; §V, Eqs. 15a, 16 and 17a–b p. 355; §VI, \
        Eqs. 20a–b and footnote 13 (on Eq. 20a) p. 356" }
  ]
  theorems := [
    Cslib.ForMathlib.Adler.ratio_eq,
    Cslib.ForMathlib.Adler.isExponentiallyStableAt,
    Cslib.ForMathlib.Adler.exists_tendsto_exp
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Adler (Proc. \
    IRE 34(6), June 1946, printed pp. 355-356): visually verified §IV Eqs. (14a)-(14c), §V Eqs. \
    (15a), (16), (17a)-(17b), and §VI Eqs. (20a)-(20b) with footnote 13. Verified algebraically \
    that ratio_eq matches both tanh and coth branches of Eq. (20a) and Eq. (14a) at zero offset, \
    and opened IsExponentiallyStableAt; all extensions are accurately documented in scope. Pinned \
    source: https://www.worldradiohistory.com/Archive-IRE/40s/IRE-1946-06.pdf (Proc. IRE 34(6), \
    June 1946, pp. 351-357; SHA-256 13102a20270cf9ff). Prior non-author PR #10542 checks \
    (90f622199b77 and printed pp. 354-357 at 7b96407ba654): \
    https://github.com/cslib-community/cslib-frontier/pull/10542#issuecomment-7366624804 and \
    https://github.com/cslib-community/cslib-frontier/pull/10542#pullrequestreview-6167428656."
  scope := "Global solutions of φ̇ = Δω - K sin φ with K > 0 as in adler-locking-condition, \
    inside the locking range |Δω| < K. Write a = arcsin (Δω / K) and \
    λ = √(K² - Δω²), which is Adler's B √(1 - K_A²). Along every solution that does not start \
    at an unstable equilibrium π - a + 2πk, sin ((φ t - a) / 2) / sin ((φ t - (π - a)) / 2) \
    equals its value at t = 0 times exp (-λ t), for every real t \
    (Cslib.ForMathlib.Adler.ratio_eq, stated for |Δω| ≤ K). From it: each a + 2πk is locally \
    exponentially stable at the rate λ (IsExponentiallyStableAt, with an existential uniform \
    constant M; the proof uses M = π / cos a internally), and every such solution converges to \
    some a + 2πk with |φ t - (a + 2πk)| ≤ C exp (-λ t) for t ≥ 0. Correspondence with the \
    source, for 0 < Δω < K (0 < K_A < 1): Eq. 20a gives \
    tan (α / 2) = 1 / K_A - (√(1 - K_A²) / K_A) tanh (λ (t - t₀) / 2) for sin α₁ > K_A, \
    and the same with coth for tanh for sin α₁ < K_A (footnote 13). \
    Cslib.ForMathlib.Adler.ratio_eq is a reformulation of both transient branches: the ratio is \
    written without poles, so one equation covers both, with the initial ratio in place of the \
    constant t₀. The starts with sin α₁ = K_A are the equilibria a + 2πk and π - a + 2πk, where \
    φ is constant and neither branch applies; Cslib.ForMathlib.Adler.ratio_eq excludes the \
    unstable ones, and at a + 2πk the ratio stays 0. The inequality is not sign-free: for \
    -K < Δω < 0 it reverses (at K_A = -1/2 and α₁ = 0, sin α₁ > K_A, yet the solution follows \
    the coth branch, decreasing from 0). For -K < Δω < 0 the correspondence goes through the \
    reflection φ ↦ -φ, Δω ↦ -Δω, which maps solutions to solutions and K_A to -K_A, and gives \
    the same formula with tanh for sin α₁ < K_A and coth for sin α₁ > K_A. Eq. 20a divides by \
    K_A and does not cover Δω = 0. There a = 0, the ratio is -tan (φ t / 2) away \
    from its poles, and Cslib.ForMathlib.Adler.ratio_eq says \
    tan (φ t / 2) = tan (φ 0 / 2) exp (-K t), the exact solution of Eq. 14a, whose linearization \
    14b has the solution 14c, α = α₁ exp (-B t). Extensions not in the source: the boundary \
    identity at |Δω| = K, where the rate is 0 and the ratio is constant, and the Lyapunov rate \
    bounds (Cslib.ForMathlib.Adler.isExponentiallyStableAt, \
    Cslib.ForMathlib.Adler.exists_tendsto_exp). Adler describes the aperiodic approach to steady \
    state (§IV, p. 355) and gives the closed-form transient (Eq. 20a, p. 356). Adler's general \
    integral (Eqs. 17a–b) is not stated as such; the transient outside the locking range is the \
    entry adler-cycle-slipping."

register_result "adler-cycle-slipping" where
  title := "Unbounded phase drift outside Adler's locking range"
  topic := "circuit theory"
  sources := [
    { paper := Adler1946, theorem := "§V (Phenomena outside the locking range)",
      locator := "§V, Eq. 16 p. 355 and the range B(K - 1) ≤ dα/dt ≤ B(K + 1) p. 356" }
  ]
  theorems := [
    Cslib.ForMathlib.Adler.abs_deriv_ge,
    Cslib.ForMathlib.Adler.add_mul_le,
    Cslib.ForMathlib.Adler.tendsto_atTop,
    Cslib.ForMathlib.Adler.tendsto_atBot
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Adler (Proc. \
    IRE 34(6), June 1946, printed pp. 355-356): visually verified §V Eq. (16) (p. 355) and \
    derivative range B(K - 1) <= d alpha/dt <= B(K + 1) (p. 356). Opened Adler.field and all four \
    registered theorems in Adler.lean; statements match scope and honestly omit the beat frequency \
    Eq. (18a) and upper derivative bound. Pinned source: \
    https://www.worldradiohistory.com/Archive-IRE/40s/IRE-1946-06.pdf (Proc. IRE 34(6), June 1946, \
    pp. 351-357; SHA-256 13102a20270cf9ff). Prior non-author PR #10542 checks (90f622199b77 and \
    printed pp. 354-357 at 7b96407ba654): \
    https://github.com/cslib-community/cslib-frontier/pull/10542#issuecomment-7366624804 and \
    https://github.com/cslib-community/cslib-frontier/pull/10542#pullrequestreview-6167428656."
  scope := "Global solutions of φ̇ = Δω - K sin φ as in adler-locking-condition, with K ≥ 0. \
    |φ̇ t| ≥ |Δω| - K at every t, which is positive for |Δω| > K (Adler's |K_A| > 1); for \
    K_A > 1 this is the lower end of Adler's range B(K_A - 1) ≤ dα/dt ≤ B(K_A + 1), whose \
    upper end is not stated. φ 0 + (Δω - K) t ≤ φ t for t ≥ 0 and every Δω, so φ → +∞ for \
    Δω > K and φ → -∞ for Δω < -K: the phase slips cycles without bound and never settles \
    (Cslib.ForMathlib.Adler.not_locks_of_lt_abs, registered in adler-locking-condition). Adler's \
    average beat frequency B √(K_A² - 1), that is √(Δω² - K²) here (Eq. 18a, p. 356), is not \
    proved; neither are the periodicity of the slips nor the beat waveform."
