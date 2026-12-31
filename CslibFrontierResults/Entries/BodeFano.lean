/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.BodeFano

/-!
# The Bode–Fano limit on broadband matching
-/

register_result "bode-fano-integral" where
  title := "Bode–Fano integral: ∫₀^∞ ln(1/|ρ(iω)|) dω ≤ π/(RC) for a parallel R–C load"
  topic := "circuit theory"
  sources := [
    { paper := Bode1945,
      theorem := "Limit on the integral of the return loss at a terminal with shunt capacity",
      locator := "Ch. 16, §16.3, pp. 363–367, Eqs. (16-12)–(16-13)" }
  ]
  theorems := [
    Cslib.Electrical.BodeFano.integral_returnLoss_le,
    Cslib.Electrical.BodeFano.PositiveRealPair.integral_returnLoss_parallelRC_le,
    Cslib.Electrical.BodeFano.PositiveRealPair.integral_returnLoss_seriesRL_le,
    Cslib.Electrical.Immittance.PositiveReal.integral_returnLoss_parallelRC_le,
    Cslib.Electrical.Immittance.PositiveReal.integral_returnLoss_seriesRL_le,
    Cslib.Electrical.BodeFano.mul_log_le_of_norm_le,
    Cslib.Electrical.BodeFano.PositiveRealPair.parallelRC_band_le,
    Cslib.Electrical.BodeFano.PositiveRealPair.seriesRL_band_le,
    Cslib.Electrical.Immittance.PositiveReal.parallelRC_band_le,
    Cslib.Electrical.Immittance.PositiveReal.seriesRL_band_le
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Bode (1945, \
    Ch. 16, §16.3, printed pp. 363-367, DLI/Internet Archive scan): visually verified Eqs. (16-7), \
    (16-12)-(16-13), and flat-band Eqs. (16-15)-(16-16). Opened PositiveRealPair, \
    Immittance.PositiveReal, returnLoss, and all six registered theorems in BodeFano.lean; \
    statements match Bode's inequality and flat-band bounds with scope accurately noting the \
    omitted equality slack (without claiming the Eq. (16-8) two-port reflection-coefficient link \
    |rho| = |Gamma|). Pinned source: \
    https://ia600708.us.archive.org/8/items/dli.ernet.15701/15701-\
    Network%20Analysis%20And%20%20Feedback%20Amplifier%20Design.pdf \
    (Bode 1945, D. Van Nostrand, PDF SHA-256 cde1c78319108b80; OCR text SHA-256 e16d90c6ddfec663). \
    Locators were originally recorded in #11354; Pozar (2012, §5.9, Eqs. (5.79)-(5.80)) states the \
    matching-network reflection-coefficient form via |rho| = |Gamma| and is not cited as a source \
    here. Subsequently expanded with the four newly registered BodeFano.PositiveRealPair.* ℝ[X] \
    circuit-form lifts (from which the four ℚ-coefficient Immittance.PositiveReal corollaries \
    follow); downgraded to .recorded because those four newly registered lifts await a separate \
    non-author primary-source check."
  scope := "For a > 0 and a rational function G = n/d with real coefficients (n, d : ℝ[X]) that \
    is positive real in this representation (d(s) ≠ 0 and Re G(s) ≥ 0 for Re s > 0), \
    ρ = (W - 1)/(W + 1) with W(s) = a s + G(s) satisfies ∫₀^∞ log(1/|ρ(iω)|) dω ≤ π/a, with the \
    integrand integrable on (0, ∞). For a parallel R-C load seen through a positive-real rational \
    admittance Y' (W = R(sC + Y')) with ρ measured at the load resistor R, this is π/(RC); for a \
    series R-L load with a positive-real rational impedance Z' (W = (sL + Z')/R) and ρ measured \
    at R, it is πR/L. The BodeFano.PositiveRealPair.* theorems hold for real-coefficient rational \
    functions Y' = n/d and Z' = n/d (n, d : ℝ[X]); the Immittance.PositiveReal.* corollaries \
    specialize them to rational-coefficient rational functions (Immittance, List ℚ coefficients). \
    Flat-band corollaries (for 0 < Γ₀ and bands in [0, ∞)): |ρ(iω)| ≤ Γ₀ away from zeros of d on \
    [ω₁, ω₂] (0 ≤ ω₁ ≤ ω₂) gives (ω₂ - ω₁) log(1/Γ₀) ≤ π/a; in hertz (0 ≤ f₁ ≤ f₂), \
    2(f₂ - f₁)RC log(1/Γ₀) ≤ 1 and 2(f₂ - f₁)L log(1/Γ₀) ≤ R away from denominator zeros of Y' \
    or Z' on the band. Bode states the limit for this ρ, with an equality: π/(RC) minus a term in \
    the zeros of ρ in Re s > 0; the equality form is not proved here."
