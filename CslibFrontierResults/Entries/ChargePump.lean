/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.ChargePumpImpulse

/-!
# Charge-pump phase-lock loops: the impulse model
-/

register_result "charge-pump-pll-gardner-stability-limit" where
  title := "Gardner's stability limit of the sampled second-order charge-pump PLL"
  topic := "circuit theory"
  sources := [
    { paper := Gardner1980, theorem := "Eq. 14, with Eqs. A14–A15",
      locator := "Eqs. 9–10, p. 1851; Eqs. 13–14, p. 1852; Appendix, Eqs. A6 and A13–A15, \
        p. 1857" }
  ]
  theorems := [
    Cslib.Electrical.ChargePump.isSchurStable_gardnerMap_iff,
    Cslib.Electrical.ChargePump.impulseMap_seriesRC
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    Gardner1980 (DOI 10.1109/TCOM.1980.1094619) is IEEE paywalled and could not be retrieved for \
    direct verification of Eqs. (9)-(10), (13)-(14), (A6), (A13)-(A15). Lean statements and \
    definitions in ChargePumpImpulse.lean and SchurStable.lean were inspected with no internal \
    defect found. Prior PR #10575 non-author reviews (at aa084fbb9902 checking algebraic Eqs. 14, \
    18, 19: https://github.com/cslib-community/cslib-frontier/pull/10575#issuecomment-7364289382; \
    and at f196b38db294 checking Eqs. 9-10, 14, and A14-A15 against the paper: \
    https://github.com/cslib-community/cslib-frontier/pull/10575#pullrequestreview-6167898829; \
    locators recorded in #9896)."
  scope := "A theorem about the impulse model, not about the exact charge-pump loop. The loop \
    is linearized at lock and each pump pulse is replaced by an impulse of the same charge at \
    the reference edge, as in Gardner's (A6), dropping the pulse width against the period; the \
    exact loop, whose pulse width depends on the state, is not covered. For the series-RC \
    filter R₂ + 1/(sC), VCO gain K₀, pump current Iₚ and input frequency ωᵢ, all positive, the \
    impulse map of the state (phase error, capacitor voltage) over one period is Gardner's \
    (A14)–(A15) with ΔΩ = 0, and it is Schur stable (every eigenvalue of modulus below 1) \
    exactly when K τ₂ < (ωᵢ τ₂)² / (π (π + ωᵢ τ₂)), with K = K₀ Iₚ R₂ / (2π) and τ₂ = R₂ C. \
    The third-order limit, Eqs. 18–19, p. 1854, is not stated as a theorem."
