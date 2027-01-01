/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.FilterBank

/-!
# Uniform filter banks
-/

register_result "uniform-filter-bank-reconstruction" where
  title := "Alias cancellation and perfect reconstruction in uniform filter banks"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Two-channel analysis and synthesis with alias cancellation",
      locator := "Ch. 4, §4.7.6, Figure 4.44 and (4.111a,b)–(4.112), pp. 202–203" }
  ]
  theorems := [
    Cslib.DiscreteTime.dtft_twoChannel,
    Cslib.DiscreteTime.dtft_filterBank,
    Cslib.DiscreteTime.filterBank_response_iff,
    Cslib.DiscreteTime.filterBank_delay_iff,
    Cslib.DiscreteTime.le_card_of_filterBank_delay,
    Cslib.DiscreteTime.filterBank_delayLine
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent bank_check verified the statements and diagram at \
    09a7939861 against the third edition MIT OCW PDF. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25322#issuecomment-8268325517"
  scope := "For absolutely summable bilateral inputs and filters, the two-channel spectrum \
    splits into direct and aliased terms. For finite banks with common positive rate M, \
    delayed reconstruction holds exactly when the direct response matches the delay and \
    every alias cancels. This extension requires at least M channels, attained by a causal \
    delay line. Ideal band projections and specific mirror filters are separate results."
