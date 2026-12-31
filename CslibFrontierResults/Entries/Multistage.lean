/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.Multistage

/-!
# Multistage sampling-rate conversion
-/

register_result "multistage-rate-conversion" where
  title := "Collapsing multistage decimation and interpolation"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Multistage decimation and interpolation",
      locator := "Ch. 4, §4.7.2, Figures 4.33–4.34 and (4.104), pp. 195–197, using the \
        cascade rule in Ch. 2, §2.4, (2.63)–(2.65), p. 30" }
  ]
  theorems := [
    Cslib.DiscreteTime.decimate_convolution_decimate,
    Cslib.DiscreteTime.convolution_expand_convolution,
    Cslib.DiscreteTime.RateStage.collapse_rate,
    Cslib.DiscreteTime.RateStage.cascade_down,
    Cslib.DiscreteTime.RateStage.cascade_up
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent stage_source checked the statements and diagrams at \
    6605ff0ed2 against the third edition MIT OCW PDF. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25294#issuecomment-8267520117"
  scope := "For bounded bilateral complex inputs and absolutely summable filters, a finite \
    cascade of positive integer rate changes has the product rate. Lifting slower filters \
    by zero insertion and convolving gives the same effective taps for decimation and the \
    reverse interpolation chain. The two-stage equations also allow a zero outer decimation \
    or initial expansion factor. No z-transform domain or operation count is claimed."
