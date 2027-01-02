/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.Polyphase

/-!
# Polyphase decimation and interpolation
-/

register_result "polyphase-decimation" where
  title := "Polyphase reconstruction and low-rate decimation filters"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Polyphase decomposition and implementation of decimation filters",
      locator := "Ch. 4, §4.7.3, (4.105)–(4.107), p. 197 and §4.7.4, (4.109), Figure 4.40, \
        pp. 199–200" }
  ]
  theorems := [
    Cslib.DiscreteTime.polyphase_reconstruct,
    Cslib.DiscreteTime.decimate_convolution_polyphase
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent codex-polyphase-review checked both statements \
    against the third edition MIT OCW PDF at fe5cff6ba7. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25233#issuecomment-8265123834"
  scope := "For positive integer M the quotient and remainder select the unique contributing \
    phase in the delayed reconstruction sum. Decimating a bilateral complex convolution equals \
    summing the low-rate phase filters applied to delayed, decimated inputs. We assume absolute \
    summability of each retained convolution series. No z-transform or operation count is claimed."

register_result "polyphase-interpolation" where
  title := "Polyphase interpolation by interleaving low-rate filter outputs"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Polyphase decomposition and implementation of interpolation filters",
      locator := "Ch. 4, §4.7.3, (4.105)–(4.107), p. 197 and §4.7.5, Figures 4.41–4.43, \
        pp. 200–201" }
  ]
  theorems := [
    Cslib.DiscreteTime.interleave_sum,
    Cslib.DiscreteTime.polyphase_interpolate,
    Cslib.DiscreteTime.interpolation_sum
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent interp_check checked the three statements at \
    3b78d2d39a against the third edition MIT OCW PDF and diagrams. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25271#issuecomment-8266951308"
  scope := "For every positive expansion factor, each output phase of the interpolator is the \
    low-rate convolution with that phase of the filter. Delaying and adding the expanded \
    branches gives all samples, including negative indices. Reindexing preserves the totalized \
    sum without asserting convergence or a computational cost."
