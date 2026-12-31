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
# Polyphase decimation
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
