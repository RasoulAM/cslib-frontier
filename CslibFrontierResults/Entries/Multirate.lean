/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.Multirate

/-!
# Expansion and multirate filtering
-/

register_result "multirate-filter-interchange" where
  title := "Zero insertion and the two noble identities"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Expander spectrum and interchange of filtering with a compressor or expander",
      locator := "Ch. 4, §4.6.2, (4.85), p. 185 and §4.7.1, Figures 4.31–4.32, pp. 194–195" }
  ]
  theorems := [
    Cslib.DiscreteTime.dtft_expand,
    Cslib.DiscreteTime.decimate_expand_convolution,
    Cslib.DiscreteTime.expand_convolution
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent codex-multirate-review checked all three statements \
    against the third edition MIT OCW PDF at eb51b6255d. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25228#issuecomment-8265081939"
  scope := "For positive integer rates and bilateral complex sequences, expansion multiplies \
    the frequency argument in cycles per sample. Both filtering diagrams agree sample by \
    sample with the high-rate impulse response obtained by zero insertion. Reindexing also \
    covers nonsummable sums under the zero convention. No convergence or cost bound is claimed."

register_result "rate-change-commutation" where
  title := "When expansion and decimation commute"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Commutation of expansion and compression on arbitrary inputs",
      locator := "Ch. 4, Problem 4.38(a)–(b), Figure P4.38, p. 251" }
  ]
  theorems := [Cslib.DiscreteTime.decimate_expand_eq_expand_decimate_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent codex-rate-review checked Problem 4.38(a)–(b) and \
    Figure P4.38 in the third edition MIT OCW PDF at 379701f43f. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25249#issuecomment-8265986921"
  scope := "Both orders give the same bilateral complex sequence for every input exactly \
    when the rates are coprime, with positive expansion rate. This covers rates 2 and 3 and \
    extends the textbook to decimation by zero, which repeats the sample at index zero. \
    The necessity proof separates the outputs with a single impulse. Neither diagram filters."
