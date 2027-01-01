/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Arith.Polyphase

/-!
# Polyphase FIR arithmetic costs
-/

register_result "polyphase-fir-cost" where
  title := "Exact arithmetic savings for polyphase FIR decimation and interpolation"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Polyphase implementation of decimation and interpolation filters",
      locator := "Ch. 4, §§4.7.4–4.7.5, Figures 4.38–4.43, pp. 199–201" }
  ]
  theorems := [
    Cslib.Query.Polyphase.eval_compress,
    Cslib.Query.Polyphase.eval_interpolate,
    Cslib.Query.Polyphase.cost_compress,
    Cslib.Query.Polyphase.cost_block,
    Cslib.Query.Polyphase.compare_compress,
    Cslib.Query.Polyphase.compare_expand
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent fir_check verified the counts, hypotheses and diagrams \
    at 6b5031641420 against the third edition MIT OCW PDF. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25313#issuecomment-8268126207"
  scope := "Derived counts for the textbook diagrams with supplied coefficients and samples. \
    For N taps and positive rate M, one retained sample costs N complex multiplications and \
    N−1 additions. Interleaving M outputs costs N multiplications and N−M additions, using \
    truncated subtraction. The decimator combines branches at the low rate. The interpolator \
    selects a phase without adding inserted zeros. The dense baseline uses M independent dot \
    products. These are arithmetic queries, excluding memory and indexing."
