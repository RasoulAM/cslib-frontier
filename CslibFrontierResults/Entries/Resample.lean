/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Arith.Resample

/-!
# Rational FIR conversion with exact arithmetic costs
-/

register_result "rational-fir-conversion" where
  title := "Correctness and arithmetic costs of rational FIR sample-rate conversion"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Changing the sampling rate by a noninteger factor and polyphase filtering",
      locator := "Ch. 4, §4.6.4, Fig. 4.29 p. 191, §§4.7.4–5 pp. 199–201" }
  ]
  theorems := [
    Cslib.Query.Polyphase.eval_resample,
    Cslib.Query.Polyphase.cost_resample,
    Cslib.Query.Polyphase.compare_resample
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent resample_check verified the diagram, hypotheses, \
    schedule and counts at b18f96bcce against the third edition MIT OCW PDF. Evidence \
    https://github.com/cslib-community/cslib-frontier/pull/25346#issuecomment-8268980589"
  scope := "Derived algorithm for an arbitrary supplied FIR on [0,N) in the textbook cascade. \
    With positive rates L and M, g = gcd(M,L) and T = ceil(N/g), a block of L/g outputs \
    costs T complex multiplications and max(T−L/g,0) additions. Each retained output agrees \
    with dense filtering. The implementation computes the phase schedule. These arithmetic \
    counts exclude addressing, scheduling and setup. Ideal filter design is separate."
