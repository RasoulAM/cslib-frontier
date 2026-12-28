/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum

/-!
# Collected results: learning from a concentrating collection
-/

register_result "odonnell-known-spectrum" where
  title := "Polynomial-time learning from a known concentrating collection"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 3.29",
      locator := "arXiv:2105.10386v1, §3.4, printed pp. 79–81" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInPolyTime_spectrumVotes,
    Cslib.MachineLearning.UniformLearning.learns_spectrumVotes
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.length_spectrumInput,
    Cslib.MachineLearning.UniformLearning.length_spectrumVotes,
    Cslib.MachineLearning.UniformLearning.size_spectrumCircuit_le,
    Cslib.MachineLearning.UniformLearning.eval_spectrumCircuit
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.4, Theorem 3.29, printed pp. 79-81): native polytime TM \
    spectrumVotes matches learning any N-mask eps/2-concentrated Boolean function to error <= eps \
    with probability >= 9/10 from m >= 80 N^2 / eps uniform examples, emitting a bounded-size \
    circuit. Pinned source: arXiv:2105.10386v1 (May 2021), https://arxiv.org/pdf/2105.10386v1.pdf \
    (419 pp., SHA-256 624b33577351086b)."
  scope := "Given N distinct n-bit masks in any order with squared Fourier weight outside \
    them at most ε/2, take a fresh uniform batch of m examples with m ≥ 80 N² / ε, 0 < ε ≤ 1/2. \
    A native multi-tape polynomial-time machine on the framed masks and labeled batch emits \
    N m signed parity instructions feeding a strict majority. The expanded De Morgan circuit \
    has size at most 476(N m + 1) + N m (4n + 2) and error at most ε except with probability \
    at most 1/10. At the rounded-up threshold the input length and hence time are polynomial \
    in n, N and 1/ε. The source assumes identification of the collection."
