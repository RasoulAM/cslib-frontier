/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime

/-!
# Collected results: estimating one coefficient from examples
-/

register_result "odonnell-coefficient-time" where
  title := "Streaming estimation of a Fourier coefficient from accuracy and confidence inputs"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.30",
      locator := "arXiv:2105.10386v1, §3.4, printed p. 80" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInO_coefficientRequest,
    Cslib.MachineLearning.UniformLearning.computableInO_coefficientTally,
    Cslib.MachineLearning.UniformLearning.estimationTime_le,
    Cslib.MachineLearning.UniformLearning.estimate_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.tallyTime_le,
    Cslib.MachineLearning.UniformLearning.tallyMean_coefficientTally,
    Cslib.MachineLearning.UniformLearning.coefficientTally_failure_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.4, Proposition 3.30, printed p. 80): two-stage multitape TM \
    (coefficientRequest and coefficientTally) matches the O(log(1/delta)/eps^2) sample count, \
    error < eps with probability >= 1 - delta, and combined poly(n, 1/eps) * log(1/delta) time \
    bound. Pinned source: arXiv:2105.10386v1 (May 2021), https://arxiv.org/pdf/2105.10386v1.pdf \
    (419 pp., SHA-256 624b33577351086b)."
  scope := "For 0 < ε, δ ≤ 1/2 the inputs are a mask and separate unary precisions \
    a = ⌈1/ε⌉ and b = ⌈log(2/δ)⌉. The first multitape machine requests m = 2a²b independent \
    uniform labeled examples. The second reads the mask and framed response and emits a \
    unary count r representing (m-2r)/m with the known request length. Error is below ε \
    except with probability at most δ. Both stages together take poly(n,1/ε) log(1/δ) time, \
    including response length. The example service supplies the labels. The precision \
    inputs are finite encodings, with no conversion from arbitrary real numbers."
