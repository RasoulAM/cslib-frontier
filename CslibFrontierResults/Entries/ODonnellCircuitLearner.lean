/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.CircuitLearner

/-!
# Collected results: uniform learning with circuit output
-/

register_result "odonnell-circuit-learner" where
  title := "Uniform-distribution PAC learning with circuit hypotheses"
  topic := "learning theory"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 3.27",
      locator := "arXiv:2105.10386v1, §3.4, printed pp. 78–79" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.SampleCircuitLearner.learns_iff,
    Cslib.MachineLearning.UniformLearning.QueryCircuitLearner.learns_iff
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.SampleCircuitLearner.eval_toQueries,
    Cslib.MachineLearning.UniformLearning.SampleCircuitLearner.queriesAtMost_toQueries,
    Cslib.MachineLearning.UniformLearning.SampleCircuitLearner.learns_toQueries_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b33577351086b), Section 3.4, Definition 3.27, printed pp. \
    78-79 (PDF pp. 90-91): access models, error range [0, 1/2], default failure bound 1/10, \
    circuit hypotheses, and random-example-to-query simulation match Definition 3.27, with \
    non-uniformity and omitted time/size bounds stated in scope."
  scope := "SampleCircuitLearner.Learns and QueryCircuitLearner.Learns take accuracy in [0,1/2] \
    and default to failure probability 1/10 for each target. Finite uniform seeds, a bounded \
    batch of independent uniform labeled examples or adaptive membership queries, and a \
    single-output De Morgan circuit. The query simulation preserves the actual circuit and \
    uses at most one query per example. This models access and success for each dimension \
    and accuracy, without imposing machine uniformity, circuit size or time bounds."
