/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime

/-!
# Collected results: the Goldreich–Levin algorithm
-/

register_result "odonnell-goldreich-levin" where
  title := "The Goldreich–Levin algorithm with a worst-case polynomial clock"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Goldreich–Levin Theorem",
      locator := "arXiv:2105.10386v1, §3.5, printed p. 83 and proof pp. 84–85" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavyAtPrecision,
    Cslib.MachineLearning.UniformLearning.listHeavyAtPrecision_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_listHeavy,
    Cslib.MachineLearning.UniformLearning.eval_listHeavy,
    Cslib.MachineLearning.UniformLearning.uniform_not_accurate_prefix_le,
    Cslib.MachineLearning.UniformLearning.listHeavy_failure_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.5, Goldreich-Levin Theorem, printed pp. 83-85): native \
    IsOraclePPTOn machine listHeavyAtPrecision runs in worst-case poly(n, 1/tau) time with unary d \
    = ceil(8/tau^2) and outputs with probability >= 9/10 a duplicate-free list containing all \
    |hat{f}(S)| >= tau and only |hat{f}(S)| > tau/2. Pinned source: arXiv:2105.10386v1 (May 2021), \
    https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "Given membership queries and τ > 0, encode the threshold by d = ⌈8/τ²⌉. \
    A native oracle machine, polynomial in the unary parameters n and d, \
    outputs a duplicate-free list including all masks of coefficient magnitude at least τ, \
    only masks of magnitude strictly above τ/2 and at most 4/τ² masks, except with probability \
    at most 1/10. It computes m = 44 d² (n+2), samples m independent \
    triples, reuses them across all prefixes and caps the search even on bad samples."
