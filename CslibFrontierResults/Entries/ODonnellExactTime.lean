/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.ExactTime

/-!
# Collected results: exact learning of low-degree functions
-/

register_result "odonnell-exact-time" where
  title := "Exact learning of low-degree functions from random examples"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 3.36",
      locator := "arXiv:2105.10386v1, §3.4, printed p. 82 and Exercise 3.36 on p. 89" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInO_exactRequest,
    Cslib.MachineLearning.UniformLearning.computableInO_exactVotes,
    Cslib.MachineLearning.UniformLearning.exactTime_le,
    Cslib.MachineLearning.UniformLearning.exactVotes_learns
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.exactMasks_perm,
    Cslib.MachineLearning.UniformLearning.eval_exactVotes
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.4, Theorem 3.36, printed p. 82, and Exercise 3.36, p. 89): \
    native multitape request and streaming-vote machines match exact learning of degree-<=k \
    Boolean functions with zero error with probability >= 9/10 using 2 * 4^k * (20 + 2n) uniform \
    examples in time poly(n^k, 2^k). Pinned source: arXiv:2105.10386v1 (May 2021), \
    https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "From unary n and k, the first machine computes scale 2^max(k−1,0) and requests \
    2 · 4^k · (20+2n) independent uniform labeled examples. The second machine enumerates \
    the masks, rounds and writes signed parity instructions for a strict-majority circuit \
    in time (n^k + 1) poly(n,2^k), including n = 0 and k = 0. On degree at most k, the \
    circuit has zero error with probability at least 9/10. The example source supplies the \
    batch. The output uses compact circuit code with a verified De Morgan interpretation."
