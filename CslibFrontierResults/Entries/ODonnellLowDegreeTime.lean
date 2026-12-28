/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.LowDegreeTime

/-!
# Collected results: the Low-Degree Algorithm
-/

register_result "odonnell-low-degree-time" where
  title := "The Low-Degree Algorithm and four applications"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Low-Degree Algorithm and Corollaries 3.32–3.35",
      locator := "arXiv:2105.10386v1, §3.4, printed pp. 81–82" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.computableInPolyTime_lowDegreeVotes,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes_totalInfluence_le,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes_monotone,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes_noiseSensitivity_le,
    Cslib.MachineLearning.UniformLearning.learns_lowDegreeVotes_decisionTreeClass
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.lowDegreeMasks_perm,
    Cslib.MachineLearning.UniformLearning.lowDegreeLearner_eq_spectrumCircuit,
    Cslib.MachineLearning.UniformLearning.length_encDegreeSample,
    Cslib.MachineLearning.UniformLearning.card_lowDegreeMasks_le_two_add_sq_pow
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.4, Low-Degree Algorithm and Corollaries 3.32-3.35, printed pp. \
    81-82): native polytime TM lowDegreeVotes matches the Low-Degree Algorithm and all four \
    corollaries (bounded total influence, monotone functions, bounded noise sensitivity, and \
    decision trees) in time poly(n^t, 1/eps). Pinned source: arXiv:2105.10386v1 (May 2021), \
    https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "For 0 < ε ≤ 1/2 and weight at most ε/2 above degree t ≥ 1, use the unary \
    cutoff min(t,n) and a uniform batch of ⌈80 (2 + (n^t)^2)^2 / ε⌉ examples. The machine \
    generates all masks and outputs signed parity instructions for a majority circuit. \
    Failure is at most 1/10. Time is polynomial in n^t and 1/ε. The circuit learner \
    learns the four classes at degrees ⌈2K/ε⌉ for K ≥ 1, \
    ⌈2√n/ε⌉, ⌈1/η⌉ for 0 < η ≤ 1/2 and ⌈log₂(s/ε)⌉ for s ≥ 1 respectively. \
    The asymptotic forms in the book follow for n ≥ 2."
