/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.ConfidenceTime

/-!
# Collected results: testing and boosting from random examples
-/

register_result "odonnell-validation-time" where
  title := "Checking a hypothesis on fresh uniform examples"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.40(a)",
      locator := "arXiv:2105.10386v1, §3.6, printed p. 89, with §3.4, pp. 78–79" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.Validation.computableInO_check,
    Cslib.MachineLearning.UniformLearning.Validation.checkTime_le,
    Cslib.MachineLearning.UniformLearning.Validation.check_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.Validation.computableInO_plan,
    Cslib.MachineLearning.UniformLearning.Validation.plan_bounds,
    Cslib.MachineLearning.UniformLearning.Validation.computableInPolyTime_runCode,
    Cslib.MachineLearning.UniformLearning.Validation.runCode_evalPrefix
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.6, Exercise 3.40(a), printed p. 89, with Section 3.4, pp. \
    78-79): native multitape machines Validation.plan and Validation.check match hypothesis \
    testing for circuits of size <= T (accept <= eps/2, reject > eps with probability >= 1 - \
    delta) in time poly(n, T, 1/eps) * log(1/delta). Pinned source: arXiv:2105.10386v1 (May 2021), \
    https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "For 0 < ε ≤ 1/2 and 0 < δ ≤ 1/2, the first machine computes the batch size and \
    cutoff from unary ⌈8/ε⌉ and binary ⌈log(2/δ)⌉. On fresh uniform examples the test accepts \
    error at most ε/2 and rejects error above ε except with probability at most δ. With a \
    polynomial-time evaluator and code length at most T, the clock is poly(n,T,1/ε) log(1/δ)."

register_result "odonnell-confidence-time" where
  title := "Amplifying confidence from random examples"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 3.40(b)",
      locator := "arXiv:2105.10386v1, §3.6, printed pp. 89–90, with §3.4, pp. 78–79" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.Validation.computableInO_boost,
    Cslib.MachineLearning.UniformLearning.Validation.boostTime_le,
    Cslib.MachineLearning.UniformLearning.Validation.boost_eq,
    Cslib.MachineLearning.UniformLearning.Validation.size_program_le,
    Cslib.MachineLearning.UniformLearning.Validation.boost_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.Validation.plan_sufficient,
    Cslib.MachineLearning.UniformLearning.Validation.computableInPolyTime_trainBlock,
    Cslib.MachineLearning.UniformLearning.Validation.selected_mean_le,
    Cslib.MachineLearning.UniformLearning.Validation.amplifier_failure_le,
    Cslib.MachineLearning.UniformLearning.Validation.computableInPolyTime_winner,
    Cslib.MachineLearning.UniformLearning.Validation.winner_eq_selectBest
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.6, Exercise 3.40(b), printed pp. 89-90, with Section 3.4, pp. \
    78-79): native multitape TM Validation.boost matches confidence amplification from 9/10 at \
    error eps/2 to 1 - delta at error eps in time poly(n, T, 1/eps) * log(1/delta), explicitly \
    noting and correcting O'Donnell's printed eps typo. Pinned source: arXiv:2105.10386v1 (May \
    2021), https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "For 0 < ε, δ ≤ 1/2, suppose a polynomial-time trainer on T-padded inputs \
    achieves error ε/2 with probability at least 9/10. The amplifier achieves error ε \
    with probability at least 1 − δ. It selects a circuit per prefix by local validation \
    and writes a fixed layout of subcircuits and labeled minterms. If the cube is smaller \
    than the prefix count the layout uses the minterms. Generation including selection \
    takes poly(n,T,1/ε) log(1/δ) time, correcting ε as in (a). This counts writing the \
    circuit instructions and excludes acquiring the supplied independent uniform examples, \
    converting an interactive learner to batch form and expanding fixed wiring."
