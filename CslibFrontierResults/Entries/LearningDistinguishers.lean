/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.ComplexityDistinguisher

/-!
# Collected results: learners and complexity distinguishers
-/

register_result "learning-complexity-distinguisher" where
  title := "Non-trivial learners give complexity distinguishers running in time 2^O(n)"
  topic := "meta-complexity"
  sources := [
    { paper := OliveiraSanthanam2017,
      theorem := "Theorem 8, (1) ⇒ (5), with Definitions 1 and 9",
      locator := "arXiv:1611.01190v1, pp. 16, 19 and 22–23" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.HasNontrivialLearner.exists_isComplexityDistinguisher
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OliveiraSanthanam2017 (arXiv:1611.01190v1, Definition 1, p. 16; Definition 9, p. 19; Theorem 8 \
    (1) => (5), pp. 22-23): faithful. All definitions (non-trivial learners, 2^O(n)-time \
    complexity distinguishers, uniform error, membership oracle model) and printed page locators \
    match exactly, and the generalization to arbitrary families C and threshold fix (1/2 + 1/n^k \
    vs 2/3 in the printed proof) are accurately documented in scope. Pinned source: \
    https://arxiv.org/pdf/1611.01190v1.pdf (arXiv:1611.01190v1, 51 pp., SHA-256 f429d1ffb3b60d9c)."
  scope := "Stated for every family C of Boolean functions on n bits, since the proof uses nothing \
    about the class; the source states C[poly(n)] for typical circuit classes C. Learners are \
    finite multi-tape fair-coin oracle machines on the input n in unary, whose membership oracle \
    reads a request word as n bits; for all large n they halt within T(n) = 2^n / n^ω(1) steps \
    against every membership oracle and, on members of C, except with probability 1/n, output \
    the word of a De Morgan circuit with error at most 1/2 - 1/n^k, for a fixed k. The \
    distinguisher is realized by one oracle machine under a clock c 2^(d n), and its two \
    probability bounds hold for all large n. Its acceptance threshold is the advantage of a weak \
    learner, not the 2/3 of the printed proof. No BPP-natural or P-natural property is claimed, \
    and the other implications of Theorem 8 are not formalized."
