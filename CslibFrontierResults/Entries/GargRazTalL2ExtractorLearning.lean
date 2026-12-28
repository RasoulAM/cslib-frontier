/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound

/-! # Garg–Raz–Tal three-parameter L₂-extractor memory-sample lower bound -/

register_result "garg-raz-tal-l2-extractor-learning-lower-bound" where
  title := "Garg–Raz–Tal three-parameter L₂-extractor memory-sample lower bound for learning"
  topic := "statistical learning"
  sources := [
    { paper := GargRazTal2018,
      theorem := "Definition 2.1, Definition 2.3, and Theorem 1",
      locator := "§2 p. 6 and §4 pp. 8–19 (arXiv:1708.02639v1, SHA-256 \
        bbc1848f4da57c7dea15348b09b1a8ddd941f0aa181fc072c14e7c010edb604d)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isL2Extractor
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against GargRazTal2018 \
    (arXiv:1708.02639v1, Definition 2.1, Definition 2.3, and Theorem 1, Section 2 p. 6 and Section \
    4 pp. 8-19): learningSuccProb_le_of_isL2Extractor faithfully formalizes the three-parameter \
    L2-extractor lower bound with explicit constant 4 and clearly documents the fixed-length \
    no-early-leaves ReadOnceProgram model scope (published STOC 2018 pagination not verified). \
    Pinned source: Garg, Raz & Tal (arXiv:1708.02639v1), https://arxiv.org/pdf/1708.02639v1.pdf \
    (SHA-256 bbc1848f4da57c7d)."
  scope := "Proves the full three-parameter (k', ℓ', r')-L₂-extractor time-space lower bound of \
    Garg–Raz–Tal Theorem 1 on fixed-length sample-level read-once branching programs \
    P : ReadOnceProgram m S (A × Bool) with final-state decoder guess : S → X over nonempty \
    finite spaces [Nonempty A] and [Nonempty X] (no early-halting leaves; a general branching \
    program of length ≤ m and width d with early leaves embeds after carrying its early leaves \
    forward to layer m, which can raise the width to at most (m + 1) * d, i.e. by at most \
    log₂ (m + 1) bits of memory). Given IsL2Extractor M k' ℓ' r', any 0 < γ (γ < 1 is derived \
    whenever 2 < r) and c < γ² (strictly covering the \
    1 / 100 < c < 2 / 3, 3c / 2 < γ² < 1 range of Theorem 1 and extending up to c < 1 via the \
    L_∞ incoming-layer bound), explicit thresholds k', ℓ' ≥ 4 / (γ² - c), and any r : ℝ with \
    2 * r ≤ r', 2 * r ≤ (1 - γ) * k', and 2 * r + 2 ≤ (1 - γ) * ℓ', width \
    |S| ≤ 2 ^ (c * k' * ℓ') and length m ≤ 2 ^ r imply learningSuccProb P guess M ≤ 4 * 2 ^ (-r) \
    (recovering memory Ω(k' * ℓ') even when k' ≫ ℓ' or k' ≫ r'; the size bound 2 ^ (2 * ℓ') < |X|, \
    stronger than ℓ' ≤ log₂ |X|, is inferred automatically via \
    IsL2Extractor.two_pow_two_mul_lt_card). Published STOC 2018 pagination was not verified \
    locally. Does not formalize weak learning (Theorem 2), the L₂–L_∞-extractor equivalence \
    (Lemmas 5.3–5.4 / Corollary 3), transpose symmetry (Lemma 5.5), or Section 5 applications."
