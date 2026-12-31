/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Foundations.Data.Code.InverseEntropy
import CslibFrontier.Foundations.Probability.EntropyBounds
import CslibFrontier.Languages.Probabilistic.Plurality
import CslibFrontier.Probability.Chernoff
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 3

See `results/guruswami-rudra-sudan-2025.md` for the individual probability prerequisites,
the normalization convention and the elementary exercises.
-/

register_result "grs-multiplicative-chernoff" where
  title := "Strict two-sided multiplicative Chernoff bound"
  topic := "probability"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 3.1.12, multiplicative part",
      locator := "§3.1, p. 59" }]
  theorems := [Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul]
  review := .agentReviewed
  reviewNote := "Independent Codex agent chapter_three_source verified the August 26, 2025 \
    draft. See https://github.com/cslib-community/cslib-frontier/pull/25013."
  scope := "Finite independent scores in [0,1] include binary variables. The event includes \
    equality at the threshold. The probability bound is strict even at zero mean."

register_result "grs-estimator-amplification" where
  title := "A repetition budget for plurality voting"
  topic := "probability"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 3.3",
      locator := "§3.4, pp. 67–68" }]
  theorems := [Cslib.ProbComp.exists_plurality_repetitions]
  review := .agentReviewed
  reviewNote := "Independent Codex agent chapter_three_source verified the August 26, 2025 \
    draft. See https://github.com/cslib-community/cslib-frontier/pull/25013."
  scope := "Given advantage γ in (0,1/2] and t ≥ 1, at most t/γ² independent calls suffice \
    for success at least 1-exp(-t). The output type has decidable equality."

register_result "grs-entropy-alphabet" where
  title := "Hamming ball growth and the dependence of entropy on alphabet size"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Propositions 3.3.3–4, Lemma 3.3.5, \
        Corollary 3.3.6 and Exercise 3.6", locator := "§3.3, pp. 62–65 and §3.4, p. 68" }]
  theorems := [
    Cslib.tendsto_log_sum_choose_mul_pow_div,
    Cslib.Probability.normalizedEntropy_le_add,
    Cslib.Probability.log_two_le_of_normalizedEntropy_le_add,
    Cslib.Probability.normalizedEntropy_le_of_le]
  review := .agentReviewed
  reviewNote := "Independent Codex agent chapter_three_source verified the August 26, 2025 \
    draft. See https://github.com/cslib-community/cslib-frontier/pull/25013."
  scope := "For 0 ≤ p ≤ 1 − 1/q the log-volume per coordinate at radius floor(p n) converges \
    in nats. For Hq(p) ≤ p + ε uniformly over 0 < p ≤ 1 − 1/q, ε ln q ≥ ln 2 suffices \
    and ε ln q ≥ (ln 2)/2 is necessary. \
    These constants distinguish the two directions of the source's asymptotic threshold. \
    The comparison holds for real Q ≥ q on the increasing branch for the smaller alphabet."

register_result "grs-entropy-small" where
  title := "Entropy at small error probabilities"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 3.3.8 and Exercise 3.7",
      locator := "§§3.3–3.4, pp. 66–68" }]
  theorems := [Cslib.Probability.qaryEntropy_small]
  review := .agentReviewed
  reviewNote := "Independent Codex agent chapter_three_source verified the August 26, 2025 \
    draft. See https://github.com/cslib-community/cslib-frontier/pull/25013."
  scope := "In nats, entropy lies between p ln(1/p) and four times that value for 0 < p ≤ 1/q."

register_result "grs-entropy-inverse" where
  title := "Endpoint estimates and continuity of inverse entropy"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 3.3.7 and Lemma 3.3.9",
      locator := "§3.3, pp. 66–67" }]
  theorems := [
    Cslib.Code.two_mul_sq_le_qaryEntropy_sub,
    Cslib.Code.invQaryEntropy_sub_le]
  review := .agentReviewed
  reviewNote := "Independent Codex agent chapter_three_source verified the August 26, 2025 \
    draft. See https://github.com/cslib-community/cslib-frontier/pull/25013."
  scope := "Entropy gain in nats on the increasing branch is at least twice the squared \
    increment. The inverse uses base-q levels 0 ≤ s ≤ t ≤ 1 and loses at most ε \
    when (t-s) ln q ≤ 2 ε² and ε ≥ 0."
