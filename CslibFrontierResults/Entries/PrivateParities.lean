/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateParities

/-!
# Collected results: information-theoretic subsample-and-solve private parity learner
-/

register_result "private-parity-learner" where
  title := "Information-theoretic proper subsample-and-solve private PAC learner for parities"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.isPrivatePACLearner_privateParityLearner,
    Cslib.Privacy.isPrivatePACLearner_privateParityLearner_calibrated
  ]
  corollaries := [
    Cslib.Privacy.card_consistentParities_update_zero_le_two_mul,
    Cslib.Privacy.one_sub_mul_le_paritySubsampleMechanism,
    Cslib.Privacy.paritySubsampleMechanism_le_one_add_mul,
    Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism,
    Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism_two_div,
    Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism_calibrated,
    Cslib.Privacy.lintegral_paritySubsampleMechanism_bad_le,
    Cslib.Privacy.privateParityLearner_support_subset,
    Cslib.Privacy.differentiallyPrivate_privateParityLearner,
    Cslib.Privacy.differentiallyPrivate_privateParityLearner_calibrated,
    Cslib.Privacy.lintegral_privateParityLearner_error_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check (not \
    human review) by tholop-source-private-parities on 2026-12-23 at commit \
    44d0f3d16c8652094b7769aef971ae57bf8e0169 against Vadhan2016 (August 9, 2016 tutorial \
    manuscript PDF, SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692; \
    §8.1 Defs. 8.1–8.2 and Thm. 8.3 printed pp. 67–68 / PDF pp. 68–69; §8.2 Thm. 8.5, Claim 8.6, \
    and eqs. (9)–(10) printed pp. 68–70 / PDF pp. 69–71). Library-original entry (original := \
    true, sources := []); verified computational-efficiency disclaimer leaving Thm. 8.5 open, \
    all opened definitions, all 2 primary theorems and 11 corollaries, exact Claim 8.6 \
    refinement (log ((1 + p) / (1 - p)) and calibrated parityKeepProb), non-vacuous witnesses in \
    CslibFrontierTests.Privacy.PrivateParities, standard axioms only, and manual/sources.md \
    (#vadhan2016) (6-point check PASS; full 6-point report recorded in the creating PR for \
    branch feat/private-parities)."
  scope := "Independent finite-sample, information-theoretic formalization of the subsample-and-\
    solve proper pure-DP parity learner over parityClass ι := Set.range (parityOn (ι := ι)) for \
    any finite coordinate type ι, inspired by Kasiviswanathan–Lee–Nissim–Raskhodnikova–Smith \
    and its exposition in Vadhan2016 (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §8.2 Theorem 8.5 & \
    Claim 8.6, printed pp. 68–70 / PDF pp. 69–71). This entry does NOT formalize Theorem 8.5's \
    polynomial-time computational efficiency claim (Gaussian elimination, uniform affine-subspace \
    sampling, and exact coin-sampling cost are not modelled in the semantic PMF Markov-kernel \
    setting, so Theorem 8.5 remains open). On the privacy side, Vadhan2016 Claim 8.6 (p. 69) \
    states (2ε, 0)-DP at keep probability p = ε while explicitly neglecting O(ε²) terms (literally \
    (1 + p) / (1 - p) > exp (2 * p) for all p ∈ (0, 1)); we prove the exact zeroed-row bounds \
    matching eqs. (9)–(10) on p. 70 (one_sub_mul_le_paritySubsampleMechanism, \
    paritySubsampleMechanism_le_one_add_mul), yielding exact (log ((1 + p) / (1 - p)), 0)-DP for \
    all p < 1, the explicit (2 * p / (1 - p), 0)-DP upper bound, and exact (ε, 0)-DP for all \
    ε ≥ 0 at the calibrated keep probability parityKeepProb ε = (exp ε - 1) / (exp ε + 1) ≥ \
    ε / (2 + ε). Amplifying via t disjoint blocks of size m via finProdFinEquiv and taking the \
    first non-none hypothesis (((List.finRange t).findSome? out).getD ∅, defaulting to \
    parityOn ∅) preserves exact pure DP \
    with zero t-factor composition loss and couples IsPrivatePACLearner over \
    realizableDistributions (parityClass ι) with properness (support ⊆ parityClass ι) in both \
    primary headlines (fixed-parameter hypothesis-error PAC model, sample complexity t * m with \
    log (2 / β) ≤ t * log 2 and (2 + ε) * (|ι| * log 2 + log (2 / β)) ≤ ε * α * m, giving \
    O(log (1 / β) * (|ι| + log (1 / β)) / (ε * α))). Note: the original KLNRS paper was not \
    inspected directly."
