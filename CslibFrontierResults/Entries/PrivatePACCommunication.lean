/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePACCommunication

/-!
# Collected results: one-way communication complexity characterization of pure-DP PAC learning
-/

register_result "vadhan2016-private-pac-one-way-cc" where
  title := "One-way communication complexity characterization of pure-DP PAC learning and 1D \
    threshold lower bound"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 8.3 Theorem 8.9",
      locator := "August 9, 2016 tutorial manuscript, §8.3, printed pp. 71–72 (PDF pp. 72–73)" }
  ]
  theorems := [
    Cslib.Privacy.oneWayDistributionalComplexity_le_of_isPrivatePACLearner,
    Cslib.Privacy.oneWayEcomplexity_le_of_isPrivatePACLearner,
    Cslib.Privacy.isPrivatePACLearner_oneWayPrivateLearner,
    Cslib.Privacy.exists_isPrivatePACLearner_of_oneWayEcomplexity_le,
    Cslib.Privacy.thresholdClass_privatePAC_sample_lower_bound
  ]
  corollaries := [
    Cslib.Privacy.sample_mul_eps_ge_of_isPrivatePACLearner,
    Cslib.Privacy.differentiallyPrivate_oneWayPrivateLearner,
    Cslib.Privacy.exists_isPrivatePACLearner_of_forall_oneWayDistributionalComplexity_le,
    Cslib.Privacy.thresholdClass_privatePAC_sample_lower_bound_std
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context primary-source check (not human review) \
    by tholop-source-private-pac-oneway-cc at commit c118eaea62cd57c715adb4eaad2770eb4afd1dd8 \
    against Vadhan2016 (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692: §8.3 Theorem 8.9 and \
    surrounding discussion, printed pp. 71–72 / PDF pp. 72–73), inspecting all opened \
    definitions, all 5 registered theorems, all 4 registered corollaries, \
    OneWay.GreaterThan, docstrings, scope, and all 3 inline non-vacuity witnesses (6-point \
    check PASS)."
  scope := "Information-theoretic characterization of pure (ε, 0)-differentially private (possibly \
    improper) PAC learning over realizableDistributions C via public-coin and distributional \
    one-way communication complexity (OneWayProtocol, OneWayPublicCoin), together with the \
    Ω(d / ε) sample-complexity lower bound for 1D thresholds on Fin (2 ^ d). Primary theorems \
    establish: (1) the learner-to-protocol direction on arbitrary measurable spaces with \
    measurable singletons for every joint distribution ν \
    (oneWayDistributionalComplexity_le_of_isPrivatePACLearner) and on \
    finite domains for worst-case public-coin complexity via Yao's minimax principle \
    (oneWayEcomplexity_le_of_isPrivatePACLearner, corollary \
    sample_mul_eps_ge_of_isPrivatePACLearner); (2) the protocol-to-learner direction via \
    oneWayPrivateLearner drawing P ∼ μ and running privateERM on oneWayHypClass P, both directly \
    at small protocol error 4 * γ ≤ α_err * β_conf (isPrivatePACLearner_oneWayPrivateLearner) and \
    for arbitrary γ < 1 / 2 via majority amplification oneWayAmpFactor \
    (exists_isPrivatePACLearner_of_oneWayEcomplexity_le, distributional-supremum corollary \
    exists_isPrivatePACLearner_of_forall_oneWayDistributionalComplexity_le); and (3) the Ω(d / ε) \
    improper pure-DP PAC lower bound for thresholdClass (Fin (2 ^ d)) \
    (thresholdClass_privatePAC_sample_lower_bound, standard-constant specialization \
    thresholdClass_privatePAC_sample_lower_bound_std), contrasting with \
    vcDim (thresholdClass (Fin (2 ^ d))) = 1. Deviations from Vadhan2016 §8.3 Theorem 8.9: (1) \
    proves explicit non-asymptotic fixed-parameter bounds on arbitrary measurable spaces with \
    measurable singletons (and finite domains) α rather than asymptotic Θ over {0, 1} ^ d, with \
    explicit error slack η > 0 in the lower bound (complexity at α_err + η) and arbitrary \
    protocol error γ < 1 / 2 in the upper bound; (2) uses IsPrivatePACLearner (expected \
    hypothesis-error failure over S ∼ D ^ m and h ∼ L S) rather than single-point challenge \
    prediction h(x_{n+1}) = c(x_{n+1}); (3) models distributional complexity via deterministic \
    OneWayProtocol.distributionalComplexity (matching shared-randomness distributional complexity \
    by averaging and worst-case public-coin complexity by Yao's minimax principle); (4) amplifies \
    constant-error protocols to error ≤ α_err * β_conf / 4 before Markov's inequality and uses \
    Dwork–Roth 2Δ exponential-mechanism normalization for exact (ε, 0)-DP without modelling \
    computational sampling cost; (5) Feldman–Xiao (2014) and Miltersen et al. (1998) are cited \
    only as uninspected historical attributions in prose (the Ω(d) Greater-Than lower bound is \
    proved via information-theoretic round elimination in OneWay.GreaterThan)."
