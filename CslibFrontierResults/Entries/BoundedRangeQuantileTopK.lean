/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.BoundedRange
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateQuantile

/-!
# Collected results: bounded-range zCDP, peeling top-k selection, and private quantiles
-/

register_result "bounded-range-zcdp-peeling-topk" where
  title := "Bounded-range privacy, (ε² / 8)-zCDP conversion, exponential mechanism, and peeling \
    top-k selection"
  topic := "differential privacy"
  sources := [
    { paper := DurfeeRogers2019,
      theorem := "Section 4.1–4.2 Definition 4.2, Corollary 4.2, Lemma 4.3, and Lemma 4.4 \
        (third branch)",
      locator := "arXiv:1905.04273v2, §§4.1–4.2 and Appendix B.1–B.2, pp. 10–13, 35–37" },
    { paper := CesarRogers2020,
      theorem := "Section 2 Definition 2.2, Lemma 2.1, Definition 2.3, and Section 3 Lemmas 3.2 \
        and 3.4",
      locator := "arXiv:2004.07223v3, §§2–3, pp. 5, 9, 11–12" }
  ]
  theorems := [
    Cslib.Privacy.BoundedRange.differentiallyPrivate,
    Cslib.Privacy.DifferentiallyPrivate.boundedRange_of_pure,
    Cslib.Privacy.BoundedRange.exists_log_ratio_mem_Icc,
    Cslib.Privacy.BoundedRange.zeroConcentratedDP,
    Cslib.Privacy.BoundedRange.differentiallyPrivate_adaptiveComposition,
    Cslib.Privacy.boundedRange_exponentialMechanism,
    Cslib.Privacy.boundedRange_exponentialMechanism_of_rangeSensitivity,
    Cslib.Privacy.zeroConcentratedDP_exponentialMechanism,
    Cslib.Privacy.zeroConcentratedDP_peelingExponentialMechanism,
    Cslib.Privacy.differentiallyPrivate_peelingExponentialMechanism_approx,
    Cslib.Privacy.peelingExponentialMechanism_toOuterMeasure_utility_le_beta
  ]
  corollaries := [
    Cslib.Privacy.renyiDiv_le_of_boundedRange,
    Cslib.Privacy.BoundedRange.zeroConcentratedDP_adaptiveComposition,
    Cslib.Privacy.zeroConcentratedDP_exponentialMechanism_of_rangeSensitivity,
    Cslib.Privacy.peelingExponentialMechanism_nodup,
    Cslib.Privacy.differentiallyPrivate_peelingExponentialMechanism,
    Cslib.Privacy.zeroConcentratedDP_peelingExponentialMechanism_of_rangeSensitivity,
    Cslib.Privacy.peelingExponentialMechanism_toOuterMeasure_exists_utility_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-dp-quantile-topk on 2026-12-27 at commit \
    6b5eed6091273968a29af2080dd2a3bb23f07f2f (meaning hash 9798db2eb5033ec0; not human review; \
    6-point report on https://github.com/cslib-community/cslib-frontier/pull/23916): SOURCE PASS \
    against DurfeeRogers2019 arXiv:1905.04273v2 (SHA-256 1e091f18, §§4.1–4.2 and App. B.1–B.2, \
    pp. 10–13, 35–37: Def. 4.2, Cor. 4.2, Lemmas 4.3–4.4 third branch, pEM^k_q) and \
    CesarRogers2020 arXiv:2004.07223v3 (SHA-256 5b3bb444, §§2–3, pp. 5, 9, 11–12: Def. 2.2, \
    Lemma 2.1, Def. 2.3, Lemmas 3.2 and 3.4); NeurIPS 2019 / ALT 2021 proceedings copies not \
    inspected locally."
  scope := "Discrete mechanisms M : D → PMF R over arbitrary (D, Adj) using cross-multiplied ℝ≥0∞ \
    BoundedRange (with 0 ≤ ε) and 1-parameter ρ-zCDP (finite orders 1 < α). \
    BoundedRange.zeroConcentratedDP proves the 1-parameter (ε² / 8)-zCDP bound via Hoeffding's \
    lemma (4× smaller than the pure-DP ε² / 2 bound) without formalizing the negative-ξ refinement \
    of CesarRogers2020 p. 12, set-wise adaptive parameter selection (§3), or optimal non-adaptive \
    composition (§4). BoundedRange.differentiallyPrivate_adaptiveComposition sharpens the drift \
    term of the third branch of DurfeeRogers2019 Lemma 4.4 from ∑ εᵢ² / 2 to ∑ εᵢ² / 8; the pure \
    ∑ εᵢ branch, the ∑ εᵢ (e^{εᵢ} - 1) / (e^{εᵢ} + 1) branch, and the min of Lemma 4.4 are not \
    formalized. exponentialMechanism uses Dwork–Roth ε / (2 Δ) scaling (substituting 2 ε for ε \
    recovers DurfeeRogers2019 Definition 4.1's ε / Δ scaling). peelingExponentialMechanism \
    formalizes the known-domain discrete peeling mechanism pEM^k_q via adaptiveComposition \
    (most-recent-first list order) with distinctness for k ≤ |R| and union-bound top-k utility; \
    Gumbel-max equivalence (Lemma 4.2), unknown-domain LimitDom (Theorem 1), and pay-what-you-get \
    composition (Theorem 2) are not formalized."

register_result "private-quantiles-exponential-mechanism" where
  title := "Differentially private single and joint quantiles via the exponential mechanism"
  topic := "differential privacy"
  sources := [
    { paper := GillenwaterJosephKulesza2021,
      theorem := "Section 3.1 Lemmas 3–4, Section 4 Lemma 6 discussion, and Section 5.1 Lemma 7",
      locator := "arXiv:2102.08244v3, §§3.1, 4, and 5.1, pp. 4–5, 9–10" }
  ]
  theorems := [
    Cslib.Privacy.pointwiseSensitivity_quantileUtility,
    Cslib.Privacy.differentiallyPrivate_privateQuantile,
    Cslib.Privacy.zeroConcentratedDP_privateQuantile,
    Cslib.Privacy.privateQuantile_toOuterMeasure_rankError_ge_le_beta,
    Cslib.Privacy.pointwiseSensitivity_jointQuantileUtility,
    Cslib.Privacy.differentiallyPrivate_jointPrivateQuantile,
    Cslib.Privacy.zeroConcentratedDP_jointPrivateQuantile,
    Cslib.Privacy.jointPrivateQuantile_toOuterMeasure_error_ge_le_beta
  ]
  corollaries := [
    Cslib.Privacy.boundedRange_privateQuantile,
    Cslib.Privacy.privateQuantile_toOuterMeasure_rankError_ge_le,
    Cslib.Privacy.intervalIndex_spec,
    Cslib.Privacy.sum_binCount,
    Cslib.Privacy.boundedRange_jointPrivateQuantile,
    Cslib.Privacy.jointPrivateQuantile_toOuterMeasure_error_ge_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-dp-quantile-topk on 2026-12-27 at commit \
    6b5eed6091273968a29af2080dd2a3bb23f07f2f (meaning hash d5fc205163ced434; not human review; \
    6-point report on https://github.com/cslib-community/cslib-frontier/pull/23916): SOURCE PASS \
    against GillenwaterJosephKulesza2021 arXiv:2102.08244v3 (SHA-256 c4d023c3, §§3.1, 4, and 5.1, \
    pp. 4–5, 9–10: Lemmas 3–4, Lemma 6 discussion, Lemma 7); ICML 2021 proceedings copy not \
    inspected locally."
  scope := "Discrete-candidate PMF analogues of the single-quantile and joint multi-quantile M_Q \
    (sampled by JointExp) exponential mechanisms under swap adjacency (HammingAdjacent on ι → α) \
    over an explicit finite nonempty candidate set cand : R → α and nondecreasing m-tuples \
    OrderedCandidates cand m. Unlike GillenwaterJosephKulesza2021 §3.1's continuous Lebesgue \
    density on [a, b]^m with data clamped to [a, b], extreme bins 0 and m are open-ended \
    (x i < cand (o 0) and cand (o (m - 1)) ≤ x i), matching [a, o₁) and [oₘ, b] whenever data lie \
    in [a, b]. Sensitivity is 1 for quantileUtility (Lemma 7) and 2 independent of m for \
    jointQuantileUtility (Lemma 3), yielding pure (ε, 0)-DP, ε-BoundedRange, (ε² / 8)-zCDP, and \
    log |R| / m log |R| utility bounds. The continuous-to-interval equivalence (Lemma 5), \
    dynamic-programming FFT sampler and O(m n log n + m² n) time / O(m² n) space bounds \
    (Theorem 1), and add-remove sensitivity refinement are not formalized; sampling cost is not \
    modelled."
