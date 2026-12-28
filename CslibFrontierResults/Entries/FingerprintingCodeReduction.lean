/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingCodeReduction

/-!
# Collected results: Abstract fingerprinting codes, Boneh–Shaw construction, and DP reduction
-/

register_result "vadhan2016-fingerprinting-codes" where
  title := "Abstract fingerprinting codes, Boneh–Shaw Õ(n³) construction, and fingerprinting-to-DP \
    attribute-mean lower bound"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 5.3 Definitions 5.16–5.17, Claim 5.19, and Theorem 5.20",
      locator := "August 9, 2016 tutorial manuscript, §5.3, printed pp. 46–49 (PDF pp. 47–50)" }
  ]
  theorems := [
    Cslib.Privacy.isFeasibleCodeword_iff_const_col,
    Cslib.Privacy.bonehShawTrace_isSome_of_feasible,
    Cslib.Privacy.bonehShaw_claim_5_19,
    Cslib.Privacy.bonehShawFamily_isStronglySecure,
    Cslib.Privacy.eventually_not_dp_attributeMeans_of_stronglySecureFamily,
    Cslib.Privacy.eventually_not_dp_attributeMeans_of_secureFamily
  ]
  corollaries := [
    Cslib.Privacy.bonehShaw_blockAvg_sub_ge_le,
    Cslib.Privacy.bonehShawCode_isStronglySecure,
    Cslib.Privacy.bonehShawCode_isSecure,
    Cslib.Privacy.bonehShawCode_isStronglySecure_of_log_le,
    Cslib.Privacy.bonehShawFamily_isSecure,
    Cslib.Privacy.fingerprintingCode_dp_tradeoff,
    Cslib.Privacy.fingerprintingCode_dp_tradeoff_of_stronglySecure,
    Cslib.Privacy.not_dp_attributeMeans_of_isSecure,
    Cslib.Privacy.not_dp_attributeMeans_of_isStronglySecure,
    Cslib.Privacy.not_dp_attributeMeans_of_bonehShaw
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (checker tholop-source-vadhan-fpc; not human review) passed (SOURCE PASS) at commit \
    14f183f22bf7ad085c65bde53ff3529f1c3c45f7 on 2026-12-24 UTC against Vadhan2016 August 9, 2016 \
    tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §5.3 Definitions 5.16–5.17, \
    Claim 5.19, and Theorem 5.20 (printed pp. 46–49 / PDF pp. 47–50); full 6-point audit recorded \
    in https://github.com/cslib-community/cslib-frontier/pull/23915."
  scope := "Discrete PMF model for fingerprinting codes (FingerprintingCode n d TK) and mechanisms \
    M : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) under HammingAdjacent, using \
    Cslib.Crypto.Negligible for asymptotic negl(n) error; computational efficiency of Gen, Trace, \
    and M is not modeled. Boneh–Shaw (bonehShawCode n b) sets tk = C (recovering block k from \
    column Hamming weight k ∈ {0, …, n}), establishes deterministic completeness on every feasible \
    codeword for 1 ≤ b (bonehShawTrace_isSome_of_feasible), proves the quantitative Claim 5.19 \
    tail bound |Sᶜ| · exp (-b / (2 n²)) unconditionally without requiring w to be feasible via \
    additive Hoeffding concentration without replacement (hoeffding_without_replacement_add_ge), \
    and instantiates an asymptotic Õ(n³) family at block size bonehShawBlockLen n = max 1 ⌈2 n² \
    (log n)²⌉₊. For Theorem 5.20, Definition 5.17 security alone (IsSecure ξ) yields \
    1 - β - ξ ≤ n · (exp ε · (β + ξ) + δ) (fingerprintingCode_dp_tradeoff), ruling out \
    (1, 1 / (10 n))-DP mechanisms answering all d attribute means within < 1 / 2 when β = 0 or \
    β + ξ < 9 / (10 · (exp 1 · n + 1)); ruling out constant failure probability (any β < 9 / 10, \
    e.g. β = 1 / 3) uses two-part strong security (IsStronglySecure ξ_comp ξ_sound, whose \
    unconditional false-accusation soundness matches Claim 5.19 and Vadhan's proof step on p. 48 \
    without requiring feasibility of P(C_{S'})), yielding both the asymptotic impossibility \
    eventually_not_dp_attributeMeans_of_stronglySecureFamily and the explicit finite-sample \
    Boneh–Shaw DP lower bound not_dp_attributeMeans_of_bonehShaw for \
    b > 2 (n + 1)² log (8 (n + 1)²). Theorem 5.18 (Tardos's Õ(n²) construction) and \
    Theorems 5.21–5.23 are outside this entry."
