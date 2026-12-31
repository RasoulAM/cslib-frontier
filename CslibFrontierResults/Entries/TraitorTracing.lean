/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.Basic
import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing

/-!
# Collected results: Traitor tracing and computational lower bounds for differential privacy
-/

register_result "vadhan2016-traitor-tracing-dp-reduction" where
  title := "Traitor tracing definitions and computational lower bound reduction for differential \
    privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 6.1 Definitions 6.1–6.3 and Theorem 6.5",
      locator := "August 9, 2016 tutorial manuscript, §6.1, printed pp. 51–53 (PDF pp. 52–54)" }
  ]
  theorems := [
    Cslib.Privacy.TraitorTracingScheme.statelessTraceFailure_le_statefulTraceFailure,
    Cslib.Privacy.traitorTracing_dp_tradeoff_sum,
    Cslib.Privacy.traitorTracing_dp_tradeoff_strong_sum,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStatefulSecure,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure
  ]
  corollaries := [
    Cslib.Privacy.isUsefulDecryptor_iff_prob_eq_one,
    Cslib.Privacy.TraitorTracingScheme.statefulTraceFailure_le_add,
    Cslib.Privacy.traitorTracing_dp_single_user,
    Cslib.Privacy.traitorTracing_dp_sum_step,
    Cslib.Privacy.UniformStatefulTraitorTracing.IsStronglyStatefulSecure.isStatefulSecure,
    Cslib.Privacy.computableInPolyTime_roundRatAnswer,
    Cslib.Privacy.roundRatAnswer_of_abs_lt_half,
    Cslib.Privacy.roundRatAnswer_of_abs_sub_one_lt_half
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (checker tholop-source-pr-24432-r2; not human review) passed (SOURCE PASS) at commit \
    8dce6b706042a0438296c9d86a551b005d689080 (meaning hash 325c4033904f2000) on 2026-12-30 UTC \
    against Vadhan2016 August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §6.1 Definitions 6.1–6.3 \
    and Theorem 6.5 (printed pp. 51–53 / PDF pp. 52–54); recorded on \
    https://github.com/cslib-community/cslib-frontier/pull/24432."
  scope := "Discrete PMF and uniform strict-PPT multi-tape Turing machine formalization of \
    Vadhan (2016) §6.1 Definitions 6.1–6.3 and Theorem 6.5 (printed pp. 51–53 / PDF pp. 52–54). \
    Abstract TraitorTracingScheme models setup, encryption, decryption, stateless-pirate tracing \
    (Definition 6.2), and single-query nonadaptive stateful-pirate tracing (Definition 6.3, \
    StatefulTracer), proving statelessTraceFailure_le_statefulTraceFailure. Quantitative \
    Theorem 6.5 (traitorTracing_dp_tradeoff_sum, traitorTracing_dp_tradeoff_strong_sum) connects \
    any (ε, δ)-DP counting-query mechanism under HammingAdjacent on n ≥ 1 users to stateful \
    tracing failure on (n + 1)-user coalitions. Uniform strict-PPT Theorem 6.5 \
    (not_isPPT_dp_countingQueries_of_uniformStatefulSecure, \
    not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure) is polymorphic in any query \
    compiler (Q, evalQ, compile) and polynomially roundable answer representation (including \
    binary-rational ℤ × ℕ via roundRatAnswer), quantifying DP mechanisms over fixed-length \
    BitString (keyLen d) datasets at ε = 1, δ = 1 / (10 n(d)), and error < 1 / 2. Explicit model \
    shifts: (1) intractability is formalized as non-existence of a uniform strict-PPT multi-tape \
    probabilistic Turing machine (¬ IsPPTOn), and coalition security quantifies over uniform \
    strict-PPT coalition samplers (covering deterministic polynomial-time coalitions and \
    Vadhan's random-erasure coalition on p. 53); (2) UniformStatefulTraitorTracing carries no \
    efficiency certificates (gen, enc, dec, traceQuery, and traceFinish are semantic \
    PMFs/functions), and uniform Theorem 6.5 requires only polynomial-time compile and roundAns \
    while remaining polymorphic in evalQ (it does not itself assert that evalQ is \
    polynomial-time); (3) under Definition 6.3 IsStatefulSecure alone, Theorem 6.5 rules out \
    β = 0, while ruling out any constant β < 9 / 10 (such as β = 1 / 3 or β = 1 / 10) uses \
    two-part IsStronglyStatefulSecure."

register_result "vadhan2016-traitor-tracing-owf" where
  title := "Chor–Fiat–Naor + Boneh–Shaw traitor tracing from one-way functions and computational \
    DP lower bound for counting queries"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 6.1 Theorem 6.4 and Corollary 6.6",
      locator := "August 9, 2016 tutorial manuscript, §6.1, printed pp. 52–54 (PDF pp. 53–55)" }
  ]
  theorems := [
    Cslib.Privacy.cfn_isUniformStronglyStatefulSecure,
    Cslib.Privacy.exists_uniformStatefulTraitorTracing_of_oneWay,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_oneWay,
    Cslib.Privacy.not_isPPT_dp_countingQueries_rat_of_oneWay
  ]
  corollaries := [
    Cslib.Privacy.cfn_statefulCompletenessFailure_eq_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (checker tholop-source-pr-24432-r2; not human review) passed (SOURCE PASS) at commit \
    8dce6b706042a0438296c9d86a551b005d689080 (meaning hash 0c0bd93d9fa24249) on 2026-12-30 UTC \
    against Vadhan2016 August 9, 2016 tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692), §6.1 Theorem 6.4 \
    (printed pp. 52–53 / PDF pp. 53–54) and Corollary 6.6 (printed p. 54 / PDF p. 55); recorded \
    on https://github.com/cslib-community/cslib-frontier/pull/24432."
  scope := "Uniform strict-PPT formalization of Vadhan (2016) §6.1 Theorem 6.4 (printed \
    pp. 52–53 / PDF pp. 53–54) and Corollary 6.6 (printed p. 54 / PDF p. 55) from \
    Cslib.Crypto.OneWay. Theorem 6.4 (cfn_isUniformStronglyStatefulSecure, \
    exists_uniformStatefulTraitorTracing_of_oneWay) constructs a uniform strongly \
    stateful-pirate secure traitor-tracing scheme via OneWay.exists_pseudorandomFunction, \
    multi-key PRF security (PseudorandomFunctionOver.multiKey), and Chor–Fiat–Naor per-user \
    encryption over Boneh–Shaw fingerprinting codes (bonehShawCode_isStronglySecure), proving \
    deterministic zero completeness failure and negligible false-accusation soundness via a \
    3-hop hybrid (multi-key PRF → ideal random tables → one-time pads up to nonce collision → \
    ideal column permutation + Boneh–Shaw soundness). Corollary 6.6 \
    (not_isPPT_dp_countingQueries_of_oneWay, not_isPPT_dp_countingQueries_rat_of_oneWay) \
    composes Theorems 6.4 and 6.5 over fixed-length BitString (cfnIdxWidth (n d + 1) + d) \
    datasets for every constant failure probability β < 9 / 10. Explicit model shifts: (1) the \
    fingerprinting code is instantiated with bonehShawCode, giving query count cfnQueryCount n d \
    = (n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = Õ(n(d)³ · (log d)²) rather than Tardos's \
    Õ(n²) code (Theorem 5.18 is not formalized); (2) each user's secret key encodeUserKey n i sk \
    prefixes the d-bit PRF key with its (⌊log₂(n + 1)⌋ + 1)-bit user index so cfnDec takes only \
    (key, ct), giving key length d + ⌊log₂(n(d) + 1)⌋ + 1 in Theorem 6.4 (n(d) users) and \
    d + ⌊log₂(n(d) + 2)⌋ + 1 in Corollary 6.6 (n(d) + 1 users) rather than literally d bits; \
    (3) concrete Theorem 6.4 and Corollary 6.6 pass ciphertexts directly as uniformly \
    polynomial-time evaluable query descriptions List (List Bool) evaluated via cfnDec rather \
    than compiled De Morgan Boolean circuits; (4) intractability is formalized as ¬ IsPPTOn with \
    polynomially roundable answers (including ℤ × ℕ) and security quantifies over uniform \
    strict-PPT coalition samplers; (5) UniformStatefulTraitorTracing carries no efficiency \
    certificates (gen, enc, dec, traceQuery, and traceFinish are semantic PMFs/functions), while \
    Theorem 6.4 additionally certifies ComputableInPolyTime for dec (used by Corollary 6.6 to \
    supply a uniformly polynomial-time evalQ) with schedule-indexed quantifier order ∀ n, ∃ U \
    rather than a single universal algorithm reading 1^n at runtime. Section 6.2 (Lower Bounds \
    for Synthetic Data, printed p. 55 / PDF p. 56) is outside this entry."
