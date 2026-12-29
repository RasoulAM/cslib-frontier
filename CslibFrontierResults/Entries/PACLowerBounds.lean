/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound

/-!
# Collected results: quantitative binary and multiclass PAC lower bounds
-/

open Cslib.MachineLearning.PACLearning

register_result "pac-quantitative-sample-complexity-lower-bounds" where
  title := "Quantitative realizable and agnostic binary PAC sample-complexity lower bounds"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 6.4, Theorem 6.8 lower-bound halves of parts (2)–(3) (realizable and \
        agnostic binary PAC sample complexity)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), §6.4 Theorem 6.8, HUJI PDF \
        pp. 72–73" }
  ]
  theorems := [
    realizable_log_lower_bound_randomized,
    realizable_sample_complexity_lower_bound_randomized,
    rsampleComplexity_realizable_ge_of_vcDim,
    agnostic_log_lower_bound_randomized,
    agnostic_vc_lower_bound_randomized,
    agnostic_sample_complexity_lower_bound_randomized,
    rsampleComplexity_univ_ge_of_vcDim
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked IsRPACLearnerFor, \
    rsampleComplexity (guarded by Nonempty witness), realizableDistributions, and all seven \
    registered lower-bound theorems against ShalevShwartzBenDavid2014 HUJI open PDF \
    (https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf, \
    449 pp., SHA-256 5ad0c69c), §6.4 Theorem 6.8(2)–(3) (HUJI PDF pp. 72–73; CUP print \
    pagination may differ per title-page notice). Paywalled historical and proof-technique \
    references EHKV1989 and Tsybakov2009 were not inspected and are credited in scope rather \
    than sources."
  scope := "Formalizes the lower-bound halves of ShalevShwartzBenDavid2014 Theorem 6.8(2)–(3): \
    quantitative realizable Ω((d + log(1 / δ)) / ε) and agnostic Ω((d + log(1 / δ)) / ε²) \
    sample-complexity lower bounds for arbitrary deterministic and randomized measurable learners \
    (IsRPACLearnerFor) over binary concept classes on any domain with \
    [MeasurableSingletonClass X], using exact i.i.d. sampling Measure.pi and the same PAC \
    definitions as FundamentalTheorem.lean, with explicit numerical constants and parameter \
    regimes (ε ≤ 1/8 or 1/4, δ < 1/14 or δ ≤ 1/8). Historical realizable lower bound EHKV1989 \
    and Assouad hypercube method Tsybakov2009 (both paywalled) are credited here."

register_result "multiclass-pac-fundamental-theorem" where
  title := "Multiclass PAC lower bounds and 6-way fundamental theorem on countable domains"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Section 29.2, Theorem 29.3 (lower-bound halves of parts (2)–(3) and qualitative \
        countable-domain finite-label characterization)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), §29.2 Theorem 29.3, HUJI PDF \
        p. 403" }
  ]
  theorems := [
    natarajan_realizable_sample_complexity_lower_bound_randomized,
    natarajan_agnostic_sample_complexity_lower_bound_randomized,
    rsampleComplexity_realizable_ge_of_natarajanDim,
    rsampleComplexity_univ_ge_of_natarajanDim,
    tfae_hasFiniteNatarajanDim,
    isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim,
    isPACLearnable_univ_iff_hasFiniteNatarajanDim
  ]
  review := .recorded
  reviewNote := "Reset to recorded after strengthening IsRepresentative (used by \
    HasUniformConvergence in tfae_hasFiniteNatarajanDim) with explicit 0 < m and \
    IsProbabilityMeasure D guards in UniformConvergence.lean; pending separate-context delta \
    primary-source review."
  scope := "Multiclass realizable Ω((d + log(1 / δ)) / ε) and agnostic \
    Ω((d + log(1 / δ)) / ε²) lower bounds (lower-bound halves of ShalevShwartzBenDavid2014 \
    Theorem 29.3(2)-(3), with Natarajan shattering and dimension from §29.1 Defs. 29.1-29.2) via \
    reduction from Natarajan-shattered sets to binary learning on arbitrary spaces with \
    [MeasurableSingletonClass α] [MeasurableSingletonClass β], together with the qualitative \
    6-way multiclass fundamental theorem analogous to binary Theorem 6.7 \
    (tfae_hasFiniteNatarajanDim, where HasUniformConvergence uses IsRepresentative requiring \
    0 < m and IsProbabilityMeasure D; \
    isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim; \
    isPACLearnable_univ_iff_hasFiniteNatarajanDim) restricted to countable domains [Countable α] \
    with finite nonempty label sets [Finite β] [Nonempty β]; quantitative upper bounds of \
    Theorem 29.3(1)-(3), the uniform-convergence lower bound of part (1), uncountable-domain \
    upper bounds/equivalence (#5084), and infinite-label DS dimension are not claimed here. \
    Paywalled historical origins Natarajan1989 and BenDavidCesaBianchiHausslerLong1995 are \
    credited here."
