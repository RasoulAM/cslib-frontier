/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BinaryEntropy
import CslibFrontier.Probability.AdditiveChannel.Reverse
import CslibFrontier.Probability.DifferentialEntropy.Addition
import CslibFrontier.Probability.DifferentialEntropy.Affine
import CslibFrontier.Probability.DifferentialEntropy.Extended
import CslibFrontier.Probability.DifferentialEntropy.Gaussian
import CslibFrontier.Probability.DifferentialEntropy.Histogram
import CslibFrontier.Probability.DifferentialEntropy.Uniform
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Chain
import CslibFrontier.Probability.Divergence.Coin
import CslibFrontier.Probability.Divergence.Continuous
import CslibFrontier.Probability.Divergence.Density
import CslibFrontier.Probability.Divergence.Dieudonne
import CslibFrontier.Probability.Divergence.FisherMatrix
import CslibFrontier.Probability.Divergence.LogRatio
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.MixtureDerivative
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.Divergence.Quantization
import CslibFrontier.Probability.Divergence.Sierpinski
import CslibFrontier.Probability.Divergence.Variational
import CslibFrontier.Probability.Entropy.BinaryGaussian
import CslibFrontier.Probability.Entropy.CrossEntropy
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.Entropy.Kernel
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.Entropy.SubsetCoupling
import CslibFrontier.Probability.LoomisWhitney
import CslibFrontier.Probability.MutualInformation.Conditional
import CslibFrontier.Probability.MutualInformation.Entropy
import CslibFrontier.Probability.MutualInformation.Prefix
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Shearer

/-!
# Discrete entropy and the maximizing law
-/

register_result "binary-entropy-endpoint-slopes" where
  title := "The derivative of binary entropy diverges at both endpoints"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.1 (endpoint slopes)",
      locator := "CUP prepublication 2024-08-16, p. 9 (PDF p. 34)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_deriv_binaryEntropy_zero,
    Cslib.Probability.tendsto_deriv_binaryEntropy_one
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 verified Example 1.1 at commit \
    fc6339bc543168611589a5547c6d83f0928d8679 \
    (https://github.com/cslib-community/cslib-frontier/pull/25183#independent-source-check)."
  scope := "For entropy in bits, the derivative tends to positive infinity as the probability \
    decreases to zero and negative infinity as it increases to one. The one-sided limits \
    exclude both endpoint values of the totalized derivative."

register_result "binary-divergence-coins" where
  title := "Binary divergence and its quadratic lower bound"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.1",
      locator := "CUP prepublication 2024-08-16, pp. 22–23 (PDF pp. 47–48), (2.6)" }
  ]
  theorems := [
    Cslib.Probability.PMF.klDiv_coin,
    Cslib.Probability.PMF.ofReal_two_mul_sub_sq_le_klDiv_coin
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    47784004fd27fb2bfe2df742c1e067b6b590e398 \
    (https://github.com/cslib-community/cslib-frontier/pull/25285#independent-source-check)."
  scope := "All Bernoulli parameters including deterministic laws. Divergence in nats."

register_result "expected-log-density-ratio" where
  title := "Expected log density ratios and differences of divergences"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Lemma 2.5",
      locator := "CUP prepublication 2024-08-16, pp. 25–26 (PDF pp. 50–51)" }
  ]
  theorems := [
    Cslib.Probability.lintegral_logRatioPos_reverse_le_exp_neg_one,
    Cslib.Probability.lintegral_logRatioPos_eq,
    Cslib.Probability.lintegral_logRatioPos_difference
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    3e8713aec68b37a4f6c989d76052cd572ec1ea15 \
    (https://github.com/cslib-community/cslib-frontier/pull/25546#independent-source-check)."
  scope := "Lebesgue decompositions with dominated data law. Comparison laws may have singular \
    parts. The 1/e bound in nats concerns the negative part of log(fP/fQ) under P."

register_result "binary-divergence-event" where
  title := "Divergence of event probabilities"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 2.19",
      locator := "CUP prepublication 2024-08-16, p. 35 (PDF p. 60)" }
  ]
  theorems := [
    Cslib.Probability.PMF.klDiv_coin_measureReal_le
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    a866258a250453828ffe8ab1e6571adb41174ea8 \
    (https://github.com/cslib-community/cslib-frontier/pull/25285#independent-source-check)."
  scope := "Measurable events including null and certain events."

register_result "differential-entropy-histograms" where
  title := "The range of differential entropy for densities"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Warning after Example 2.4 and footnote 1",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.exists_extendedDiffEntropy_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    61a441ea5711ceef6d34d9201fa78af068a3d66c \
    (https://github.com/cslib-community/cslib-frontier/pull/25644#independent-source-check)."
  scope := "Lebesgue densities on the real line. Both signs may diverge."

register_result "discrete-entropy-relabeling" where
  title := "Zero entropy characterizes point masses and relabeling preserves entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(a,c), Definitions 1.1–1.2",
      locator := "CUP prepublication 2024-08-16, §1.1, pp. 8–9, 11–12 (PDF pp. 33–34, 36–37)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_eq_zero_iff,
    Cslib.Probability.PMF.extendedEntropy_map_of_injOn
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Theorem 1.4(a,c) and Definitions 1.1–1.2 at commit 6e7b161705d5a03fccae0d71ab2d52adf7f88021 \
    (https://github.com/cslib-community/cslib-frontier/pull/25006#issuecomment-8249575803)."
  scope := "Exact PMFs on arbitrary types. Entropy in bits is nonnegative by its extended \
    codomain and can be infinite. Injectivity on the support suffices for invariance, so all \
    bijections are included. No claim about the equality criterion in part (f)."

register_result "finite-entropy-uniform-maximum" where
  title := "Only the uniform law maximizes entropy on a finite alphabet"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(b)",
      locator := "CUP prepublication 2024-08-16, §1.1, pp. 11–12 (PDF pp. 36–37)" }
  ]
  theorems := [
    Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset,
    Cslib.Probability.PMF.entropy_eq_logb_card_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Theorem 1.4(b) at commit 6e7b161705d5a03fccae0d71ab2d52adf7f88021 \
    (https://github.com/cslib-community/cslib-frontier/pull/25006#issuecomment-8249575803)."
  scope := "A PMF on a finite type supported in a nonempty set s has entropy at most \
    log₂ |s|, with equality exactly for the uniform law on s. Taking s to be the full \
    alphabet gives the stated bound and equality criterion."

register_result "entropy-uniform-divergence" where
  title := "Entropy as the uniform maximum minus divergence from uniform"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.2",
      locator := "CUP prepublication 2024-08-16, p. 22 (PDF p. 47)" }
  ]
  theorems := [Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    7b811e07fb72d15934b242607fd36ed30459990f \
    (https://github.com/cslib-community/cslib-frontier/pull/25264#independent-source-check)."
  scope := "A finite nonempty discrete alphabet. Entropy is in bits and divergence in nats."

register_result "extended-differential-entropy" where
  title := "Differential entropy with infinite and undefined values"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 2.6, density formulation",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.extendedDiffEntropy_eq_expectation,
    Cslib.Probability.extendedDiffEntropy_eq_diffEntropy,
    Cslib.Probability.condKernel_swap_eq_withDensity,
    Cslib.Probability.conditionalDiffEntropy_prod
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    61a441ea5711ceef6d34d9201fa78af068a3d66c \
    (https://github.com/cslib-community/cslib-frontier/pull/25644#independent-source-check)."
  scope := "The density formula takes arbitrary measures without normalization. \
    The integral identity uses σ-finite data and reference measures. \
    Conditional density for a finite joint measure."

register_result "gaussian-differential-entropy" where
  title := "Differential entropy of a nondegenerate real Gaussian"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.4, scalar (2.17)",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_gaussianPDFReal
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e2690b9e5b2d2a3d28883a54bc1a44d1e386010c \
    (https://github.com/cslib-community/cslib-frontier/pull/25594#independent-source-check)."
  scope := "Scalar Gaussian with positive variance. Entropy in nats."

register_result "differential-entropy-support-bound" where
  title := "Uniform densities maximize finite differential entropy on a support"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.7(a)",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_le_log_measure
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e2690b9e5b2d2a3d28883a54bc1a44d1e386010c \
    (https://github.com/cslib-community/cslib-frontier/pull/25594#independent-source-check)."
  scope := "Arbitrary reference measure. Equality requires finite support measure."

register_result "affine-differential-entropy" where
  title := "Differential entropy under an invertible affine transformation"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.7(b)",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_map_affine
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e2690b9e5b2d2a3d28883a54bc1a44d1e386010c \
    (https://github.com/cslib-community/cslib-frontier/pull/25594#independent-source-check)."
  scope := "Finite-dimensional real spaces, Haar measure and integrable log density."

register_result "discrete-cross-entropy-minimum" where
  title := "The true discrete law minimizes expected logarithmic loss"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 2.4",
      locator := "CUP prepublication 2024-08-16, p. 24 (PDF p. 49)" }
  ]
  theorems := [
    Cslib.Probability.PMF.crossEntropy_self,
    Cslib.Probability.PMF.extendedEntropy_le_crossEntropy,
    Cslib.Probability.PMF.crossEntropy_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    7b811e07fb72d15934b242607fd36ed30459990f \
    (https://github.com/cslib-community/cslib-frontier/pull/25264#independent-source-check)."
  scope := "Discrete laws with expected loss in bits. The minimizer is unique at finite entropy. \
    At infinite entropy all models incur infinite loss."

register_result "kernel-conditional-entropy" where
  title := "Conditional entropy given an arbitrary observation"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 1.3 and Theorem 1.4(d)",
      locator := "CUP prepublication 2024-08-16, pp. 10–11 (PDF pp. 35–36)" }
  ]
  theorems := [
    Cslib.Probability.kernelConditionalEntropy_eq_lintegral,
    Cslib.Probability.kernelConditionalEntropy_eq_extendedConditionalEntropy,
    Cslib.Probability.kernelConditionalEntropy_le,
    Cslib.Probability.kernelConditionalEntropy_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c65b5162177fbc73b67cc91269c3aae9ca9c8e4e \
    (https://github.com/cslib-community/cslib-frontier/pull/25396#independent-source-check)."
  scope := "Countable outcome. Equality also holds for infinite conditional entropy."

register_result "xor-equivocation" where
  title := "Posterior and equivocation under XOR noise"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.4(1)",
      locator := "CUP prepublication 2024-08-16, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.PMF.channelJoint_additiveChannel_swap,
    Cslib.Probability.PMF.conditionalSnd_xor,
    Cslib.Probability.PMF.conditionalEntropy_additiveChannel_swap
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c65b5162177fbc73b67cc91269c3aae9ca9c8e4e \
    (https://github.com/cslib-community/cslib-frontier/pull/25396#independent-source-check)."
  scope := "Uniform input. The flip probability is the disagreement probability."

register_result "measurable-conditional-divergence" where
  title := "Measurability and the integral chain rule for divergence"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Lemma 2.13, Definition 2.14 and Theorem 2.15",
      locator := "CUP prepublication 2024-08-16, pp. 31–32 (PDF pp. 56–57), (2.24)" }
  ]
  theorems := [
    Cslib.Probability.measurable_klDiv_kernel,
    Cslib.Probability.klDiv_compProd_right_eq_lintegral,
    Cslib.Probability.klDiv_compProd_eq_add_lintegral
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    b835094b06bf2ba5b417b1a93ea78bb52b7b2ebf \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Finite measures. Countable inputs or countably generated outputs."

register_result "divergence-product-decomposition" where
  title := "Divergence decomposition against product laws"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.16(c), corrected equality criterion",
      locator := "CUP prepublication 2024-08-16, p. 33 (PDF p. 58), (2.27)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_pi_eq_add_sum,
    Cslib.Probability.klDiv_pi_eq_sum_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    f77d47a90f19fce94968881f9f004fb033485517 \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Arbitrary measurable factors in (2.27), including equality at infinite marginal sum."

register_result "divergence-conditioning-equality" where
  title := "Equality in convexity of divergence for mixtures"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.16(e), corrected equality criterion",
      locator := "CUP prepublication 2024-08-16, pp. 33–34 (PDF pp. 58–59)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_comp_le_lintegral,
    Cslib.Probability.klDiv_comp_eq_lintegral_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    f77d47a90f19fce94968881f9f004fb033485517 \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Finite mixing measure and finite kernels with Markov reverse versions. \
    Infinite output divergence also gives equality."

register_result "divergence-processing-equality" where
  title := "Equality in data processing for a common channel"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.17, corrected equality criterion",
      locator := "CUP prepublication 2024-08-16, pp. 34–35 (PDF pp. 59–60), (2.28)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_comp_right_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    f77d47a90f19fce94968881f9f004fb033485517 \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Finite inputs to one Markov kernel. Equality holds for infinite output \
    divergence or vanishing reverse conditional divergence."

register_result "divergence-embedding" where
  title := "Divergence is invariant under measurable embeddings"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Corollary 2.18",
      locator := "CUP prepublication 2024-08-16, p. 35 (PDF p. 60)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_map_measurableEmbedding
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    7251d573fd272e18dae879a17ff7fcedd2546d48 \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Includes measurable injections between standard Borel spaces."

register_result "divergence-full-chain" where
  title := "Chain rule for divergence of finite tuples"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.16(c)",
      locator := "CUP prepublication 2024-08-16, p. 33 (PDF p. 58), (2.26)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_eq_sum_conditional
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    f77d47a90f19fce94968881f9f004fb033485517 \
    (https://github.com/cslib-community/cslib-frontier/pull/25348#independent-source-check)."
  scope := "Given conditional versions. Each step requires a countable prefix space or a \
    countably generated next coordinate."

register_result "density-divergence-integral" where
  title := "Divergence from densities and from countable mass functions"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 2.1 and density formulas",
      locator := "CUP prepublication 2024-08-16, p. 21 (PDF p. 46), (2.1), (2.2), (2.4), \
        p. 22 (PDF p. 47), (2.5), and p. 26 (PDF p. 51), (2.15)" }
  ]
  theorems := [
    Cslib.Probability.absolutelyContinuous_iff_rnDeriv_zero,
    Cslib.Probability.lintegral_neg_logRatio_le_exp_neg_one,
    Cslib.Probability.klDiv_eq_lintegral_logRatio,
    Cslib.Probability.PMF.klDiv_toMeasure_eq_tsum,
    Cslib.Probability.PMF.tsum_neg_logRatio_le_exp_neg_one
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    3e8713aec68b37a4f6c989d76052cd572ec1ea15 \
    (https://github.com/cslib-community/cslib-frontier/pull/25546#independent-source-check)."
  scope := "Lebesgue decompositions with dominated data law. The reference law may have a \
    singular part. Units are nats."

register_result "extended-log-ratio" where
  title := "Extended log ratios at zero and under rescaling"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 2.1 and (2.10)",
      locator := "CUP prepublication 2024-08-16, p. 25 (PDF p. 50)" }
  ]
  theorems := [
    Cslib.Probability.extendedLogRatio_swap,
    Cslib.Probability.extendedLogRatio_chain,
    Cslib.Probability.extendedLogRatio_mul_left
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    eac9321ce5971f87c159b0d1ff7749d552a9d009 \
    (https://github.com/cslib-community/cslib-frontier/pull/25511#independent-source-check)."
  scope := "Swap excludes two infinite inputs. Splitting and scaling exclude a common zero."

register_result "conditional-information-chain" where
  title := "Conditional mutual information, chain rules and data processing"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 3.6 and Theorem 3.7 (corrected equality)",
      locator := "CUP prepublication 2024-08-16, pp. 50–52 (PDF pp. 75–77), (3.9)–(3.12)" }
  ]
  theorems := [
    Cslib.Probability.measureCondMutualInfo_eq_klDiv,
    Cslib.Probability.measureCondMutualInfo_eq_zero_iff,
    Cslib.Probability.measureMutualInfo_chain,
    Cslib.Probability.measureCondMutualInfo_eq_zero_iff_condIndepFun,
    Cslib.Probability.measureMutualInfo_chain_map,
    Cslib.Probability.measureMutualInfo_dataProcessing,
    Cslib.Probability.measureMutualInfo_le_middle,
    Cslib.Probability.measureMutualInfo_eq_sum_conditional
  ]
  corollaries := [Cslib.Probability.measureMutualInfo_map]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    775aa5454be3e2207e852b09d7e10a79e7a1d437 \
    (https://github.com/cslib-community/cslib-frontier/pull/25529#independent-source-check)."
  scope := "Kernels use countable input or countably generated outputs. Conditional \
    distributions use standard Borel targets. The conditional independence criterion and \
    both data-processing bounds also use a standard Borel sample space. Part (f) uses \
    measurable embeddings. \
    Infinite retained information also gives equality in (3.12)."

register_result "conditional-information-projection" where
  title := "Projection onto conditionally independent laws"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Equation (4.6) following Theorem 4.3",
      locator := "CUP prepublication 2024-08-16, p. 69 (PDF p. 94)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_compProd_prod_eq_measureCondMutualInfo_add,
    Cslib.Probability.isLeast_klDiv_compProd_prod
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    775aa5454be3e2207e852b09d7e10a79e7a1d437 \
    (https://github.com/cslib-community/cslib-frontier/pull/25529#independent-source-check)."
  scope := "Optimization over the middle law and both endpoint kernels, in nats. \
    Countable middle space or countably generated endpoint spaces."

register_result "mutual-information-entropy" where
  title := "Mutual information and discrete entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.4(a–c,e)",
      locator := "CUP prepublication 2024-08-16, pp. 44–45 (PDF pp. 69–70)" }
  ]
  theorems := [
    Cslib.Probability.PMF.klDiv_add_extendedEntropy,
    Cslib.Probability.measureMutualInfo_add_kernelConditionalEntropy,
    Cslib.Probability.measureMutualInfo_diag,
    Cslib.Probability.PMF.measureMutualInfo_diag,
    Cslib.Probability.measureMutualInfo_add_joint_entropy,
    Cslib.Probability.measureMutualInfo_le_entropy
  ]
  corollaries := [Cslib.Probability.kernelConditionalEntropy_eq_zero_iff]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    e3b8155268152f033df6a5227a03ecb993a1874c \
    (https://github.com/cslib-community/cslib-frontier/pull/25605#independent-source-check)."
  scope := "Countable discrete outcomes in (b,c,e). Infinite information also gives \
    equality in (e). The differential identities in (d) are separate."

register_result "entropy-chain-prefix" where
  title := "Entropy chain rule with prefix conditional distributions"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 3.3",
      locator := "CUP prepublication 2024-08-16, p. 53 (PDF p. 78)" }
  ]
  theorems := [
    Cslib.Probability.measureCondMutualInfo_eq_kernelConditionalEntropy,
    Cslib.Probability.extendedEntropy_eq_sum_kernelConditionalEntropy
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    35ec49e91b1a9b83b817a95acdca5b771af638d2 \
    (https://github.com/cslib-community/cslib-frontier/pull/25579#independent-source-check)."
  scope := "Finite tuples of countable coordinates. Infinite entropies allowed."

register_result "relative-entropy-extended-potentials" where
  title := "Donsker–Varadhan formula for extended potentials"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.6, (4.11)",
      locator := "CUP prepublication 2024-08-16, pp. 72–73 (PDF pp. 97–98)" }
  ]
  theorems := [
    Cslib.Probability.lintegral_posPart_ne_top_of_klDiv_ne_top,
    Cslib.Probability.klDiv_eq_iSup_ereal
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    304942d03dabe9e8ea3fa60d58eb6e93f72b58d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/25615#independent-source-check)."
  scope := "Tests below positive infinity with defined expectation and positive finite \
    exponential moment. The positive-part bound allows positive infinity on a null set."

register_result "relative-entropy-continuous-potentials" where
  title := "Continuous tests for relative entropy and limits of normality"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.6, (4.12) and corrected (4.14)",
      locator := "CUP prepublication 2024-08-16, pp. 72–73 (PDF pp. 97–98)" }
  ]
  theorems := [
    Cslib.Probability.boundedContinuousTest_le_klDiv,
    Cslib.Probability.exists_tendsto_indicator_integral_exp,
    Cslib.Probability.klDiv_eq_iSup_boundedContinuous
  ]
  corollaries := [
    Cslib.Probability.sierpinski_klDiv_continuous_tests,
    Cslib.Probability.exists_normal_infinite_klDiv_zero_continuous_tests
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    304942d03dabe9e8ea3fa60d58eb6e93f72b58d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/25615#independent-source-check)."
  scope := "Normal Borel space with weakly regular sum. Indicator limits allow finite measures. \
    Normality alone fails without T₁. The Hausdorff ordinal example is outside standard Borel."

register_result "relative-entropy-lower-semicontinuity" where
  title := "Lower semicontinuity of relative entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.9, (4.19)",
      locator := "CUP prepublication 2024-08-16, p. 78 (PDF p. 103)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_le_liminf_of_setwise,
    Cslib.Probability.klDiv_le_liminf_of_tendsto
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    304942d03dabe9e8ea3fa60d58eb6e93f72b58d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/25615#independent-source-check)."
  scope := "Arbitrary filters. Weak convergence on normal Borel spaces when the sum of the \
    limiting laws is weakly regular. Setwise convergence on any measurable space."

register_result "differential-entropy-addition" where
  title := "Infinite and undefined entropy of sums"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Warning after Example 2.4, addition",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52)" }
  ]
  theorems := [
    Cslib.Probability.exists_extendedDiffEntropy_conv_eq_top,
    Cslib.Probability.exists_extendedDiffEntropy_sum_eq_none,
    Cslib.Probability.extendedDiffEntropy_conv_ne_none
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    a8f86a68246023064e7a7c56a649d831bb16acc9 \
    (https://github.com/cslib-community/cslib-frontier/pull/25762#independent-source-check)."
  scope := "Independent addition for infinite entropy. Dependence is necessary for undefined sums."

register_result "geometric-entropy" where
  title := "Entropy of the number of failures before a success"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.2 (entropy formula)",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_geometric
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Example 1.2 at commit 6e7b161705d5a03fccae0d71ab2d52adf7f88021 \
    (https://github.com/cslib-community/cslib-frontier/pull/25006#issuecomment-8249575803)."
  scope := "For 0 ≤ r < 1 the entropy is the binary entropy of r in bits divided by 1 − r. \
    Real.binEntropy_one_sub gives symmetry, and division by log 2 converts nats to bits."

register_result "kl-finite-quantization" where
  title := "Relative entropy from finite measurable partitions"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.5",
      locator := "CUP prepublication 2024-08-16, pp. 70–71 (PDF pp. 95–96), (4.9)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_eq_iSup_map_fin
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    00fa0857eebd73743e1037ca1e75859c75a9132e \
    (https://github.com/cslib-community/cslib-frontier/pull/25474#independent-source-check)."
  scope := "Arbitrary probability laws, with finite partitions represented by quantizer \
    fibers and the sum by the divergence of their induced laws."

register_result "kl-simple-tests" where
  title := "Donsker–Varadhan formula for simple functions"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.6, simple tests",
      locator := "CUP prepublication 2024-08-16, p. 72 (PDF p. 97), (4.11)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_eq_iSup_simple
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    00fa0857eebd73743e1037ca1e75859c75a9132e \
    (https://github.com/cslib-community/cslib-frontier/pull/25474#independent-source-check)."
  scope := "Real simple tests in nats. Negative objectives are clipped at zero, \
    attained by the zero test. Includes infinite divergence."

register_result "binary-gaussian-equivocation" where
  title := "Equivocation of a bit in Gaussian noise"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.4(2)",
      locator := "CUP prepublication 2024-08-16, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.binaryGaussian_comp_uniform,
    Cslib.Probability.posterior_binaryGaussian_true,
    Cslib.Probability.kernelConditionalEntropy_binaryGaussian,
    Cslib.Probability.monotone_kernelConditionalEntropy_binaryGaussian,
    Cslib.Probability.kernelConditionalEntropy_binaryGaussian_zero,
    Cslib.Probability.tendsto_kernelConditionalEntropy_binaryGaussian_zero,
    Cslib.Probability.tendsto_kernelConditionalEntropy_binaryGaussian_atTop
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c6a4ff0ce6dd83abe962701c2d323a8a7570b398 \
    (https://github.com/cslib-community/cslib-frontier/pull/25487#independent-source-check)."
  scope := "Monotonicity for finite priors. Posterior almost everywhere and limits for a fair bit."


register_result "mixture-divergence-derivatives" where
  title := "Right derivatives of divergence along probability mixtures"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 2.20",
      locator := "CUP prepublication 2024-08-16, pp. 36–37 (PDF pp. 61–62), (2.29)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_lawMix_left_ne_top,
    Cslib.Probability.hasDerivWithinAt_klDiv_lawMix_left,
    Cslib.Probability.klDiv_lawMix_right_ne_top,
    Cslib.Probability.hasDerivWithinAt_klDiv_lawMix_right,
    Cslib.Probability.hasDerivWithinAt_klDiv_lawMix_right_zero_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    272b8e73dff676d42527400f53adf236e14a79bb \
    (https://github.com/cslib-community/cslib-frontier/pull/25302#independent-source-check)."
  scope := "Finite forward divergence. Reverse derivative equals the singular mass."

register_result "mixture-divergence-quadratic-limit" where
  title := "Local quadratic limit of KL divergence"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 2.21",
      locator := "CUP prepublication 2024-08-16, pp. 37–38 (PDF pp. 62–63), (2.30)–(2.31)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_klDiv_lawMix_div_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    272b8e73dff676d42527400f53adf236e14a79bb \
    (https://github.com/cslib-community/cslib-frontier/pull/25302#independent-source-check)."
  scope := "Full right limit in nats. Infinite chi-square divergence is included."

register_result "kl-mixture-first-variation" where
  title := "Right derivatives of KL under one or two mixture perturbations"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 2.2",
      locator := "CUP prepublication 2024-08-16, p. 37 (PDF p. 62)" }
  ]
  theorems := [
    Cslib.Probability.hasDerivWithinAt_klDiv_lawMix_fixed,
    Cslib.Probability.hasDerivWithinAt_klDiv_lawMix_both
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    272b8e73dff676d42527400f53adf236e14a79bb \
    (https://github.com/cslib-community/cslib-frontier/pull/25302#independent-source-check)."
  scope := "In nats under sufficient integrability and finite-divergence conditions."

register_result "logarithmic-tail-infinite-entropy" where
  title := "An inverse logarithmic tail with infinite Shannon entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.3",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.PMF.exists_logTail_extendedEntropy_eq_top
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Example 1.3 at commit 6e7b161705d5a03fccae0d71ab2d52adf7f88021 \
    (https://github.com/cslib-community/cslib-frontier/pull/25006#issuecomment-8249575803)."
  scope := "The masses are c/(n ln² n) for n ≥ 2 and zero at 0 and 1 by totalized inversion. \
    The entropy of this same law is infinite in bits."

register_result "discrete-entropy-chain-rule" where
  title := "The chain rule and subadditivity for discrete joint entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(e)",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 12 (PDF p. 37), equation (1.2)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_chain_rule,
    Cslib.Probability.PMF.extendedEntropy_le_add_marginals
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Theorem 1.4(e) at commit 6e7b161705d5a03fccae0d71ab2d52adf7f88021 \
    (https://github.com/cslib-community/cslib-frontier/pull/25006#issuecomment-8249575803)."
  scope := "For any joint PMF, H(X,Y) = H(X) + H(Y|X) ≤ H(X) + H(Y) in bits. Entropies may \
    be infinite. Both variables are discrete and neither independence nor full support is assumed."

register_result "discrete-conditional-entropy-equality" where
  title := "Equality cases for conditioning discrete entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(d), corrected discrete case",
      locator := "CUP prepublication 2024-08-16, pp. 11–12 (PDF pp. 36–37)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedConditionalEntropy_le_extendedEntropy_map_snd,
    Cslib.Probability.PMF.extendedConditionalEntropy_eq_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked the correction at commit \
    5e3a924c1db1fd91158943d3df88cf1f84769b04 \
    (https://github.com/cslib-community/cslib-frontier/pull/25239#independent-source-check)."
  scope := "For pairs of discrete variables the observation comes first. The inequality holds \
    without finiteness assumptions. Independence characterizes equality when conditional \
    entropy is finite. Infinite conditional entropy always gives equality. Arbitrary \
    nondiscrete observations remain outside this result."

register_result "conditioning-dependent-infinite-entropy" where
  title := "Dependent discrete variables can attain equality in the conditioning bound"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(d) (counterexample to equality claim)",
      locator := "CUP prepublication 2024-08-16, pp. 10–11 (PDF pp. 35–36), Example 1.3" }
  ]
  theorems := [
    Cslib.Probability.PMF.exists_extendedConditionalEntropy_eq_not_independent
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked the counterexample at commit \
    5e3a924c1db1fd91158943d3df88cf1f84769b04 \
    (https://github.com/cslib-community/cslib-frontier/pull/25239#independent-source-check)."
  scope := "Original counterexample using a logarithmic tail and an independent fair bit. \
    Both entropies are infinite even though the pair determines its observed bit."

register_result "discrete-entropy-submodularity" where
  title := "Discrete entropy is submodular on finite coordinate selections"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.6",
      locator := "CUP prepublication 2024-08-16, p. 16 (PDF p. 41), (1.8)" }
  ]
  theorems := [
    Cslib.Probability.PMF.isSubmodular_extendedEntropy_map_restrict
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked this theorem at commit \
    ab43f894bdf45fb90c6d4d247492b766644568d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/25180#independent-source-check)."
  scope := "Entropy in bits can be infinite. Submodularity holds for finite selections from \
    arbitrary index types."

register_result "discrete-full-entropy-chain" where
  title := "The full entropy chain rule and equality cases for discrete subadditivity"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(g), corrected equality criterion",
      locator := "CUP prepublication 2024-08-16, p. 12 (PDF p. 37), (1.3)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_map_restrict_eq_sum,
    Cslib.Probability.PMF.extendedEntropy_map_restrict_le_sum,
    Cslib.Probability.PMF.extendedEntropy_eq_sum_eval_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked the correction at commit \
    ac3dd73db1fa9634f4e31f154aca99bda884f794 \
    (https://github.com/cslib-community/cslib-frontier/pull/25266#independent-source-check)."
  scope := "Finite ordered selections of discrete coordinates. Entropy in bits can be infinite. \
    Equality with the sum of marginal entropies is equivalent to mutual independence when \
    joint entropy is finite and holds automatically when it is infinite."

register_result "submodular-subset-averages" where
  title := "Concavity, ratio bounds and weighted covers for submodular functions"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 1.3",
      locator := "CUP prepublication 2024-08-16, p. 19 (PDF p. 44)" }
  ]
  theorems := [
    Cslib.Probability.PMF.expect_powersetCard_concave,
    Cslib.Probability.PMF.mul_expect_powersetCard_succ_le,
    Cslib.Probability.PMF.mul_iInf_le_tsum_of_isSubmodular
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    b5493e901406d4958e8c19a6247953482119d0e6 \
    (https://github.com/cslib-community/cslib-frontier/pull/25266#independent-source-check)."
  scope := "Real subset averages and nonnegative extended values for weighted covers."

register_result "subset-coupling-ratios" where
  title := "Mean coupling per coordinate is nonincreasing, with value zero at full size"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.5",
      locator := "CUP prepublication 2024-08-16, p. 19 (PDF p. 44)" }
  ]
  theorems := [
    Cslib.Probability.PMF.isSubmodular_subsetCoupling,
    Cslib.Probability.PMF.mul_expect_subsetCoupling_succ_le,
    Cslib.Probability.PMF.subsetCoupling_univ
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    89a86b47e9ff930d5e5dee1f9453817b9c54be5e \
    (https://github.com/cslib-community/cslib-frontier/pull/25506#independent-source-check)."
  scope := "Finite vectors with countable alphabets. Infinite information is allowed."

register_result "measure-mutual-information" where
  title := "Mutual information of a joint law"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 3.1, Example 3.1 and Theorem 3.2",
      locator := "CUP prepublication 2024-08-16, (3.1) and Example 3.1 on p. 42 (PDF p. 67), \
        Theorem 3.2 on pp. 42–43 (PDF pp. 67–68)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_swap,
    Cslib.Probability.measureMutualInfo_eq_zero_iff,
    Cslib.Probability.measureMutualInfo_map_le,
    Cslib.Probability.measureMutualInfo_map,
    Cslib.Probability.absolutelyContinuous_prod_marginals_of_countable
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    173ea33d4b07adf9ee1354bff205e3b1ef8bcc20 \
    (https://github.com/cslib-community/cslib-frontier/pull/25499#independent-source-check)."
  scope := "Nats. Deterministic processing with equality for measurable embeddings."

register_result "mutual-information-atomless-copy" where
  title := "Infinite information for copies of laws without countable support"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 3.1 and Theorem 3.4(a)",
      locator := "CUP prepublication 2024-08-16, pp. 42, 44 (PDF pp. 67, 69)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_diagonal
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    35ec49e91b1a9b83b817a95acdca5b771af638d2 \
    (https://github.com/cslib-community/cslib-frontier/pull/25579#independent-source-check)."
  scope := "Measurable diagonal. Includes mixed laws with a continuous component."

register_result "mutual-information-golden-formula" where
  title := "Golden formula and minimum mean divergence"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorems 3.2(a), 4.1 and Corollary 4.2",
      locator := "CUP prepublication 2024-08-16, pp. 42, 67–68 (PDF pp. 67, 92–93)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_eq_lintegral,
    Cslib.Probability.klDiv_fst_prod_eq_measureMutualInfo_add,
    Cslib.Probability.lintegral_klDiv_eq_measureMutualInfo_add,
    Cslib.Probability.measureMutualInfo_eq_lintegral_klDiv_sub,
    Cslib.Probability.isLeast_lintegral_klDiv,
    Cslib.Probability.lintegral_klDiv_eq_measureMutualInfo_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    173ea33d4b07adf9ee1354bff205e3b1ef8bcc20 \
    (https://github.com/cslib-community/cslib-frontier/pull/25499#independent-source-check)."
  scope := "Disintegration uses nonempty standard Borel output. The kernel identity uses \
    countable input or countably generated output."

register_result "mutual-information-product-minimizers" where
  title := "Nearest product laws and the infinite-information exception"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 4.3, corrected uniqueness",
      locator := "CUP prepublication 2024-08-16, p. 69 (PDF p. 94)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_prod_eq_measureMutualInfo_add,
    Cslib.Probability.isLeast_klDiv_prod,
    Cslib.Probability.klDiv_prod_eq_measureMutualInfo_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    173ea33d4b07adf9ee1354bff205e3b1ef8bcc20 \
    (https://github.com/cslib-community/cslib-frontier/pull/25499#independent-source-check)."
  scope := "Every product minimizes at infinity. Only the marginals minimize otherwise."

register_result "discrete-entropy-random-subset" where
  title := "Shearer's random-subset bound for discrete entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.8",
      locator := "CUP prepublication 2024-08-16, p. 18 (PDF p. 43), (1.17)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_mul_iInf_le_tsum_restrict
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked this theorem at commit \
    ab43f894bdf45fb90c6d4d247492b766644568d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/25180#independent-source-check)."
  scope := "Entropy in bits can be infinite. For a finite vector, independent selection uses one \
    vector law for each subset. Conditional entropy is expanded as the average of the selected \
    marginal entropies. The infimum is the minimum for nonempty finite index types."

register_result "fisher-information-transformation" where
  title := "Fisher information under reparametrization and independent repetition"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 2.3",
      locator := "CUP prepublication 2024-08-16, pp. 39–40 (PDF pp. 64–65)" }
  ]
  theorems := [
    Cslib.Probability.score_comp,
    Cslib.Probability.fisherMatrix_comp,
    Cslib.Probability.score_prod,
    Cslib.Probability.fisherMatrix_prod
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    84463167b06013934be5c54e44db794a47567ad0 \
    (https://github.com/cslib-community/cslib-frontier/pull/25613#independent-source-check)."
  scope := "Differentiability and integrability assumptions are explicit. Independent \
    repetition requires centered scores."

register_result "categorical-fisher-information" where
  title := "Fisher information, inverse and determinant for the categorical model"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.6",
      locator := "CUP prepublication 2024-08-16, p. 40 (PDF p. 65)" }
  ]
  theorems := [
    Cslib.Probability.fisherMatrix_categoricalMass,
    Cslib.Probability.inv_fisherMatrix_categoricalMass,
    Cslib.Probability.det_fisherMatrix_categoricalMass
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    37cd9345f38e5cf1acb3ea30fdf55b3ea8ce20d5 \
    (https://github.com/cslib-community/cslib-frontier/pull/25573#independent-source-check)."
  scope := "Open probability simplex with one dependent mass."

register_result "location-fisher-information" where
  title := "Location Fisher information and expected negative log Hessian"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.7",
      locator := "CUP prepublication 2024-08-16, p. 40 (PDF p. 65)" }
  ]
  theorems := [
    Cslib.Probability.fisherMatrix_location,
    Cslib.Probability.fisherMatrix_location_eq_neg_hessian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    37cd9345f38e5cf1acb3ea30fdf55b3ea8ce20d5 \
    (https://github.com/cslib-community/cslib-frontier/pull/25573#independent-source-check)."
  scope := "The location identity uses totalized derivatives and integrals. The Hessian \
    identity requires differentiability and integrability for integration by parts."

register_result "discrete-han-chain" where
  title := "Mean entropy of coordinate subsets is increasing and concave"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.7 and Remark 1.2 (uniform selection)",
      locator := "CUP prepublication 2024-08-16, pp. 17–18 (PDF pp. 42–43), (1.15)–(1.17)" }
  ]
  theorems := [
    Cslib.Probability.PMF.meanRestrictionEntropy_le_succ,
    Cslib.Probability.PMF.meanRestrictionEntropy_concave,
    Cslib.Probability.PMF.mul_meanRestrictionEntropy_succ_le,
    Cslib.Probability.PMF.extendedEntropy_mul_div_le_meanRestrictionEntropy
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked Theorem 1.7 and Remark 1.2 at \
    commit 139c4d6725f2e0c672507069d94766cc59eb36b6 \
    (https://github.com/cslib-community/cslib-frontier/pull/25238#independent-source-check)."
  scope := "Arbitrary discrete vectors with finitely many coordinates. Average entropy is in \
    bits. The additive form of concavity allows infinite entropy. The per-coordinate bounds \
    clear positive denominators for nonempty subsets and include the trivial zero-size case."

register_result "discrete-projection-count" where
  title := "Coordinate projection counts bound the size of a finite point set"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 1.2 (three projections)",
      locator := "CUP prepublication 2024-08-16, p. 18 (PDF p. 43)" }
  ]
  theorems := [
    Cslib.Finset.card_pow_le_prod_card_image_restrict_erase
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 verified the projection bound at commit \
    139c4d6725f2e0c672507069d94766cc59eb36b6 \
    (https://github.com/cslib-community/cslib-frontier/pull/25238#projections)."
  scope := "Deleting each coordinate in turn gives the three coordinate planes in dimension \
    three. The theorem works for any dimension at least two and arbitrary coordinate types, \
    including the real numbers. Only the set of points must be finite."
