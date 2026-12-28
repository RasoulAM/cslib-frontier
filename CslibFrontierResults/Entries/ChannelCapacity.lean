/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.AdditiveChannel
import CslibFrontier.Probability.ChannelInformationRadius

/-!
# Single-use information capacity of finite channels
-/

register_result "weakly-symmetric-channel-capacity" where
  title := "Uniform input achieves the capacity of a weakly symmetric channel"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 7.2.1",
      locator := "2nd edition, §7.2, pp. 190–191, equation (7.25)" },
    { paper := Shannon1948, theorem := "Capacity formula for symmetric transition matrices",
      locator := "Part II, §16, corrected reprint p. 26, final display" }
  ]
  theorems := [
    Cslib.Probability.PMF.infoCapacity_of_isWeaklySymmetric,
    Cslib.Probability.PMF.IsWeaklySymmetric.mutualInfo_uniform
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-src-19082 verified the weak symmetry definition, the \
    capacity formula and uniform attainment against CoverThomas2006 pp. 190–191, (7.25) at \
    7dfa96f21f \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#pullrequestreview-6428650139). \
    The outside agent src-comm-19082 verified Shannon’s symmetric case \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#issuecomment-7879869969)."
  scope := "Finite nonempty alphabets. The rows are permutations. Uniform input gives \
    uniform output, equivalently the column sums agree. This generalizes Shannon’s symmetric \
    case, which requires column permutations, to weak symmetry (CoverThomas2006, Theorem \
    7.2.1). The uniform prior attains the single-use capacity in bits, log₂ of the output \
    size minus the entropy of any row."
  corollaries := [
    Cslib.Probability.PMF.infoCapacity_additiveChannel,
    Cslib.Probability.PMF.infoCapacity_additiveChannel_pi
  ]

register_result "memoryless-channel-capacity" where
  title := "Mutual information is subadditive and information capacity adds for product channels"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Theorem 6.1(a), inequality (6.1), and Proposition 19.10, first assertion",
      locator := "CUP prepublication PDF (2024-08-16), §6.1, p. 106 and §19.2, p. 377" }
  ]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum,
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum_infoCapacity,
    Cslib.Probability.PMF.infoCapacity_piChannel
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent src-comm-19082 verified the product inequality and supremum \
    identity against Polyanskiy and Wu pp. 106 and 377 at c98ac3cc9a \
    (https://github.com/cslib-community/cslib-frontier/pull/19082#issuecomment-7879869969)."
  scope := "Given any joint prior, outputs are sampled independently from the coordinate \
    channels. The sum of coordinate mutual informations bounds the joint mutual information \
    in bits. Product inputs attain equality. For nonempty input alphabets the supremum over \
    joint priors is the sum of the individual suprema. Finite alphabets and channels may vary \
    across a finite index set, generalizing CoverThomas2006, §7.9, Lemma 7.9.2, pp. 206–207. \
    This covers the inequality in (6.1) without claiming its equality characterization."
  corollaries := [Cslib.Probability.PMF.mutualInfo_piChannel_pi]

register_result "channel-capacity-information-radius" where
  title := "Finite channel capacity equals the KL information radius with a unique optimal \
    output law"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025,
      theorem := "Theorem 5.4, Corollaries 5.5, 5.6, and 5.7",
      locator := "CUP prepublication PDF (2024-08-16), §§5.2-5.3, \
        printed pp. 94-96 (PDF pp. 119-121), eqs. (5.1)-(5.2)" }
  ]
  theorems := [
    Cslib.Probability.PMF.exists_mutualInfo_channelJoint_eq_infoCapacity,
    Cslib.Probability.PMF.support_subset_support_bind_of_mutualInfo_eq_infoCapacity,
    Cslib.Probability.PMF.klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq,
    Cslib.Probability.PMF.klDivBits_eq_ofReal_infoCapacity_of_mem_support,
    Cslib.Probability.PMF.saddlePoint_klDivBits,
    Cslib.Probability.PMF.bind_eq_of_mutualInfo_eq_infoCapacity,
    Cslib.Probability.PMF.ofReal_infoCapacity_eq_iInf_iSup_klDivBits,
    Cslib.Probability.PMF.existsUnique_iSup_klDivBits_eq_ofReal_infoCapacity
  ]
  review := .recorded
  scope := "Single-use channel capacity on a finite nonempty input alphabet and finite output \
    alphabet, measured in bits via `infoCapacity` and `klDivBits` (`ℝ≥0∞`). Some input law \
    attains capacity; its induced output law dominates every row (including unused inputs), \
    satisfies the saddle-point and KKT divergence bounds with equality on the optimizer's \
    support, is the unique minimizer of the KL information radius over all output distributions \
    (retaining `⊤` when a candidate misses support), and is shared by all maximizing priors."
  corollaries := [
    Cslib.Probability.PMF.ofReal_mutualInfo_channelJoint_add_klDivBits,
    Cslib.Probability.PMF.ofReal_infoCapacity_le_iSup_klDivBits,
    Cslib.Probability.PMF.infoCapacity_eq_of_klDivBits_le,
    Cslib.Probability.PMF.iInf_iSup_klDivBits_ne_top,
    Cslib.Probability.PMF.infoCapacity_eq_toReal_iInf_iSup_klDivBits
  ]
