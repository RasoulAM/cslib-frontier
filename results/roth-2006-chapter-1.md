# Roth (2006), Chapter 1 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 1, *Introduction*, printed pp. 1–25.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.002).
The chapter PDF used for this audit has SHA-256
`b3dcdc0310d6050d9a547811cd013ed824e85beccccea22151f6c6ee2471c008`.
The Lean inventory is a snapshot at Frontier commit `d060372897`, together with
`CslibFrontier/Probability/Coding/MaximumLikelihood.lean`, the module of its decoder definition, and
the erasure-channel results `ErasureAchievability.lean` and `ErasureConverseBounds.lean` in the same
directory, and the channel law in `CslibFrontier/Probability/PMF/Erasure.lean`.

All eight numbered results follow from library theorems. The main gaps are a single
capacity statement for the erasure channel, a converse for general memoryless channels, and decoders
with a failure output.

## Conventions

*Covered* means that the named declarations give the claim directly or by routine composition.
*Partial* means that a clause, or a proof with its own argument, is missing. *Open* means that this
pass found no matching statement. *Calculation* is a worked instance with no Lean statement.
*Source correction* marks a printed claim that needs a changed hypothesis or formula.

Names are in `Cslib.Code` unless qualified. `minDist` takes values in `ℕ∞` and is `⊤` for a code with
fewer than two words. `Cslib.BitString.decodingError` and `memorylessError` are errors for one
message; Roth's error probability is their maximum. `Cslib.Probability.PMF.infoCapacity` and
`Cslib.Probability.PMF.mutualInfo` are in bits, so Roth's base-q values divide by `Real.logb 2 q`.

| | Covered | Partial | Open | Calculation | Source correction |
|---|---|---|---|---|---|
| Numbered results (8) | 8 | 0 | 0 | 0 | 0 |
| Worked examples (12) | 6 | 4 | 0 | 1 | 1 |
| Problems, by part (28) | 14 | 3 | 1 | 10 | 0 |
| Definitions and claims (20) | 12 | 8 | 0 | 0 | 0 |

## Numbered results

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| Theorem 1.1 · 10 | Reliable coding below the capacity of the binary symmetric channel. | Covered | `exists_injective_memorylessError_lt_four_mul_exp_gallagerRateExponent` with `Cslib.Probability.PMF.gallagerRateExponent_pos_of_lt_capacity`, `Cslib.Probability.PMF.infoCapacity_additiveChannel` and `Cslib.Probability.PMF.entropy_coin`. The composition holds for every crossover probability and every maximum-likelihood decoder, uniformly in the codeword. |
| Theorem 1.2 · 10 | Above capacity the error probability tends to one. | Covered | `Cslib.BitString.eventually_one_sub_le_expect_decodingError` bounds the average error for every decoder, so the maximum also tends to one along any increasing lengths. |
| Proposition 1.3 · 12 | Correction of ⌊(d−1)/2⌋ errors. | Covered | `correctsErrors_iff`, `correctsErrors_iff_exists_decoder`. |
| Proposition 1.4 · 14 | Detection of d−1 errors. | Covered | `detectsErrors_iff`. The decoder form is Proposition 1.5 with τ = 0. |
| Proposition 1.5 · 14 | Correction of τ errors with detection up to τ+σ. | Covered | `exists_errorsAndErasuresDecoder` with no erasures. |
| Proposition 1.6 · 16 | Recovery of d−1 erasures. | Covered | `correctsErasures_iff`, `correctsErasures_iff_exists_decoder`. |
| Theorem 1.7 · 16–17 | One decoder for erasures, errors and detection. | Covered | `exists_errorsAndErasuresDecoder`. |
| Proposition 1.8 · 23 | Mutual information in base q lies between 0 and 1. | Covered | `Cslib.Probability.PMF.mutualInfo_nonneg`, `Cslib.Probability.PMF.mutualInfo_le_entropy_map_fst`, `Cslib.Probability.PMF.entropy_le_log_card`, for an input alphabet with at least two symbols. |

## Worked examples

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| 1.1 · 4 | The binary symmetric channel and its extreme cases. | Covered | `Cslib.BitString.bsc_apply_toReal`, `Cslib.BitString.decodingError_zero_eq_zero`, `Cslib.BitString.decodingError_symm`. |
| 1.2 · 4–5 | The q-ary symmetric channel. | Covered | `qarySymmetric`, `qarySymmetric_apply_toReal`, `memorylessError_qarySymmetric`. |
| 1.3 · 6 | The (3, 2, 3) repetition code. | Covered | `minDist_range_repetitionEncode`, `card_range_repetitionEncode`, `rate_range_repetitionEncode`. |
| 1.4 · 6 | The (3, 4, 2) parity code. | Covered | `minDist_range_parityComplete`, `card_range_parityEncode`, `rate_range_parityEncode`. |
| 1.5 · 7 | Majority decoding of three repeats. | Partial | `Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal` gives the tail that yields 3p²−2p³. The decoder's error and the comparison with p are not stated. |
| 1.6 · 8–9 | Maximum-likelihood and nearest-codeword decoding coincide for p < 1/2. | Source correction | At p = 0 a received word outside the code has likelihood zero for every codeword, so a maximum-likelihood decoder may choose any of them. `isMaximumLikelihoodDecoder_qarySymmetric_iff` proves the equivalence for 0 < p < 1 − 1/q. |
| 1.7 · 13 | The length-n repetition code corrects ⌊(n−1)/2⌋ errors. | Covered | `minDist_range_repetitionEncode`, `correctsErrors_iff`. |
| 1.8 · 13 | Three parity codewords at distance one from 001. | Calculation | |
| 1.9 · 14 | The length-n parity code detects one error. | Covered | `parityCode_detectsErrors_one`, for n ≥ 2. |
| 1.10 · 15–16 | Binary and q-ary erasure channels and their reliable rates. | Partial | `Cslib.Probability.erasureChannel` is the one-symbol law on any alphabet, parameterized by the probability of no erasure. `Cslib.Code.existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp` gives achievability on average over linear codes and `Cslib.Code.exists_erasureChannel_memorylessError_gt` a converse bound. One statement of the operational capacity is missing. |
| 1.11 · 24–25 | Capacity of the q-ary symmetric channel. | Partial | `Cslib.Probability.PMF.infoCapacity_additiveChannel` reduces capacity to the noise entropy. The closed form is not stated. |
| 1.12 · 25 | Capacity of the q-ary erasure channel. | Partial | `Cslib.Probability.mutualInfo_erasureBit_eq` gives the binary mutual-information identity. The maximum over input laws and the q-ary identity are missing. The coding bounds for the q-ary channel are listed at 1.10. |

## Problems

| Item · page | Claim | Status | Lean route and remaining work |
|---|---|---|---|
| 1.1 · 17–18 | Hard decisions on a Gaussian channel give a binary symmetric channel. | Partial | `ProbabilityTheory.cdf_gaussianReal_neg` and `Cslib.Probability.bayesRisk_gaussianObservation_bool` supply the one-symbol error. The equality of channel laws is missing. |
| 1.2 · 19 | An equilateral binary triangle of side 2t has a unique center. | Partial | `Cslib.BitString.hammingDist_add_hammingDist_median` gives existence. Uniqueness is missing. |
| 1.3 · 19 | Rank distance is a metric. | Covered | `Cslib.ForMathlib.Matrix.rank_add_le`, `Cslib.ForMathlib.Matrix.rank_neg`, `Matrix.rank_eq_zero_iff`. There is no named rank distance or metric instance. |
| 1.4 · 19 | A parity bit raises an odd distance by one. | Covered | `card_eq_and_minDist_image_parityComplete`. |
| 1.5 · 19 | Error probability for a two-word code. | Calculation | |
| 1.6(1) · 19 | Rate of a (7, 16) code. | Calculation | |
| 1.6(2) · 19 | Minimum distance of that perfect code. | Covered | `TietavainenGolay.minDist_of_isPerfectCode`, `TietavainenGolay.exists_codeWordDist_eq_of_isPerfectCode`. |
| 1.6(3)–(5) · 19 | Three error probabilities at p = 0.01. | Calculation | The tail formula is `Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal`. |
| 1.7 · 19 | Nearest-codeword decoding is maximum likelihood on the q-ary symmetric channel. | Covered | `Cslib.BitString.IsNearestDecoder.isMaximumLikelihoodDecoder`, including the endpoint p = 1 − 1/q. |
| 1.8 · 19–20 | Decoding with log-likelihood ratios. | Covered | `isMaximumLikelihoodDecoder_iff_logLikelihoodRatio`, for a finite output alphabet, with the converse. |
| 1.9(1) · 20 | Error probability as a sum over decision regions. | Covered | `memorylessError_eq_sum_region`. |
| 1.9(2) · 20 | Two square-root bounds over regions and outputs. | Covered | `memorylessError_le_sum_region_sqrt`. Extending the inner sum to all outputs only adds nonnegative terms. |
| 1.9(3) · 21 | Union Bhattacharyya bound. | Covered | `memorylessError_le_sum_bhattacharyya`. |
| 1.9(4) · 21 | The affinity is at most one, with its equality case. | Covered | `Cslib.Probability.PMF.bhattacharyya_le_one`, `Cslib.Probability.PMF.bhattacharyya_eq_one_iff`. |
| 1.9(5) · 21 | Binary-input form. | Covered | `memorylessError_le_sum_pow_hammingDist` with `Cslib.Probability.PMF.bhattacharyya_comm`. |
| 1.9(6) · 21 | q-ary symmetric form. | Covered | `memorylessError_le_sum_pow_hammingDist` with `bhattacharyya_qarySymmetric`. |
| 1.9(7) · 21 | Bound (M−1)γ^d. | Covered | `memorylessError_le_card_sub_one_mul_pow`. |
| 1.10 · 22 | Every decoder fails on some pattern of ⌊(d+1)/2⌋ errors. | Covered | Contrapositive of `correctsErrors_iff` and `correctsErrors_iff_exists_decoder`. |
| 1.11(1) · 22 | Rate of an (8, 16, 4) code. | Calculation | |
| 1.11(2) · 22 | A word within one of a codeword is at least three from the others. | Covered | `le_minDist_iff` with `hammingDist_triangle`. |
| 1.11(3)–(4) · 22 | Probabilities of two, and of three or more, errors. | Calculation | |
| 1.11(5) · 22 | Error probability of a radius-one decoder. | Partial | The noise tail has the formula cited for Problem 1.6. It is not connected to a decoder with a failure output. |
| 1.11(6) · 22 | Misdetection bound. | Open | |
| 1.12, 1.13 · 22 | Failure probabilities for two codes on the erasure channel. | Calculation | |

## Definitions and unnumbered claims

| Item · page | Status | Lean route and scope |
|---|---|---|
| Channel · 3 | Partial | Channels are functions into `PMF`, with memoryless extension `Cslib.Probability.PMF.piChannel`. There is no bundled family for channels with memory. |
| Encoder rate · 3 | Covered | `rate`, `rate_le_one`. |
| Additive channel · 5 | Partial | `Cslib.Probability.PMF.additiveChannel` treats noise independent of the input. |
| Block code, dimension and rate · 5 | Covered | Sets of words, `dimension`, `rate`. |
| Hamming distance and weight · 6 | Covered | Mathlib's `hammingDist` and `hammingNorm`, with `hammingDist_eq_hammingNorm`. |
| Minimum distance · 6 | Covered | `minDist`, `exists_hammingDist_eq_minDist`. |
| Decoder and error probability · 7 | Partial | `memorylessError`, `Cslib.BitString.decodingError`. The maximum over messages has no name. |
| Maximum-likelihood decoder · 8 | Covered | `IsMaximumLikelihoodDecoder`, `exists_isMaximumLikelihoodDecoder`. |
| Maximum a posteriori decoder · 8 | Partial | `Cslib.Probability.PMF.maxPosteriorGuess`. The agreement with maximum likelihood for a uniform prior is not stated. |
| Nearest-codeword decoder · 9 | Covered | `Cslib.BitString.IsNearestDecoder`, `Cslib.BitString.exists_isNearestDecoder`, over any alphabet. |
| Binary entropy · 9 | Partial | Symmetry, maximum and concavity are in Mathlib: `Real.binEntropy_one_sub`, `Real.binEntropy_eq_log_two`, `Real.strictConcave_binEntropy`. The infinite endpoint derivatives are not stated. |
| Capacity of the binary symmetric channel · 10 | Covered | `Cslib.BitString.isLUB_isAchievableRate`. |
| Converse heuristic · 11 | Partial | `Cslib.BitString.entropy_bscNoise`, `Cslib.BitString.logb_card_le_add_fano`. The count of typical errors is not specialized to this channel. |
| Disjoint spheres · 12–13 | Covered | `eq_of_hammingDist_le_of_two_mul_lt_minDist`. |
| General erasure channel · 16 | Partial | `Cslib.Probability.erasureChannel` is the law with one erasure probability for all inputs. `IsErasureChannel` is a deterministic map with an erasure budget. The condition on a general channel law is missing. |
| Distance after deleting ρ coordinates · 17 | Covered | `minDist_le_minDist_puncture_add`. |
| Mutual information · 23 | Covered | `Cslib.Probability.PMF.mutualInfo`. |
| Equality cases of Proposition 1.8 · 24 | Covered | `Cslib.Probability.PMF.mutualInfo_eq_zero_iff`, `Cslib.Probability.PMF.mutualInfo_bind_eq_entropy_map`, `Cslib.Probability.PMF.entropy_uniform`. |
| Capacity of a discrete memoryless channel · 24 | Covered | `Cslib.Probability.PMF.infoCapacity`, attained by `Cslib.Probability.PMF.exists_mutualInfo_channelJoint_eq_infoCapacity`. |
| Coding theorems for wider channel families · 23 | Partial | Achievability holds for finite memoryless channels by the theorem cited for Theorem 1.1. `eventually_one_sub_exp_le_memorylessError_qarySymmetric` is a converse for the q-ary symmetric channel. The general converse is missing. |

## Errata

The author's [second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
have no Chapter 1 item. The [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
rename the function in Problem 1.1, which is not the standard error function, and correct a name in the
hint to Problem 1.9(4). Neither list mentions the case p = 0 of Example 1.6.
