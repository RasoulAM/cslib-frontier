# Roth (2006), Chapter 4 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 4, *Bounds on the parameters of codes*, printed pp. 93–146.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.005).
The publisher PDF consulted for this audit has SHA-256
`b1378920bee6a898fe1aeb57e07e885a6eae7bf75ddb798f6376a78328f3ceb4`.

The 18 numbered results in the main text and four numbered results in its notes have
Lean routes. The seven worked examples and 33 end-of-chapter problems are listed separately.
The problem table identifies the corresponding Lean results and records a source qualification
for the Johnson examples in Problem 4.24.
It is a Chapter 4 inventory for the scope identified in
[#5194](https://github.com/cslib-community/cslib-frontier/issues/5194).

The chapter copy includes the revised comparison on p. 110. The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
affect several exercises, including 4.10, 4.12, 4.21 and 4.22. The number 4.22 in this
errata note denotes the exercise, which is distinct from the theorem in the notes.

## Conventions

F is a finite field of q elements (an alphabet of size q for 4.1 and 4.3). `V_q(n, t)` is the
volume of a Hamming ball. Entropy and divergence are in nats: Roth's `H_q(x)` is
`Real.qaryEntropy q x / log q`, so `q ^ (n H_q)` is `exp (n · qaryEntropy)`, and Roth's
`q ^ (-n D_q(θ‖p))` is `exp (-n · Cslib.Probability.binaryKL θ p)`. Names are in `Cslib.Code`
unless qualified. “Covered” means the comparison snapshot has a Lean route for the stated result. “Partial” identifies the part of a source obligation that remains open.

## Coverage matrix

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| 4.1 · 94 | Singleton bound, M ≤ q^(n−d+1) | Covered | `card_le_pow_of_le_minDist`; linear form `finrank_add_le_card_add_one`. |
| 4.2 · 95 | RS codes are MDS | Covered | `finrank_and_isMDSCode_reedSolomonSubmodule` with `isMDSCode_orthogonal_iff`. Roth's RS code is the kernel of the parity-check matrix, the dual of the evaluation code. |
| 4.3 · 95 | Sphere-packing bound | Covered | `card_mul_sum_choose_le_of_two_mul_lt_minDist`. |
| 4.4 · 97 | Linear [n, k, ≥ d] code exists if V_q(n−1, d−2) < q^(n−k) | Covered (#22326) | `exists_linearCode_of_sum_choose_lt` (GilbertVarshamovParityCheck) chooses parity columns one at a time, then takes a k-dimensional subspace of the kernel. The binary [7, 4, 3] Hamming parameters are a test case. |
| 4.5 · 98 | Fraction of bad codes | Covered (#22326) | `card_filter_linearCodes_minDist_lt_le` (Foundations RandomLinear) counts codes in `linearCodes F n k`, cleared of denominators. A private matrix count double counts pairs of a matrix and a bad message, using the q−1 nonzero multiples of each message. Averaging transfers it to codes, since each code has equally many generator matrices. |
| 4.6 · 100 | MacWilliams identity | Covered | `macwilliams_homWeightEnum`; (4.8) `macwilliams_weightCount_krawtchouk`; (4.11) `pless_binomial_moment`. |
| 4.7 · 105 | V_q(n, t) ≤ q^(n H_q(t/n)) for t/n ≤ 1−1/q | Covered | `sum_choose_mul_pow_le_exp_mul_qaryEntropy`, `card_filter_hammingDist_le_le_exp_mul_qaryEntropy`. |
| 4.8 · 106 | Shell lower bound, q^(n H_q(t/n))/(n+1) | Covered | `exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow` (shell); ball form `exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow` (#22343), used by 4.9's Elias route and 4.14. |
| 4.9 · 107 | Asymptotic sphere-packing bound, R ≤ 1 − H_q(δ/2) + o(1) | Covered (#22328) | `eventually_rate_le_one_sub_qaryEntropy_half` (EliasBassalygo) for families with relative distance ≥ δ. Here it is derived from the Elias bound via J_q(δ) ≥ δ/2. Roth's route is 4.3 with 4.8. |
| 4.10 · 107 | Asymptotic Gilbert–Varshamov bound | Covered | `exists_linearCode_of_le_entropyRate` (see the companion Chapter 12 result in the registry). |
| 4.11 · 107 | Johnson bound | Covered | `card_filter_hammingDist_le_mul_le_of_mul_le` (Johnson). |
| 4.12 · 108 | Elias bound | Covered | `eventually_rate_le_one_sub_qaryEntropy_johnsonRadius`. |
| 4.13 · 112 | Noise-weight tails, q^(−n D_q(θ‖p)) | Covered | [#22343](https://github.com/cslib-community/cslib-frontier/pull/22343). `qaryNoise_hammingNorm_le_le_exp` (i), `qaryNoise_le_hammingNorm_le_exp` (ii) in SymmetricChannel. The noise weight is binomial (`qaryNoise_toOuterMeasure_hammingNorm`). The tilted binomial tails are in `CslibFrontier.Probability.BinaryKL`. |
| 4.14 · 113 | Converse coding theorem | Covered | [#22343](https://github.com/cslib-community/cslib-frontier/pull/22343). `eventually_one_sub_exp_le_memorylessError_qarySymmetric` (SymmetricChannelConverse); finite form `exists_one_sub_le_memorylessError_qarySymmetric`. Encoders may repeat codewords and decoders return a message, which is at least as general as Roth's model. Roth's p > 0 follows from 1 − H_q(p) < R ≤ 1, so it is dropped. |
| 4.15 · 115 | Average over codes, error vector fixed | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). Taking μ = `PMF.pure e` in 4.16 (private example in Probability RandomLinear). |
| 4.16 · 116 | Average over codes, error on a ball | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `sum_linearCodes_toOuterMeasure_div_le`. Unconditional form: multiply Roth's conditional bound by μ(wt ≤ t). The error event (some nonzero codeword u has wt(e−u) ≤ wt e) bounds every nearest-codeword decoder under any tie-breaking. Codes are `linearCodes F n k`. `LinearCodeEnsemble` proves that every code has equally many generator matrices (Roth's Problem 2.2). |
| 4.17 · 117 | Coding theorem, averaged over linear codes | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `sum_linearCodes_qaryNoise_div_lt` for k ≤ r·n. The bound is q^(−n E_q(p, r)), sharper than Roth's 2·q^(−n E_q): both error parts are compared with one tilted distribution. `memorylessError_qarySymmetric_le` bounds the decoding error of any injective encoder into the code by the averaged event. |
| 4.18 · 118 | Fraction of good codes | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `card_filter_linearCodes_qaryNoise_lt` for every ρ > 0, with threshold q^(−n E_q)/ρ. |
| 4.19 · 138 | Delsarte LP bound | Covered | `card_code_le_delsarte_rat`. |
| 4.20 · 139 | Chernoff bound for i.i.d. sums | Covered | [#22395](https://github.com/cslib-community/cslib-frontier/pull/22395). `Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral` for a finite family indexed by `s` with a common law, for each z ∈ (0, 1] with z^X integrable. The infimum form follows. |
| 4.21 · 141 | Gallager random coding bound | Covered | [#22350](https://github.com/cslib-community/cslib-frontier/pull/22350). `sum_prod_toOuterMeasure_le_gallager` (RandomCoding) for any finite channel, input distribution, maximum-likelihood decoder family and ρ ∈ [0, 1]. Roth's X = Fⁿ, Y = Φⁿ is a special case. The encoder law is `PMF.pi`. The ρ-union bound, (4.26) with (4.27), is `sum_prod_toOuterMeasure_le_sum_sum_rpow`. |
| 4.22 · 144 | Coding theorem below capacity | Covered | `exists_injective_memorylessError_lt_four_mul_exp_gallagerRateExponent` gives the optimized strict bound with the rate-prescribed ceiling size, and `gallagerRateExponent_pos_of_lt_capacity` gives positivity. Units are nats. The fixed-parameter bound from [#22440](https://github.com/cslib-community/cslib-frontier/pull/22440) supplies expurgation. |

## Examples

| Item · page | Status | Lean route |
|---|---|---|
| 4.1 · 96 | Covered | Binary odd repetition codes are perfect: `exists_binaryRepetition_perfect` (TietavainenPerfectCodesAndGolay). |
| 4.2 · 96 | Covered | Hamming codes are perfect: `exists_hamming_perfect`. |
| 4.3 · 96–97 | Covered | `add_two_mul_le_of_binary_distance_five` gives the packing upper bound for binary codes of at least 2ᵏ words at length 2ᵐ−1. `exists_binary_linear_code_distance_five` proves existence with redundancy at most 2m using a BCH construction for m>0 and the zero code at m=0. |
| 4.4 · 99 | Covered | `homWeightEnum_simplexCode` gives the homogeneous enumerator. Substituting X = 1 gives Roth’s univariate form. |
| 4.5 · 101 | Covered | `homWeightEnum_hammingCode` gives the homogeneous MacWilliams transform with the nonzero cardinality denominator cleared. `orthogonal_simplexCode` identifies the normalized-projective parity-check kernel. |
| 4.6 · 104 | Covered | `weightCount_of_isMDSCode`. |
| 4.7 · 145–146 | Covered | The maximizing parameters, certified binary values, and numerical plot are in the [Example 4.7 audit](roth-2006-example-4-7.md). |

## Problems

The [independent primary-source review](https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372) records the six correspondence checks for the 44 registrations in the chapter problem registry.

The table records one disposition per problem. Partial means a matching Lean route exists for
some of the obligation. Open means this pass found no matching endpoint. Calculation identifies
worked instances without a separate formalization. New exercise endpoints are recorded in the
[Lean registry](../CslibFrontierResults/Entries/RothChapterFourProblems.lean).

| Problem · printed page | Obligation | Disposition | Lean route or remaining work |
|---|---|---|---|
| 4.1 · 119 | Generator column criterion and dual MDS equivalence. | Covered | `isMDSCode_range_vecMulLinear_iff` gives the generator criterion. The duality endpoint is `isMDSCode_orthogonal_iff`. |
| 4.2 · 119 | Systematic MDS criterion through square minors. | Covered | `isMDSCode_systematic_iff_totallyRegular` identifies the square-minor condition for the systematic parity block. |
| 4.3 · 119 | Residual code rank, fibers, and distance. | Covered | `finrank_residualLinear_add_one`, `card_residual_fiber`, `exists_residual_lift_hammingNorm_support_le`, and `le_minDist_residualLinear` apply to puncturing the support of a minimum-weight row. |
| 4.4 · 120 | Griesmer recurrence and bound, code lengths, and equality examples. | Covered | `GriesmerLengths.lean` gives shortest lengths, the recurrence, and both bounds. The simplex and the ordinary and shortened first-order Reed–Muller codes attain the Griesmer bound. |
| 4.5 · 120 | Cardinality of a Hamming ball centered at an arbitrary word. | Covered | `card_filter_hammingDist_le_eq_sum` gives the exact ball count, using `card_filter_hammingDist_eq_choose_mul_pow` for each shell. |
| 4.6 · 120 | Odd minimum distance of perfect codes. | Covered | `minDist_of_isPerfectCode` gives the lower bound and `exists_codeWordDist_eq_of_isPerfectCode` exhibits equality for codes with at least two words. |
| 4.7 · 120–121 | Order divisibility for perfect codes of prime length. | Covered | `orderOf_dvd_sub_of_isPerfectCode_prime_length` uses the exact packing identity with radius less than the length. The order condition gives dimensions 1, 12, 23 in the binary case and 1, 6, 11 in the ternary case. |
| 4.8 · 121 | Hamming weight recurrence and weight-three count. | Covered | `PerfectRadiusOneWeights.lean` gives exact fiber counts, the weight recurrence, its initial values, and the weight-three count. |
| 4.9 · 121 | Minimum-weight count for a perfect code containing zero. | Covered | `card_filter_weight_eq_minDist_of_isPerfectCode` counts minimum-weight words by partitioning the weight-(t+1) shell. |
| 4.10 · 121 | Constant-weight packing and attainment at minimum distance at least 2t+1. | Covered | The constant-weight packing inequality uses the corrected distance 2t+1. The minimum-weight shell of a perfect code attains equality. |
| 4.11 · 122 | Partition the complement of the parity code by radius-one neighborhoods of a Reed–Muller dual. | Covered | `AffineParityPartition.lean` gives unique covering of the parity-code complement, the size of each block, and the total count. |
| 4.12 · 122 | Sphere-packing restrictions and Singleton-type bounds for bursts. | Covered | `BurstPacking.lean` gives corrected Reiger and nonlinear bounds and the exact count of nonwrapping bursts used in the packing inequality. |
| 4.13 · 123 | Covering radius, syndrome leaders and the sphere-covering bound. | Covered | Parts 1–8 are in `CoveringRadius.lean` and `CoveringRadiusBounds.lean`. Part 1 gives the exact radii of the repetition and projective Hamming codes. |
| 4.14 · 123 | Finite ternary covering example for a betting form. | Covered | `isLeast_card_coveringRadius_one_ternary_length_thirteen` proves that 59,049 forms are necessary and sufficient. |
| 4.15 · 123 | Bad-code fraction for systematic parity-check matrices. | Covered | `card_filter_systematic_mulVec_eq_zero_mul_pow` gives the fixed-word count. `SystematicParityCheckEnsemble.lean` gives the bound for bad matrices and their distinct codes. |
| 4.16 · 124 | Alternative binomial formula for the Krawtchouk polynomial. | Covered | `Cslib.ForMathlib.Polynomial.eval_krawtchoukPoly_natCast_alternative` derives the formula from the generating function. |
| 4.17 · 124 | MacWilliams binomial moments for a code and its dual. | Covered | `macwilliams_weightCount_binomial_moment` derives the alternate form from the homogeneous transform, with powers cleared by the cardinality of the dual code. |
| 4.18 · 125 | Uniqueness and inversion of the MDS weight equations. | Covered | `existsUnique_weights_of_binomial_moments` and `mds_binomial_moment_solution` give uniqueness and both formulas for the abstract equations. |
| 4.19 · 125 | Bhattacharyya bound for maximum-likelihood decoding on the q-ary symmetric channel. | Covered | `memorylessError_qarySymmetric_le_bhattacharyya` yields the weight-enumerator bound per transmitted codeword. |
| 4.20 · 125–126 | Undetected error for the decoder that erases words outside the code. | Covered | `qarySymmetric_toOuterMeasure_undetected_eq_weightCount` gives the homogeneous weight-enumerator formula for every transmitted codeword. |
| 4.21 · 126 | ML decoding and error events for a q-ary erasure channel. | Covered | `erasureChannel_uniqueErasureDecode_failure_le` gives the author’s corrected bound. `erasureChannel_uniform_codeword_zero_or_none` gives the uniform-input identity. |
| 4.22 · 126–127 | Bounds on low-weight words using nonzero generator columns. | Covered | `WeightMoment.lean` gives the first moment, the enumerator derivative, the low-weight bound, and proves that the unique positive root attains the infimum on (0, 1]. |
| 4.23 · 127 | Plotkin bound, equality conditions, and equidistant constructions. | Covered | `Plotkin.lean` gives the averaging bounds. `PlotkinEquality.lean` gives the divisibility conditions, constructions, and converse characterization in the equality case. |
| 4.24 · 128 | Sharp Johnson examples from nonzero simplex and shortened first-order Reed–Muller codes. | Source qualification | `JohnsonSharpExamples.lean` proves the polynomial equality about zero, outside Proposition 4.11’s radius range. It gives in-range binary equality about the all-ones center and rules out in-range integer radii for q>2 for these code parameters. |
| 4.25 · 128 | Balanced-column construction attaining a Johnson configuration. | Covered | `balancedComposition_attains_johnson` constructs all columns with the specified composition and proves exact Johnson equality for the rows. |
| 4.26 · 129 | Discrete minimization of a quadratic under an integer sum constraint. | Covered | Both cost formulas, the balanced tuple and its sum, the adjacent-cost threshold, and the largest minimizing total are in `BalancedIntegerSquares.lean`. |
| 4.27 · 129 | Finite-integer refinements of the Johnson bound. | Covered | `BalancedIntegerSquares.lean` gives the ceiling identity. `RefinedJohnson.lean` proves the bound, equality condition, and all six shape claims. |
| 4.28 · 131 | Constant-weight codes attaining the refined Johnson configuration. | Covered | `exists_equidistant_code_attaining_refinedJohnson` gives positive length and exact weights and pairwise distances at each admissible rational radius. |
| 4.29 · 131 | Finite-integer improvements to the Plotkin bound and their relation to refined Johnson. | Covered | `refined_plotkin_bound` gives the finite binomial estimate by balancing symbol counts at each coordinate. `refinedJohnsonBound_maximum` identifies its normalized value with the maximum of the refined Johnson function. |
| 4.30 · 131 | Asymptotic Johnson behavior via constant-weight constructions. | Covered | `JohnsonSharpness.lean` proves the difference law, the pair tail, the finite existence theorem, and eventual exponential size. |
| 4.31 · 132–134 | Error versus misdetection trade-off for linear codes with a distance margin. | Covered | `DistanceMargin.lean` gives conditional and unconditional ensemble bounds, the strict tangent inequalities, and the explicit trade-off for average error and misdetection. |
| 4.32 · 134 | Converse at rate 1−p for the q-ary erasure channel. | Covered | `ErasureConverse.lean` gives the signed mask count and conditional bounds. `ErasureConverseBounds.lean` gives the decoder-error bounds, and `ErasureConverseExponent.lean` gives the unique balancing threshold in the nonsingular regime. |
| 4.33 · 135–136 | Linear-code achievability below capacity 1−p for the q-ary erasure channel. | Covered | `card_filter_rank_lt_mul_lt` gives the strict rank-deficiency bound. `ErasureAchievability.lean` gives the conditional error and the strict averaged bound at the unique threshold. |
