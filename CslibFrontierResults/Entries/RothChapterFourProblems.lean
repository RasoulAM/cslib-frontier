/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
import CslibFrontier.Foundations.Combinatorics.BalancedIntegerSquares
import CslibFrontier.Foundations.Data.Code.AffineParityPartition
import CslibFrontier.Foundations.Data.Code.BurstPacking
import CslibFrontier.Foundations.Data.Code.CoveringRadiusBounds
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.GriesmerLengths
import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Data.Code.JohnsonConstructions
import CslibFrontier.Foundations.Data.Code.JohnsonSharpExamples
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSGenerator
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.WeightMoment
import CslibFrontier.Foundations.Data.Code.PerfectCodePrimeLength
import CslibFrontier.Foundations.Data.Code.PlotkinEquality
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Foundations.Data.Code.RefinedJohnson
import CslibFrontier.Foundations.Data.Code.RefinedPlotkin
import CslibFrontier.Foundations.Data.Code.SimplexWeightEnum
import CslibFrontier.Foundations.Data.Code.SystematicParityCheckEnsemble
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.ConstantWeight
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.PerfectRadiusOneWeights
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.PerfectWeightCounts
import CslibFrontier.Foundations.Probability.BinaryEntropy
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.Coding.DistanceMargin
import CslibFrontier.Probability.Coding.ErasureAchievability
import CslibFrontier.Probability.Coding.ErasureChannel
import CslibFrontier.Probability.Coding.ErasureConverse
import CslibFrontier.Probability.Coding.ErasureConverseBounds
import CslibFrontier.Probability.Coding.ErasureConverseExponent
import CslibFrontier.Probability.Coding.ErrorDetection
import CslibFrontier.Probability.Coding.JohnsonSharpness
import CslibFrontier.Probability.Coding.MaximumLikelihood
import CslibFrontier.Probability.Coding.QaryGallager
import CslibFrontier.Probability.Coding.QaryGallagerExample
import CslibFrontierResults.Registry

/-!
# Problems from Roth's Chapter 4
-/

register_result "mds-generator-column-independence" where
  title := "Generator-column criterion for MDS codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.1", locator := "Ch. 4, p. 119" }]
  theorems := [Cslib.Code.MacWilliamsGleason.isMDSCode_range_vecMulLinear_iff]
  corollaries := [Cslib.Code.MacWilliamsGleason.isMDSCode_orthogonal_iff]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 119. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    Injectivity of the generator \
    means full row rank, so k is the dimension of the code."
  scope := "A linear code presented by an injective generator is MDS exactly when each \
    selection of k generator columns is linearly independent."

register_result "perfect-code-prime-length-order" where
  title := "Multiplicative order condition for perfect codes of prime length"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.7", locator := "Ch. 4, pp. 120–121" }]
  theorems := [Cslib.Code.TietavainenGolay.orderOf_dvd_sub_of_isPerfectCode_prime_length,
    Cslib.Code.TietavainenGolay.orderOf_two_zmod_twenty_three_dvd_sub_iff,
    Cslib.Code.TietavainenGolay.orderOf_three_zmod_eleven_dvd_sub_iff]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 120–121. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The explicit radius \
    restriction excludes the radius-n singleton case. The examples classify \
    dimensions satisfying the necessary condition."
  scope := "The code can be any perfect code of size q^k and radius less than its \
    prime length n. For n coprime to q the order of q modulo n divides n−k. \
    The restriction on radius holds automatically for a perfect code with at \
    least two words."

register_result "repetition-and-hamming-covering-radii" where
  title := "Exact covering radii for repetition and Hamming codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(1)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_repetition,
    Cslib.Code.hammingCoveringRadius_projectiveHamming]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The projective columns are \
    those of the ordinary Hamming code in Example 2.9, p. 32."
  scope := "For the repetition code the radius is n−ceil(n/q). For the projective Hamming \
    code it is one, with a positive number of check rows."

register_result "code-sphere-covering-bound" where
  title := "Sphere-covering bound for finite codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(2)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.pow_le_card_mul_sum_choose_of_hammingCoveringRadius_le]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The Hamming ball volume is \
    expanded as its binomial sum. The source takes the exact covering radius."
  scope := "For every finite code of covering radius at most r, its size times the \
    volume of a radius-r ball is at least the size of the ambient word space."

register_result "perfect-code-covering-radius-equality" where
  title := "Lower bound on the covering radius and characterization of equality"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(3)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.minDist_le_two_mul_add_one_of_hammingCoveringRadius_le,
    Cslib.Code.minDist_eq_two_mul_add_one_iff_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The formula d≤2r+1 is \
    equivalent to the source inequality. The minimum distance of codes with at \
    most one word is infinite in Lean, so the endpoints assume at least two \
    words."
  scope := "If r bounds the covering radius of a code with at least two words, its \
    minimum distance d is at most 2r+1, with equality exactly for r-perfect \
    codes."

register_result "code-covering-radius-redundancy" where
  title := "Redundancy bounds the covering radius of a linear code"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(4)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_card_sub_finrank]
  corollaries := [Cslib.Code.hammingCoveringRadius_le_rank_parityCheck]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    Rank-nullity identifies the \
    rank of the parity check with the redundancy."
  scope := "A linear code presented by a parity-check map has covering radius at most \
    the rank of the parity-check matrix."

register_result "code-covering-radius-coset-leaders" where
  title := "Covering radius from minimum-weight coset representatives"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(5)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_eq_iSup_iInf_hammingNorm]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    Taking the quotient map as \
    the label map recovers the source's cosets. Attainability ensures each \
    fiber is nonempty."
  scope := "The covering radius is the supremum over attainable coset labels of the \
    minimum Hamming weight in each fiber. For finite alphabets the supremum is \
    a maximum."

register_result "code-covering-radius-column-count" where
  title := "Covering radius from the number of parity-check columns"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(6)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_iff_exists_column_sum]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The source uses a full-row- \
    rank parity-check matrix, expressed as surjectivity of the associated \
    linear map."
  scope := "The covering radius is the least r such that every syndrome is a linear \
    combination of at most r columns of the parity-check matrix."

register_result "covering-radius-maximal-code" where
  title := "Covering radius of a code maximal for its distance constraint"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(7)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_of_maximal]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    At threshold r=d−1, the \
    maximality hypothesis is that every insertion drops the minimum distance \
    below d."
  scope := "If the minimum distance exceeds r and every insertion of a new word \
    reduces the minimum distance to at most r, the covering radius is at most \
    r."

register_result "covering-radius-parity-check-extension" where
  title := "Covering radius from failure of parity-check extension"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(8)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_of_append_column]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    At r=d−2, the hypotheses say \
    that every parity-check column extension lowers the distance below d."
  scope := "If every appended column lowers the original minimum distance from at least r+2 \
    to at most r+1, then the original covering radius is at most r."

register_result "ternary-length-thirteen-optimal-cover" where
  title := "Optimal radius-one covering at ternary length thirteen"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.14", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.isLeast_card_coveringRadius_one_ternary_length_thirteen]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 123. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    One word represents each \
    form. Correctly guessing at least twelve outcomes means distance at most \
    one."
  scope := "The least number of words needed to cover every ternary word of length \
    thirteen within radius one is 3^10. The witness is a ternary Hamming code."

register_result "krawtchouk-alternative-binomial-form" where
  title := "Alternative binomial formula for the Krawtchouk values"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.16", locator := "Ch. 4, p. 124" }]
  theorems := [Cslib.ForMathlib.Polynomial.eval_krawtchoukPoly_natCast_alternative]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 124. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The two binomial \
    coefficients and both powers agree term by term with the printed formula."
  scope := "At integer positions w≤n, the value of the Krawtchouk polynomial has the \
    alternative expansion over any characteristic-zero field."

register_result "macwilliams-alternative-binomial-moment" where
  title := "Alternative MacWilliams binomial moment identity"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.17", locator := "Ch. 4, p. 124" }]
  theorems := [Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_binomial_moment]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 124. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The dual cardinality \
    clears the source factor q^(k−r). The binomial coefficient vanishes beyond i=r."
  scope := "The binomial moment of the weight distribution is given by a weighted moment \
    of the dual distribution, with both sides expressed over the integers."

register_result "qary-symmetric-linear-code-bhattacharyya" where
  title := "Bhattacharyya weight-enumerator bound for linear codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.19", locator := "Ch. 4, p. 125" }]
  theorems := [Cslib.Code.memorylessError_qarySymmetric_le_bhattacharyya]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 125. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The sum is the ordinary \
    weight enumerator with its constant term removed. The ML condition admits \
    ties."
  scope := "The stated bound applies to every transmitted codeword over the memoryless \
    q-ary symmetric channel, and hence also to the average or maximum error."

register_result "qary-symmetric-linear-code-misdetection" where
  title := "Undetected-error probability from the homogeneous weight enumerator"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.20", locator := "Ch. 4, pp. 125–126" }]
  theorems := [Cslib.Code.qarySymmetric_toOuterMeasure_undetected_eq_weightCount]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 125–126. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The event is acceptance of \
    a wrong codeword. The common value per transmitted word gives the source \
    maximum."
  scope := "Over the memoryless q-ary symmetric channel the undetected-error \
    probability is the evaluated homogeneous weight enumerator minus the zero- \
    noise probability."

register_result "balanced-integer-quadratic-cost" where
  title := "Minimum quadratic cost at a prescribed integer sum"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.26(1)", locator := "Ch. 4, p. 129" }]
  theorems := [Cslib.ForMathlib.isLeast_sum_sq_sub_of_sum_eq,
    Cslib.ForMathlib.isLeast_sum_sq_sub_of_sum_eq_alternative,
    Cslib.ForMathlib.sum_and_cost_balanced_integer_tuple]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 129. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    Both printed forms agree, \
    and the proof constructs the balanced tuple."
  scope := "For sum mc−t, the minimum quadratic cost is m(c−v)^2+2(v−c)t+t."

register_result "balanced-integer-quadratic-cost-adjacent" where
  title := "Adjacent prescribed sums for the minimum quadratic cost"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.26(2)", locator := "Ch. 4, p. 129" }]
  theorems := [Cslib.ForMathlib.isLeast_integerSquareCosts_le_pred_iff,
    Cslib.ForMathlib.greatest_sum_attaining_least_integerSquareCost]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 129. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The printed threshold includes \
    a floor around v+1/2, which is also present in Lean."
  scope := "The adjacent minimum cost is nonincreasing at the step to s exactly when \
    s≤m⌊v+1/2⌋. This is also the largest total attaining the global minimum."

register_result "residual-code-exact-fibers" where
  title := "Residual-code dimensions, fibers, and light lifts"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.3", locator := "Ch. 4, pp. 119–120" }
  ]
  theorems := [Cslib.Code.finrank_residualLinear_add_one,
    Cslib.Code.card_residual_fiber,
    Cslib.Code.exists_residual_lift_hammingNorm_support_le,
    Cslib.Code.le_minDist_residualLinear]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 119–120. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The source first row is the \
    puncturing word. Restricting the other rows gives its residual code and \
    identifies the rank of the source matrix."
  scope := "With a minimum-weight puncturing word, the residual dimension drops by \
    one, each residual word has q lifts, a lift can be chosen light on the \
    deleted positions, and the residual distance is at least ceil(d/q)."

register_result "systematic-uniform-parity-check-image" where
  title := "A uniform systematic parity check on a fixed word"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.15(1)", locator := "Ch. 4, pp. 123–124" }
  ]
  theorems := [Cslib.Code.card_filter_systematic_mulVec_eq_zero_mul_pow]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 123–124. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The cleared denominator is \
    q^r for r=n−k. The two blocks model the given nonzero word and the \
    systematic matrix is [A | I]."
  scope := "For a fixed nonzero word, the probability under uniform A is zero when its \
    information block is zero and q^(−r) otherwise."

register_result "mds-binomial-moment-solution" where
  title := "The unique solution of the MDS weight equations"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.18", locator := "Ch. 4, p. 125" }
  ]
  theorems := [Cslib.Code.MacWilliamsGleason.existsUnique_weights_of_binomial_moments,
    Cslib.Code.MacWilliamsGleason.mds_binomial_moment_solution]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 125. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The variables are indexed \
    in reverse weight order as B(s)=W_(n−s). The two finite sums recover both \
    printed forms."
  scope := "The binomial moment array is invertible, and the two closed forms are \
    identified for the prescribed MDS right-hand side without a code-existence \
    hypothesis."

register_result "qary-erasure-weight-enumerator" where
  title := "Weight-enumerator bounds for erasure decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.21", locator := "Ch. 4, p. 126" }
  ]
  theorems := [Cslib.Code.erasureChannel_uniqueErasureDecode_failure_le,
    Cslib.Code.erasureChannel_uniform_codeword_zero_or_none]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 126. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The bound uses the author’s \
    corrected factor q−1. Retention η corresponds to erasure probability \
    p=1−η."
  scope := "The failure bound holds per codeword. Under a uniform choice of codeword \
    the probability of only zeros and erasures is the weight enumerator \
    divided by the size of the code."

register_result "erasure-random-generator-rank" where
  title := "Random generator rank bound for erasure achievability"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.33(1)", locator := "Ch. 4, p. 135" }
  ]
  theorems := [Cslib.Code.card_filter_rank_lt_mul_lt]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 135. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The count is over uniform \
    k×r matrices, with the denominator q^r and the full ensemble size cleared."
  scope := "The fraction of matrices of rank below k is strictly less than q^(k−r)."

register_result "qary-symmetric-gallager-parameter" where
  title := "Optimizing Gallager parameter for the symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.7", locator := "Ch. 4, pp. 145–146" }
  ]
  theorems := [Cslib.Code.gallagerRateExponent_qarySymmetric_of_le_critical,
    Cslib.Code.gallagerRateExponent_qarySymmetric_eq_at_log_ratio]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 145–146. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    The log ratio is base- \
    independent and agrees with Roth’s expression in the nonsingular range. \
    Rates in Lean are in nats."
  scope := "Parameter one attains the lower branch, and the explicit log-ratio \
    parameter attains the upper branch, including its capacity endpoint."

register_result "mds-systematic-square-minors" where
  title := "Systematic MDS codes and square minors"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.2", locator := "Ch. 4, p. 119" }
  ]
  theorems := [Cslib.Code.MacWilliamsGleason.isMDSCode_systematic_iff_totallyRegular]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 119. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The code generated by a systematic matrix is MDS exactly when every square \
    submatrix of its parity block is nonsingular."

register_result "shortest-linear-code-griesmer" where
  title := "Shortest linear codes and attained Griesmer bounds"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.4", locator := "Ch. 4, p. 120" }
  ]
  theorems := [Cslib.Code.exists_code_minLinearCodeLength_exact,
    Cslib.Code.add_minLinearCodeLength_ceilDiv_le,
    Cslib.Code.sum_ceilDiv_pow_le_minLinearCodeLength,
    Cslib.Code.singleton_le_minLinearCodeLength]
  corollaries := [Cslib.Code.add_sub_one_le_sum_ceilDiv_pow,
    Cslib.Code.sum_ceilDiv_pow_simplexCode,
    Cslib.Code.MacWilliamsGleason.orthogonal_simplexCode,
    Cslib.Code.finrank_reedMuller_firstOrder,
    Cslib.Code.minDist_reedMuller_firstOrder,
    Cslib.Code.sum_ceilDiv_pow_reedMuller_firstOrder,
    Cslib.Code.sum_ceilDiv_pow_shorten_reedMuller_firstOrder,
    Cslib.Code.finrank_and_minDist_shorten_reedMuller_firstOrder]
  review := .agentReviewed
  reviewNote := "Six-point source review by perfect, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 120. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Shortest length has an exact-distance witness. Residual puncturing gives the \
    recurrence. The Griesmer sum is at least d+k−1, which gives the Singleton bound. \
    The simplex, first-order Reed–Muller, and shortened first-order Reed–Muller \
    codes attain the bound."

register_result "perfect-radius-one-weight-recurrence" where
  title := "Weight counts of radius-one perfect codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.8", locator := "Ch. 4, p. 121" }
  ]
  theorems := [
    Cslib.Code.TietavainenGolay.card_filter_weight_eq_nearestDecoder_of_isPerfectCode,
    Cslib.Code.TietavainenGolay.weight_count_recurrence_of_isPerfectCode,
    Cslib.Code.TietavainenGolay.weight_counts_zero_one_of_isPerfectCode,
    Cslib.Code.TietavainenGolay.six_mul_weight_three_count_of_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Six-point source review by griesmer, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 121. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The exact radius-one fibers give the recurrence for every one-perfect code. Containing \
    zero supplies the initial values and weight-three count."

register_result "perfect-minimum-weight-count" where
  title := "Minimum-weight count of a perfect code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.9", locator := "Ch. 4, p. 121" }
  ]
  theorems := [Cslib.Code.TietavainenGolay.card_filter_weight_eq_minDist_of_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 121. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "For a perfect code containing zero with minimum distance 2t+1, the count follows by \
    partitioning words of weight t+1 among their unique nearby codewords."

register_result "constant-weight-packing" where
  title := "Packing bound and attaining constant-weight code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.10", locator := "Ch. 4, pp. 121–122" }
  ]
  theorems := [
    Cslib.Code.TietavainenGolay.card_mul_choose_le_of_constant_weight_of_pairwise_dist]
  corollaries := [
    Cslib.Code.TietavainenGolay.exists_constantWeight_code_attaining_packing_of_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 121–122. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The packing inequality uses the author's corrected distance 2t+1. The minimum-weight \
    shell of a perfect code containing zero attains it."

register_result "affine-parity-complement-partition" where
  title := "Affine parity-check partition of the parity complement"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.11", locator := "Ch. 4, p. 122" }
  ]
  theorems := [Cslib.Code.card_filter_parity_complement_hammingDist_le_one,
    Cslib.Code.existsUnique_affineParityCheck_hammingDist_le_one,
    Cslib.Code.natCard_affineParityCheckCode,
    Cslib.Code.card_filter_parity_complement,
    Cslib.Code.sum_card_affineParityCheck_complement]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 122. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Radius-one neighborhoods of the code defined by the affine parity check partition the \
    complement of the single-parity-check code, with exact block and complement counts."

register_result "systematic-parity-check-bad-code-fraction" where
  title := "Bad-code fraction in the systematic parity-check ensemble"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.15(2)", locator := "Ch. 4, p. 124" }
  ]
  theorems := [Cslib.Code.card_filter_systematic_dependent_columns_mul_le,
    Cslib.Code.card_filter_systematic_codes_minDist_le_mul_le,
    Cslib.Code.finrank_parityCheckCode_systematic]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 124. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The stated bound applies to the uniform systematic parity blocks and to their distinct \
    dimension-k codes. The difference of Hamming-ball volumes is expressed with \
    denominators cleared."

register_result "full-support-code-low-weight-counts" where
  title := "Full-support code weight moments and low-weight words"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.22", locator := "Ch. 4, pp. 126–127" }
  ]
  theorems := [Cslib.Code.MacWilliamsGleason.sum_vecHammingWeight_of_forall_coord_nonzero,
    Cslib.Code.MacWilliamsGleason.eval_one_derivative_weightPoly_of_forall_coord_nonzero,
    Cslib.Code.MacWilliamsGleason.card_weight_le_sInf_weightPoly,
    Cslib.Code.MacWilliamsGleason.exists_weightPoly_lowWeight_root_of_lt_mean,
    Cslib.Code.MacWilliamsGleason.exists_weightPoly_lowWeight_root]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 126–127. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372 \
    That review predates exists_weightPoly_lowWeight_root_of_lt_mean, which assumes t below the \
    mean weight. A separate Claude (Fable) agent compared it with pp. 126–127 on 2026-12-29. \
    https://github.com/cslib-community/cslib-frontier/pull/24401#issuecomment-8206973629"
  scope := "Nonzero generator columns give the exact first moment. The enumerator gives \
    a bound on low-weight words and the root criterion for optimizing it."

register_result "johnson-balanced-composition-attainment" where
  title := "Balanced column ensemble attaining the Johnson expression"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.25", locator := "Ch. 4, pp. 128–129" }
  ]
  theorems := [Cslib.Code.balancedComposition_attains_johnson]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 128–129. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "All columns with the prescribed composition give equal-weight, equidistant rows and \
    attain the cleared Johnson equality."

register_result "finite-refined-johnson-bound" where
  title := "Finite refinement and shape of the Johnson bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.27", locator := "Ch. 4, pp. 129–131" }
  ]
  theorems := [Cslib.Code.le_card_mul_refinedJohnsonBound,
    Cslib.Code.refinedJohnsonBound_eq_of_mul_eq,
    Cslib.Code.continuousOn_refinedJohnsonBound,
    Cslib.Code.refinedJohnsonBound_sub_of_mem_cell,
    Cslib.Code.concaveOn_refinedJohnsonBound,
    Cslib.Code.strictMonoOn_refinedJohnsonBound,
    Cslib.Code.strictAntiOn_refinedJohnsonBound,
    Cslib.Code.refinedJohnsonBound_eq_of_mem_flat_interval]
  corollaries := [Cslib.ForMathlib.ceil_ceil_div_natCast]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 129–131. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The refined bound and equality criterion hold for finite codes. The function is \
    continuous, piecewise affine and concave, increases and decreases on the stated open \
    intervals, and is constant between them."

register_result "finite-refined-plotkin-bound" where
  title := "Finite refinement of the Plotkin bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.29", locator := "Ch. 4, p. 131" }
  ]
  theorems := [Cslib.Code.refined_plotkin_bound]
  corollaries := [Cslib.Code.refinedJohnsonBound_maximum]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 131. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Balancing symbol multiplicities at each coordinate gives the finite binomial bound on \
    minimum distance. The maximum of the refined Johnson function is exactly the \
    same bound on relative distance."

register_result "binary-gallager-tenth-example" where
  title := "Certified values for the binary Gallager example"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.7", locator := "Ch. 4, p. 146" }
  ]
  theorems := [Cslib.Code.gallagerCriticalCrossover_binary_tenth,
    Cslib.Code.gallagerCapacity_binary_tenth_bounds,
    Cslib.Code.gallagerCriticalRate_binary_tenth_bounds,
    Cslib.Code.gallagerRateExponent_binary_tenth_zero_bounds]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 146. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "At crossover 1/10, the critical crossover is exactly 1/4. The capacity, critical rate, \
    and zero-rate exponent round to 0.5310, 0.1887, and 0.3219 in bits. The accompanying \
    audit includes a numerical plot."

register_result "burst-correction-packing" where
  title := "Bounds for correction of nonwrapping bursts"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.12", locator := "Ch. 4, p. 122" }
  ]
  theorems := [Cslib.Code.CorrectsNonwrappingBursts.two_mul_le_sub,
    Cslib.Code.CorrectsNonwrappingBursts.reiger,
    Cslib.Code.CorrectsNonwrappingBursts.card_le_pow_sub,
    Cslib.Code.natCard_nonwrappingBurst,
    Cslib.Code.CorrectsNonwrappingBursts.burst_packing_card,
    Cslib.Code.CorrectsNonwrappingBursts.burst_packing]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 122. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The bounds use the author's positive dimension correction and the corrected \
    count of nonwrapping bursts. The nonlinear version applies to nontrivial codes \
    over a finite additive alphabet."

register_result "plotkin-equality-linear-codes" where
  title := "Plotkin equality and its constructions"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.23(4–10)", locator := "Ch. 4, pp. 127–128" }
  ]
  theorems := [Cslib.Code.relative_distance_le_plotkin,
    Cslib.Code.plotkin_eq_constantCode,
    Cslib.Code.plotkin_eq_simplexCode,
    Cslib.Code.plotkin_eq_shorten_reedMuller_firstOrder,
    Cslib.Code.card_sub_one_dvd_of_plotkin_eq,
    Cslib.Code.card_le_of_plotkin_eq,
    Cslib.Code.exists_length_eq_mul_of_plotkin_eq,
    Cslib.Code.exists_finrank_minDist_plotkin_eq,
    Cslib.Code.hammingDist_eq_of_plotkin_eq,
    Cslib.Code.plotkin_eq_of_fullSupport_of_equidistant]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 127–128. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Constant, simplex, shortened affine, and repeated simplex constructions attain \
    equality. Equality forces the stated divisibility and distance conditions."

register_result "johnson-simplex-shortened-first-order" where
  title := "Johnson equality for simplex and shortened first-order examples"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.24", locator := "Ch. 4, p. 128" }
  ]
  theorems := [Cslib.Code.simplex_nonzero_johnson_eq,
    Cslib.Code.shortenedFirstOrder_nonzero_johnson_eq,
    Cslib.Code.simplex_nonzero_johnson_binary,
    Cslib.Code.shortenedFirstOrder_nonzero_johnson_binary,
    Cslib.Code.simplex_nonzero_johnson_ne_of_radius,
    Cslib.Code.shortenedFirstOrder_nonzero_johnson_ne_of_radius]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 128. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Zero-centered weights satisfy the stated polynomial equality above the radius \
    ceiling. Binary codes can be centered at the all-ones word to attain equality \
    within the ceiling, with positive radius in dimension at least two. For q>2 no \
    integer radius within the ceiling gives equality for these parameters."

register_result "johnson-asymptotic-sharpness" where
  title := "Exponential-size codes approaching the Johnson expression"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.30", locator := "Ch. 4, pp. 131–132" }
  ]
  theorems := [Cslib.Code.qaryNoise_bind_map_sub,
    Cslib.Code.qaryNoise_pair_hammingDist_le_le_exp,
    Cslib.Code.exists_code_of_johnson_union_bound,
    Cslib.Code.exists_exp_size_code_below_johnson]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 131–132. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Independent symmetric words give an exact difference law. The pair tail and \
    union bound yield finite and eventually exponential code size below the Johnson \
    curve."

register_result "erasure-converse-conditional-counts" where
  title := "Conditional decoding error in the erasure converse"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.32(1–3)", locator := "Ch. 4, pp. 134–135" }
  ]
  theorems := [Cslib.Code.sum_sub_one_card_erasureAgrees_eq,
    Cslib.Code.sum_sub_one_card_erasureAgrees_le_sum_card_decode_ne,
    Cslib.Code.sub_rpow_le_sum_erasureChannel_conditional_exact_mask_decode_ne,
    Cslib.Code.exists_le_erasureChannel_conditional_tail_real_decode_ne]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 134–135. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "The signed count bounds fixed-mask conditional failure and yields a transmitted \
    word with the stated tail-conditional failure probability when the conditioning \
    event has positive probability."

register_result "erasure-converse-error-exponent" where
  title := "Decoder-error lower bounds above erasure capacity"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.32(4–5)", locator := "Ch. 4, p. 135" }
  ]
  theorems := [Cslib.Code.exists_erasureChannel_memorylessError_ge,
    Cslib.Code.exists_erasureChannel_memorylessError_gt]
  corollaries := [Cslib.Code.existsUnique_erasureConverse_threshold]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 135. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "For an arbitrary decoder the error of some codeword obeys the two-factor bound \
    and the strict exponential lower bound at the unique balancing threshold."

register_result "erasure-achievability-error-exponent" where
  title := "Conditional and unconditional error below erasure capacity"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.33(2–3)", locator := "Ch. 4, pp. 135–136" }
  ]
  theorems := [Cslib.Code.card_filter_linearCodes_erasureAmbiguity_mul_lt,
    Cslib.Code.average_uniqueErasureDecode_failure_given_mask_lt,
    Cslib.Code.existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp]
  review := .agentReviewed
  reviewNote := "Six-point source review by erasureanalytic, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 135–136. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Averaging over all linear codes of the given dimension yields the strict \
    conditional bound and the strict exponential bound at a unique threshold."

register_result "refined-johnson-equidistant-attainment" where
  title := "Equidistant codes attaining refined Johnson"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.28", locator := "Ch. 4, p. 131" }]
  theorems := [Cslib.Code.exists_equidistant_code_attaining_refinedJohnson]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, p. 131. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "For the prescribed rational relative weight and code size, the construction \
    gives an injective row code attaining the refined Johnson distance."

register_result "symmetric-channel-distance-margin-tradeoff" where
  title := "Decoding error and misdetection with a distance margin"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.31", locator := "Ch. 4, pp. 132–134" }]
  theorems := [Cslib.Code.sum_linearCodes_distanceMargin_light_div_bounds,
    Cslib.Code.sum_linearCodes_distanceMargin_error_div_lt,
    Cslib.Code.sum_linearCodes_distanceMargin_undetected_div_le,
    Cslib.Code.qaryInnerExponent_exists_positive_slopes,
    Cslib.Code.sum_linearCodes_distanceMargin_tradeoff]
  corollaries := [Cslib.Probability.qaryEntropy_lt_tangent, Cslib.Probability.binaryKL_tangent_lt,
    Cslib.Code.memorylessError_qarySymmetric_distanceMarginDecode_eq,
    Cslib.Code.qarySymmetric_toOuterMeasure_distanceMargin_undetected_le,
    Cslib.Code.sum_linearCodes_distanceMargin_error_div_lt_of_balanced,
    Cslib.Code.sum_linearCodes_distanceMargin_undetected_div_lt_of_balanced]
  review := .agentReviewed
  reviewNote := "Six-point source review by source_check, independent agent. \
    Roth (Cambridge UP, 2006), Ch. 4, pp. 132–134. \
    https://github.com/cslib-community/cslib-frontier/pull/24165#issuecomment-8179192372"
  scope := "Uniform linear-code averages obey strict error and misdetection bounds with \
    reciprocal margin factors. The explicit factor ranges over all values at least one."
