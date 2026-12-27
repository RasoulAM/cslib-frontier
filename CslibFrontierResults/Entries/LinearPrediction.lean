/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Autocorrelation
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Autoregressive
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.CovarianceMethod
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.InfiniteMemory
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MinimumDelay
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.ModifiedCovariance
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MovingAverage
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MultiStep
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.PredictionGain
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.RationalDensity
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Simulation
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.SingularAutocorrelation
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.SpectralDensity

/-!
# Linear prediction
-/

register_result "levinson-durbin" where
  title := "The Levinson-Durbin recursion finds the best linear predictors of a stationary process"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Table 4.1; equations (4.3.9), (4.3.13), (4.4.10), (4.4.27) and (4.4.29); the \
        bound on the reflection coefficients; the step-up and step-down procedures",
      locator := "Sections 4.3 to 4.5, pp. 93-108" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.levinson_spec,
    Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_le,
    Cslib.LinearPrediction.HasAutocorrelation.levinson_reflect_spec,
    Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_reflect_le,
    Cslib.LinearPrediction.stepDown_stepUp
  ]
  corollaries := [
    Cslib.LinearPrediction.error_levinson_eq_sum,
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_le_one,
    Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_lt_one,
    Cslib.LinearPrediction.hasAutocorrelation_toLp
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-172 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 4a96495525 against the page \
    images of Sections 4.3 to 4.5. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23031#issuecomment-8105646447 It then \
    checked the two registered statements whose hypotheses were weakened, and the scope, at \
    commit 9f3f3094d2. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23031#issuecomment-8105947462"
  scope := "Wide-sense stationary sequences in a real inner product space: the inner products \
    only depend on the difference of the times. This includes random variables with finite \
    second moments, with no condition on the mean. For each memory m the recursion gives a \
    filter that solves the normal equations, and its squared error, which is the least one among \
    the filters of this memory with the coefficient one at lag zero. The reversed filter is the \
    best backward predictor. The coefficient `reflection r m` is the K_{m+1} of the source. It \
    has magnitude less than one if the next error is not zero; the source assumes a \
    nondeterministic process. One step down inverts one step up over any division ring if the \
    square of the reflection coefficient is not one; the source assumes a magnitude less than \
    one. Beyond the source: the recursion is also correct for a deterministic process, where the \
    reflection coefficients after an error zero are zero by convention, and the formula of its \
    error as a sum holds for any sequence r over a field. The running time and the lattice \
    filter are not included."

register_result "minimum-delay-prediction" where
  title := "Minimum delay of the best linear predictors, and the stability test"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The minimum delay property of the best predictors and the stability test by \
        reflection coefficients",
      locator := "Section 4.7, pp. 112-115" }
  ]
  theorems := [
    Cslib.LinearPrediction.forall_aeval_ne_zero_iff_exists_stepUp,
    Cslib.LinearPrediction.HasAutocorrelation.aeval_levinson_ne_zero
  ]
  corollaries := [
    Cslib.LinearPrediction.stepUpOnce_stepDown
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-174 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit e321075c6b against the page \
    images of Sections 4.6 to 4.8. No registered statement or scope has changed since then. \
    Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23040#issuecomment-8106541595"
  scope := "Real filters with finite memory and the coefficient one at lag zero, as polynomials \
    in the unit delay w, the inverse of the variable z of the source. No zero in the closed unit \
    disc of w means that all zeros in z are strictly inside the unit circle. A filter has this \
    property exactly if the step-up procedure gives it from reflection coefficients of magnitude \
    less than one; the source finds them by the step-down procedure, and one step up inverts one \
    step down. The filter of the Levinson-Durbin recursion for a wide-sense stationary sequence \
    has the property if its error is not zero. The source states this without a condition, but \
    it fails for some deterministic processes, such as a constant one. The condition is weaker \
    than a nondeterministic process. The proof is not the one of the source, which only excludes \
    zeros outside the unit circle; here zeros on the circle are excluded too. Not included: that \
    every filter with this property is the best predictor of some process, and the infinite \
    memory case."

register_result "autocorrelation-method" where
  title := "Deterministic processes and the autocorrelation method of linear prediction"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorems 4.8.1 and 4.8.2, and the uniqueness of the best predictor; the \
        autocorrelation method, equations (4.6.3), (4.6.7) and (4.6.8)",
      locator := "Sections 4.6 and 4.8, pp. 109-111 and 115-117" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_filter,
    Cslib.LinearPrediction.HasAutocorrelation.posSemidef_autocorrelationMatrix,
    Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_posDef,
    Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_ne_zero_iff_eq_levinson,
    Cslib.LinearPrediction.tsum_filter_levinson_sq_le,
    Cslib.LinearPrediction.aeval_levinson_timeAutocorrelation_ne_zero
  ]
  corollaries := [
    Cslib.LinearPrediction.isNondeterministic_iff_levinson,
    Cslib.LinearPrediction.isNondeterministic_timeAutocorrelation_iff,
    Cslib.LinearPrediction.hasAutocorrelation_shifts
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-174 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit e321075c6b against the page \
    images of Sections 4.6 to 4.8. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23040#issuecomment-8106541595 \
    Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, authoring fleet, \
    not human review) then checked the uniqueness statement, which became an equivalence, and \
    the changed scope sentences at commit 21aa7a2594 (before a rebase). Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23170#issuecomment-8114824039"
  scope := "Wide-sense stationary sequences in a real inner product space. A sequence is \
    nondeterministic if all its autocorrelation matrices are nonsingular. This holds exactly if \
    no nonzero filter with finite memory has the output zero, and exactly if all these matrices \
    are positive definite. The best predictor with memory m is unique exactly if the matrix of \
    order m is nonsingular. The autocorrelation method applies the Levinson-Durbin recursion to \
    the autocorrelation of a finite real signal, the windowed observations. Its filter minimizes \
    the sum over all times of the squared prediction errors among the filters of this memory with \
    the coefficient one at lag zero, and always has minimum delay. Beyond the source: Theorem \
    4.8.2 is an equivalence; for any even sequence over a field, all matrices are nonsingular \
    exactly if the recursion has no error zero; a finite signal is deterministic only if it is \
    zero. Not included: the covariance method, the ranks of the matrices of a deterministic \
    process, which have the entry singular-autocorrelation, and purely nondeterministic \
    processes."

register_result "covariance-method" where
  title := "The covariance method of linear prediction and the pitch predictor"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The covariance method, equations (4.6.3) to (4.6.6) and (4.6.10) to (4.6.13); \
        Problem 4.11",
      locator := "Section 4.6, pp. 109-112, and Section 4.11, p. 127" }
  ]
  theorems := [
    Cslib.LinearPrediction.forall_sumSqError_le_iff,
    Cslib.LinearPrediction.sum_sub_mul_sq,
    Cslib.LinearPrediction.sum_sub_div_mul_sq_le
  ]
  corollaries := [
    Cslib.LinearPrediction.exists_forall_sumSqError_le,
    Cslib.LinearPrediction.eq_of_sumSqError_le,
    Cslib.LinearPrediction.posSemidef_sampleCovarianceMatrix,
    Cslib.LinearPrediction.posDef_sampleCovarianceMatrix_iff,
    Cslib.LinearPrediction.exists_forall_sumSqError_le_imp_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-176 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit f480758721 against the page \
    images of Section 4.6 and Problem 4.11. No registered statement has changed since then; the \
    scope got a pointer to another entry. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23045#issuecomment-8106900711"
  scope := "A real signal and any finite set of times. The source leaves a finite interval of \
    times open in (4.6.3) to (4.6.6) and takes the times m to M for the covariance method, for \
    which the past samples needed are observed. The predictor coefficients minimize the sum of \
    the squared prediction errors over these times exactly if they solve the normal equations. \
    The matrix is positive semidefinite. The pitch predictor, over any linearly ordered field, \
    uses one past sample P steps back: the error is a square around the optimal factor plus the \
    least error. If all the past samples used are zero, the quotient is zero by convention and \
    every factor is optimal. Beyond the source: optimal coefficients always exist, and they are \
    unique if the matrix is nonsingular; the matrix is positive definite exactly if no nonzero \
    combination of the past samples vanishes at all these times; and an example with two samples \
    in which every optimal filter has a zero that violates minimum delay, which the source says \
    can happen. Not included: the search over the lag P, the Cholesky decomposition, the \
    stabilized covariance method (see modified-covariance-method), and that the matrix is \
    positive definite for a process with positive definite autocorrelation matrices."

register_result "infinite-memory-prediction" where
  title := "Linear prediction from the infinite past"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorem 4.9.1, Theorem 4.9.2 for finite memory, the Wiener-Hopf equation \
        (4.9.7), and purely nondeterministic sequences (4.8.8)",
      locator := "Sections 4.8 and 4.9, pp. 117-120" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.innovation,
    Cslib.LinearPrediction.HasAutocorrelation.filter_eq_innovation,
    Cslib.LinearPrediction.HasAutocorrelation.add_eq_innovation_iff,
    Cslib.LinearPrediction.norm_innovation_le
  ]
  corollaries := [
    Cslib.LinearPrediction.HasAutocorrelation.tendsto_error_levinson,
    Cslib.LinearPrediction.HasAutocorrelation.antitone_error_levinson,
    Cslib.LinearPrediction.HasAutocorrelation.notMem_past_iff,
    Cslib.LinearPrediction.eq_innovation_of_whitening
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-178 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    statements registered then, the definitions and the entry at commit 4230abdff3 against the \
    page images of Sections 4.8 and 4.9. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23057#issuecomment-8107482467 \
    Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, authoring fleet, \
    not human review) then checked the statement on condition (4.8.8), the statements with \
    weaker hypotheses and the changed entry at commit ab776a5cca. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23159#issuecomment-8114126780 The \
    same agent checked the last changes at commit f7d93c9791. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23159#issuecomment-8114127087"
  scope := "A stationary sequence in a real inner product space, for example a random process \
    with finite second moments; it need not be nondeterministic. The projection onto the closed \
    span of the earlier values must exist, which is always so in a complete space; condition \
    (4.8.8) does not need it. This projection is the best prediction from the infinite past; it \
    need not be a convergent series of the earlier values. The minimality and the second form of \
    Theorem 4.9.2 need no stationarity and also hold over the complex numbers. The prediction \
    errors are orthogonal and have the same mean square, and the errors of the Levinson-Durbin \
    recursion decrease to it. If a prediction is an unconditionally convergent series of the \
    earlier values, it is optimal exactly if its coefficients solve the Wiener-Hopf equations. \
    Theorem 4.9.2 is stated twice. For a filter with finite memory, coefficient one at lag zero \
    and no zeros in the open unit disc of the delay, an orthogonal output sequence implies that \
    the filter is optimal; the assumption of the source that the spectral density is nonzero \
    almost everywhere is not needed. The minimum delay filter of the source also has no zeros on \
    the unit circle. For any prediction error, optimality follows if the errors are orthogonal \
    and the earlier values can be recovered from the earlier errors. The present value is not \
    determined by the past exactly if the finite memory errors have a positive lower bound, which \
    is condition (4.8.8). Not included: a minimum delay filter with infinite memory in terms of \
    its transfer function, that the optimal filter has minimum delay, spectral factorization, and \
    the error formula of Theorem 4.9.3, which has the entry \
    infinite-past-prediction-error."

register_result "infinite-past-prediction-error" where
  title := "The least error of a prediction from the infinite past is the geometric mean of the \
    spectral density"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorem 4.9.3 and the prediction gain (4.9.27), (4.9.28)",
      locator := "Section 4.9, pp. 123-124" },
    { paper := Bingham2012,
      theorem := "Theorem 3 (i) and (iv) for an absolutely continuous spectral measure",
      locator := "Section 3" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq,
    Cslib.LinearPrediction.HasSpectralDensity.innovation_ne_zero_iff,
    Cslib.LinearPrediction.HasSpectralDensity.predictionGain_eq
  ]
  corollaries := [
    Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq_infimum,
    Cslib.LinearPrediction.HasSpectralDensity.norm_sq_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-180 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    all registered statements, the definitions and the entry at commit 85cff95f82 against the page \
    images of Section 4.9 of Gersho and Gray and Section 3 of Bingham. Since then only its \
    wording suggestions were applied; no registered statement has changed. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23069#issuecomment-8108090973"
  scope := "A stationary sequence in a real inner product space whose autocorrelation values are \
    the Fourier coefficients of a nonnegative integrable spectral density. The frequency is a \
    point of a circle of any length, with the normalized measure; the circle of Gersho and Gray \
    has length one and that of Bingham has length 2 pi. The process of Bingham may be complex; \
    here it is real. The projection onto the closed span of \
    the earlier values must exist, which is always so in a complete space. The error formula and \
    the prediction gain assume that the density is positive almost everywhere and that its \
    logarithm is integrable. Gersho and Gray assume a positive density in their derivation, not \
    in the statement of Theorem 4.9.3, and use the Fourier coefficients of the logarithm without \
    stating that it is integrable. Without these conditions the least error is zero, which is \
    part (i) of the theorem in Bingham and is not stated by Gersho and Gray. The proof does not \
    use a spectral factorization; it uses the theorem of Szego in the entry szego-infimum. Not \
    included: spectral measures with a singular part, parts (ii) and (iii) of the theorem in \
    Bingham, spectral factorization, and the optimal filter."

register_result "rational-density-prediction" where
  title := "The optimal prediction from the infinite past for a rational spectral density, by \
    spectral factorization"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The spectral factorization of a rational density and the optimal prediction \
        error filter, with the density of Problems 4.9 and 4.15",
      locator := "Section 4.9, pp. 120-121; Problems 4.9 and 4.15, pp. 126-127 and 129" }
  ]
  theorems := [
    Cslib.LinearPrediction.exists_spectral_factorization,
    Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq_of_rational,
    Cslib.LinearPrediction.HasSpectralDensity.filter_innovation_eq
  ]
  corollaries := [
    Cslib.LinearPrediction.HasSpectralDensity.exists_filter,
    Cslib.LinearPrediction.innovation_of_density_cos_two_mul,
    Cslib.LinearPrediction.exists_density_cos_two_mul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 5f267c09ce (before a rebase) \
    against the page images of Section 4.9 and Problems 4.9 and 4.15 of Gersho and Gray. No \
    registered statement has changed since then. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23083#issuecomment-8110402136"
  scope := "A stationary sequence in a real inner product space with a spectral density. The \
    factorization is for a quotient of two cosine polynomials that are positive on the unit \
    circle; the factors have real coefficients, constant coefficient one and no zeros in the \
    closed unit disc of the delay. The source assumes a nonzero density. The least error formula \
    and the optimal filter A / B also hold for factors with zeros on the unit circle. The optimal \
    filter is stated as a difference equation between the prediction errors and the sequence, not \
    as a convolution with an infinite impulse response. The projection onto the closed span of \
    the earlier values must exist, which is always so in a complete space. A filter with finite \
    memory multiplies the spectral density by the squared absolute value of its transfer \
    function, which the source uses in (4.9.8). For the density 17 - 15 cos 2w, the least error \
    and the moving average equation are given, and the moving average of white noise with mean \
    square 25/2 has this density; the autocorrelation, and the whitening filter with unit \
    variance output and the predictor as transfer functions, which the problems also ask for, are \
    not. Not included: the factorization of densities that are not rational, and the simulation \
    of a process with a given density."

register_result "rational-density-simulation" where
  title := "Simulation of a stationary sequence with a rational spectral density by a recursion \
    driven by white noise"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The recursion (4.10.2), the transient effect of its initial values, and the \
        process whose optimal filter is a given minimum delay polynomial (Section 4.7)",
      locator := "Section 4.7, pp. 114-115; Section 4.10, p. 125" }
  ]
  theorems := [
    Cslib.LinearPrediction.existsUnique_simulation,
    Cslib.LinearPrediction.tendsto_sub_of_filter_eq,
    Cslib.LinearPrediction.exists_poly_levinson_eq
  ]
  corollaries := [
    Cslib.LinearPrediction.HasSpectralDensity.exists_of_filter_eq,
    Cslib.LinearPrediction.innovation_eq_of_filter_eq,
    Cslib.LinearPrediction.HasAutocorrelation.poly_levinson_eq,
    Cslib.LinearPrediction.existsUnique_filter_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit b2645b7f83 (before a rebase) \
    against the page images of Sections 4.7 and 4.10 of Gersho and Gray. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23104#issuecomment-8111556689 The \
    same agent then checked the later changes of the title and the scope at commit 03deb68237. \
    Record: https://github.com/cslib-community/cslib-frontier/pull/23104#issuecomment-8111556964 \
    After that, poly_levinson_eq got a weaker hypothesis, which the same agent checked at commit \
    ab776a5cca. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23159#issuecomment-8114126780"
  scope := "Sequences in a real inner product space, for example random processes with finite \
    second moments. The white noise is an orthogonal sequence with constant mean square; \
    independence and Gaussian values are not needed. The recursion is A y = B e for two \
    polynomials in the delay. If A has no zeros on the unit circle and the space is complete, \
    then the recursion has exactly one bounded solution on all integer times. This solution is \
    stationary, and its spectral density is the mean square of the noise times the squared \
    absolute value of B / A. The source has a stable filter, so A has no zeros in the closed unit \
    disc of the delay, and it runs the recursion from initial values and calls the result \
    asymptotically stationary; it does not state the unique bounded solution. For such A, the \
    source states without proof that the initial values have only a transient effect; here two \
    solutions with the same input from some time on have a difference that tends to zero. If A \
    has zeros in the open unit disc, then the bounded solution can depend on later noise. If A \
    has no zeros in the closed unit disc, B has none in the open unit disc and both constant \
    coefficients are one, then the driving noise is the error of the best prediction from the \
    infinite past, if this prediction exists, which is always so in a complete space. The minimum \
    delay filter of the source has no zeros of B on the unit circle. A polynomial A without zeros \
    in the closed unit disc and with constant coefficient one is the optimal prediction error \
    filter, for each memory that is at least its degree, of the solution for B = 1 and noise that \
    is not zero. Not included: the approximation of densities that are not rational, the \
    distribution of the simulated process, and the generation of the noise."

register_result "singular-autocorrelation" where
  title := "Autocorrelation matrices of a deterministic process, and linear independence of a \
    nondeterministic one"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "The linear independence (4.8.1), (4.8.2) and the remark after (4.8.3), before \
        Theorem 4.8.1; the singular matrices of a deterministic process, after Theorem 4.8.1; \
        Problem 4.7",
      locator := "Section 4.8, pp. 115-117, and Section 4.11, p. 126" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.rank_autocorrelationMatrix,
    Cslib.LinearPrediction.HasAutocorrelation.mem_span_of_error_eq_zero,
    Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_linearIndependent
  ]
  corollaries := [
    Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_ne_zero_iff_error,
    Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_eq_zero_of_le,
    Cslib.LinearPrediction.HasAutocorrelation.eq_zero_of_sum_window_eq_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 21aa7a2594 (before a rebase) \
    against the page images of Section 4.8 and Problem 4.7. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23170#issuecomment-8114824039 The same \
    agent then checked the weaker hypothesis of the statement for Problem 4.7 and the changed \
    scope sentences at commit 2d708fcb2b. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23170#issuecomment-8115875899"
  scope := "Wide-sense stationary real sequences in a real inner product space. The \
    autocorrelation matrix of order m is nonsingular exactly if no memory less than m gives a \
    perfect prediction, so all orders after a singular matrix are singular. If d is the least \
    memory that gives a perfect prediction, then the matrix of order m has the rank min m d; the \
    source only says that the rank of a singular matrix, which here is one of order greater than \
    d, is less than its order. In this case each value, also a past one, is a linear combination \
    of any d consecutive values; the source states this for the future values. A process is \
    nondeterministic exactly if its values are linearly independent; the source calls them \
    linearly independent with probability one. The finite span and the linear independence are \
    stated for a normed space, where equality stands for equality with probability one. Problem \
    4.7 only asks that the linear combination has norm zero, and holds for each coefficient at \
    which the window is not zero; the source leaves this condition out. Not included: the claim \
    of the source, pp. 111-112, that the matrix of the covariance method is always positive \
    definite if the autocorrelation matrices are positive definite. It cannot hold for all \
    samples: for independent random signs the autocorrelation matrices are the identity, but \
    constant samples have positive probability and give a singular matrix for memory at least \
    two. This example is not formalized."

register_result "multi-step-prediction" where
  title := "Linear prediction several steps ahead, and its recursion in the memory"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problems 4.5 and 4.14",
      locator := "Section 4.11, pp. 126 and 128-129" }
  ]
  theorems := [
    Cslib.LinearPrediction.HasAutocorrelation.forall_norm_sub_filter_le_iff,
    Cslib.LinearPrediction.HasAutocorrelation.filter_multiStep,
    Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_multiStep_le
  ]
  corollaries := [
    Cslib.LinearPrediction.degree_multiStep_lt,
    Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_sq,
    Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_multiStep_one_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 4c26f72405 (before a rebase) \
    against the page images of Problems 4.5 and 4.14. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23184#issuecomment-8115444742"
  scope := "Wide-sense stationary real sequences in a real inner product space. The prediction of \
    the value s steps ahead from the m newest values is optimal exactly if its coefficients solve \
    the normal equations; Problem 4.5 asks for this predictor and does not state it. The number s \
    of steps, M in the source, can be any integer. The recursion multiStep finds such \
    coefficients for each s and m without solving a linear system: it combines the predictor with \
    one value less in the memory, which looks one step further ahead, with the prediction error \
    filter of the Levinson-Durbin recursion. Problem 4.14 is one step of this recursion with s = \
    1. Its part (b) asks for the coefficients f_i in terms of d_i, c_i and r_i and does not state \
    them; the step gives f_i = d_i - k c_i, where c_0 = 1, d_0 = 0, and k is the quotient of the \
    sum of d_i r_i from i = -1 to m, with d_(-1) = 1, and the one-step error of order m. The \
    recursion over all memories is not in the source. There is no condition on the \
    autocorrelation matrices, so perfectly predictable sequences are included. The mean squared \
    error is stated for every solution of the normal equations. One step ahead, the recursion has \
    the error of the Levinson-Durbin recursion. Not included: the uniqueness of the predictor, \
    and a count of the operations."

register_result "moving-average-prediction" where
  title := "Linear prediction of a moving average of order one"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problem 4.12",
      locator := "Section 4.11, pp. 127-128" }
  ]
  theorems := [
    Cslib.LinearPrediction.levinson_movingAverage,
    Cslib.LinearPrediction.norm_innovation_movingAverage_sq
  ]
  corollaries := [
    Cslib.LinearPrediction.tendsto_error_levinson_movingAverage,
    Cslib.LinearPrediction.hasAutocorrelation_movingAverage,
    Cslib.LinearPrediction.innovation_movingAverage_ne
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 259a8dcd1f (before a rebase) \
    against the page image of Problem 4.12. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23205#issuecomment-8116039643"
  scope := "The sum of white noise with mean square one and b times its last value, for each real \
    b; the source has b = 3, and asks for the predictor of order 10 and for a plot of the \
    prediction gain for memories up to 10. The prediction error filters and the errors have \
    closed formulas for each memory, which are not in the source. The errors tend to the larger \
    one of 1 and the square of b, which is the error for the infinite past if this has an \
    orthogonal projection. Not included: the prediction gain in decibels and its plot."

register_result "modified-covariance-method" where
  title := "The modified covariance method gives a minimum delay prediction error filter"
  topic := "signal processing"
  sources := [
    { paper := KabalLibtsp2003,
      theorem := "Routine SPcovMXpc",
      locator := "Section Description" }
  ]
  theorems := [
    Cslib.LinearPrediction.aeval_stepUp_modifiedReflection_ne_zero
  ]
  corollaries := [
    Cslib.LinearPrediction.sumSqError_succ_eq,
    Cslib.LinearPrediction.abs_modifiedReflection_lt_one
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 89bfad809d (before a rebase) \
    against the description of the routine and Gersho and Gray, Section 4.6. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23221#issuecomment-8117324645 The same \
    agent then checked the corollary on the bound of the reflection coefficients, which no longer \
    assumes optimal coefficients, and the changed scope sentence at commit 3723b1f452. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23221#issuecomment-8119203443"
  scope := "Real signals and sums over a finite set of times, for any optimal predictors of the \
    covariance method, also for singular matrices. The magnitudes of the reflection coefficients \
    come from the ratios of successive errors and the signs from the last coefficients of the \
    prediction error filters. The filter has no zero in the closed unit disc of the delay for \
    each memory with a nonzero error. The bound on the reflection coefficients also holds for \
    coefficients that are not optimal. Gersho and Gray, Section 4.6, p. 112, mention the method \
    without its equations. Not included: the Cholesky decomposition, the treatment of matrices \
    that are numerically not positive definite, and the error of the new filter on the signal."

register_result "order-two-prediction" where
  title := "The optimal linear predictor of order two"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problem 4.8",
      locator := "Section 4.11, p. 126" }
  ]
  theorems := [
    Cslib.LinearPrediction.levinson_two
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit d6b459b1c2 (before a rebase) \
    against the page image of Problem 4.8. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23255#issuecomment-8119170972"
  scope := "The prediction error filter with memory two and its squared error as functions of the \
    autocorrelation at the lags 0, 1 and 2, over any field, if the autocorrelation matrices of \
    the orders one and two have nonzero determinants. The source asks for the coefficients and \
    does not state them; the formula for the error is an addition. The source writes the \
    prediction with a minus sign, so its coefficients are those of the filter. The statement is \
    about the value of the Levinson-Durbin recursion, which is part (b) of the problem; that this \
    is the optimal predictor of a stationary sequence is part of another entry. Not included: the \
    solution of the matrix equation in part (a)."

register_result "autoregressive-prediction" where
  title := "Linear prediction of an autoregressive sequence of order one"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problem 4.10",
      locator := "Section 4.11, p. 127" }
  ]
  theorems := [
    Cslib.LinearPrediction.levinson_pow_natAbs,
    Cslib.LinearPrediction.HasAutocorrelation.hasAutocorrelation_sub_smul,
    Cslib.LinearPrediction.HasAutocorrelation.innovation_eq_sub_smul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit d6b459b1c2 (before a rebase) \
    against the page image of Problem 4.10. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23255#issuecomment-8119170972"
  scope := "Stationary sequences whose autocorrelation at lag k is the power |k| of a real number \
    a; the source has a = 0.9. Such a sequence can only exist if a is at most 1 in absolute \
    value. The optimal predictor for each memory from one on is a times the last value, with the \
    squared error 1 minus the square of a. The formula for the recursion holds over any field. \
    The differences between the values and their predictions are white noise, so that the \
    sequence is autoregressive of order one, and they are the innovation, so that no prediction \
    from the infinite past is better; this assumes an orthogonal projection onto the past. The \
    source has a random process with mean zero; here it is a sequence in a real inner product \
    space, and the mean plays no role. Not included: the existence of such a sequence if a is not \
    0 or 1, the prediction gain in decibels and its plot, and the number asked for in part (c)."

register_result "predictive-quantization" where
  title := "The fundamental theorem of predictive quantization, and delta modulation"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorem 7.3.1; equations (7.2.1) and (7.4.3)",
      locator := "Sections 7.2 to 7.4, pp. 204-216" }
  ]
  theorems := [
    Cslib.PredictiveCoder.decode_encode_sub
  ]
  corollaries := [
    Cslib.PredictiveCoder.decodeUpTo_encode,
    Cslib.PredictiveCoder.difference_eq,
    Cslib.decode_deltaModulator_succ,
    Cslib.abs_decode_deltaModulator_sub_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 68117465874d against the page \
    images of the sources. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126339414 \
    It then checked the changed statements and the scope at commit 35302b7f1273. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126356916"
  scope := "The input is a sequence in any group, written additively, from time zero on. The \
    predictor is any function of the values reproduced before, and it may change with time, like \
    the quantizer. The theorem says that the error of each reproduced value is the error of the \
    quantizer for the difference at the same time; the source states the equality of the mean \
    squared errors, which follows. The last corollary is not in the source: a delta modulator with \
    step D and predictor coefficient a has an error of at most D at all times, if the first input \
    is at most 2 D in size and each input is within (2 - |a|) D of a times the one before. Channel \
    errors and the approximate signal-to-noise ratios are not included."

register_result "closed-loop-prediction-gain" where
  title := "The closed-loop prediction gain is at most the infinite memory prediction gain"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorem 7.3.2",
      locator := "Section 7.3, pp. 211-212" }
  ]
  theorems := [
    Cslib.PredictiveCoder.enorm_innovation_le_difference
  ]
  corollaries := [
    Cslib.PredictiveCoder.eLpNorm_sub_condExp_le_difference
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 68117465874d against the page \
    images of the sources. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126339414 \
    It then checked the changed statements and the scope at commit 35302b7f1273. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23376#issuecomment-8126356916"
  scope := "A real Gaussian process with mean zero, which does not have to be stationary, and a \
    coder that starts at time zero, with any measurable predictors and quantizers. The source \
    compares the prediction gains; the theorem compares the prediction errors, which is the same \
    if they are not zero. The error of the best linear prediction uses the whole infinite past, \
    also before the start of the coder. The corollary is the first step of the proof, for any \
    process: the closed-loop error is at least that of the conditional expectation given the \
    earlier inputs of the coder. It needs a finite measure, measurable earlier inputs and an \
    integrable value. A coder without a first time is not included."
