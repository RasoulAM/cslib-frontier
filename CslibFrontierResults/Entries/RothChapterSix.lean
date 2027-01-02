/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringFraction
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
import CslibFrontier.Foundations.Data.Code.GRSBinaryErrors
import CslibFrontier.Foundations.Data.Code.GRSErrorErasureEuclid
import CslibFrontier.Foundations.Data.Code.GRSKeySystem
import CslibFrontier.Foundations.Data.Code.GRSResidueDecoding
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomon
import CslibFrontier.Foundations.Data.Code.InfiniteRecurrence
import CslibFrontier.Foundations.Data.Code.PolynomialRecurrence
import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Data.Code.WelchBerlekamp

/-!
# Decoding of Reed–Solomon codes in Roth’s Chapter 6

The key equation, Euclid's algorithm and the Berlekamp–Massey algorithm have entries by topic.
These entries record the problems and the two other views of the key equation.
-/

register_result "roth-grs-syndrome-runs" where
  title := "Runs of zeros in the syndrome of a generalized Reed–Solomon code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.1",
      locator := "Ch. 6, Problems, p. 204" }
  ]
  theorems := [
    Cslib.Code.exists_grs_syndrome_ne_zero,
    Cslib.Code.exists_support_grs_syndrome_eq_zero,
    Cslib.Code.grs_syndrome_of_single]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 204, at commit \
    a2c8185fb16b. Problem 6.1, parts 1–3. Part 1 is the instance w = e * v. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "Over any field. The bound is stated for the word already scaled by the multipliers, \
    which has the same support and weight when they are nonzero. The locators are distinct on \
    the support, and one nonzero locator there is enough. For the sharpness the multipliers and \
    all locators are nonzero on the prescribed support. A window that starts at zero needs no \
    nonzero locator. The syndrome entries are defined for all exponents, so the windows are not \
    limited to the first d - 1 entries. The single-error formula needs none of these conditions \
    and also holds for the zero word."

register_result "roth-binary-error-pair" where
  title := "The locator and evaluator of a binary error under narrow-sense checks"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 6.3(3)–(4) and 6.4",
      locator := "Ch. 6, Problems, p. 205" }
  ]
  theorems := [Cslib.Code.grsErrorPair_binary,
    Cslib.Code.isSquare_grsErrorPair_binary,
    Cslib.Code.grsErrorPair_binary_two]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 205, at commit \
    a2c8185fb16b. Problems 6.3(3)–(4) and 6.4 match. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The narrow-sense code has multipliers equal to the locators. The evaluator is minus \
    the derivative of the locator over any field, so in characteristic two it is the derivative. \
    It is a square over a perfect field of characteristic two, which includes every finite one. \
    For two binary errors the first and third syndrome entries give both polynomials. These \
    entries are written for the error word, and by (6.1) they are those of the received word. \
    The locators need not be powers of a primitive element. In the two-error result they are \
    distinct at the errors."

register_result "roth-binary-syndrome-square" where
  title := "Even power sums of a binary word are squares"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.3(2)",
      locator := "Ch. 6, Problems, p. 205" }
  ]
  theorems := [Cslib.Code.BerlekampMasseyBCHForney.sum_mul_pow_two_mul]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 205, at commit \
    a2c8185fb16b. Exponents k = 1 and k = 2 give both equations of Problem 6.3(2). Six-point \
    record: https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The narrow-sense code has multipliers equal to the locators, so syndrome entry j is \
    the power sum at j + 1. The identity at k = 1 and k = 2 gives the two printed equations. It \
    holds for all k and for any commutative semiring of characteristic two whose symbols satisfy \
    y^2 = y."

register_result "roth-grs-key-system" where
  title := "The key equation as a power series and as a linear system"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Equation (6.13) and the linear system (6.7)",
      locator := "Ch. 6, §§6.3.1–6.3.2, pp. 187–190" }
  ]
  theorems := [Cslib.Code.grsErrorPair_powerSeries,
    Cslib.Code.grs_locator_dvd_iff]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 187–190, at commit \
    a2c8185fb16b. Equation (6.13) as a product, and the last rows of (6.7). Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The infinite syndrome times the locator is the evaluator as a power series, for \
    multipliers that are nonzero at the errors. For a correctable error whose locators are \
    distinct and nonzero, the last d - 1 - floor((d - 1) / 2) rows of (6.7) hold exactly for the \
    multiples of the locator within the degree bound. Gaussian elimination and its cost are not \
    stated."

register_result "roth-euclid-common-multiple" where
  title := "Solutions of small degree are multiples of a row of Euclid’s algorithm"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.10",
      locator := "Ch. 6, Problems, p. 207" }
  ]
  theorems := [Cslib.PolynomialEuclid.exists_mul_approximation]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 207, at commit \
    a2c8185fb16b. Problem 6.10 fails as printed for t = 0 and r = a. The added hypothesis \
    excludes this case. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The hypothesis deg r < deg a is added. It holds whenever t ≠ 0. Without it t = 0 and \
    r = a satisfy the printed conditions, and no row of index at least zero has them as a common \
    multiple. The row index also satisfies the two inequalities of (6.14)."

register_result "roth-grs-error-erasure-euclid" where
  title := "Decoding errors and erasures by Euclid’s algorithm"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.11(1), (3), (6) and (7)",
      locator := "Ch. 6, Problems, pp. 207–208" }
  ]
  theorems := [Cslib.Code.grs_errorErasure_euclid,
    Cslib.Code.grs_modifiedSyndrome_eq_zero_iff,
    Cslib.Code.grs_evaluatorOn_eq_zero_iff]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 207–208, at commit \
    a2c8185fb16b. Problem 6.11, parts 1, 3, 6 and 7. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "Over any field with locators that are distinct on the marked positions. The two zero \
    tests need this only at the errors. A zero locator is allowed, and it contributes the factor \
    one to the locator polynomials, so an error there is not a root. The received word is the \
    codeword plus an error word supported on the erasures and the errors outside them. An erased \
    position may carry any value, where the source fills it with zero. Twice the number of \
    errors plus the number of erasures is at most d - 1. The test on the modified syndrome needs \
    only that the error word has weight at most d - 1, for any set of erasures, and the test on \
    the evaluator needs no bound. The index of part 7 is stopIndex, whose defining inequalities \
    are stopIndex_spec."

register_result "roth-grs-residue-decoding" where
  title := "Decoding generalized Reed–Solomon codes modulo a polynomial"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.12(2)–(5)",
      locator := "Ch. 6, Problems, pp. 208–209" }
  ]
  theorems := [Cslib.Code.degree_grsResidueSyndrome_lt,
    Cslib.Code.isCoprime_grsResidueEvaluator,
    Cslib.Code.degree_grsResidueEvaluator_lt,
    Cslib.Code.grsResidue_key,
    Cslib.Code.grsResidueSyndrome_add,
    Cslib.Code.grsResidue_euclid,
    Cslib.Code.eval_grsResidueEvaluator,
    Cslib.Code.coeff_grsResidueSyndrome_X_pow]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 208–209, at commit \
    a2c8185fb16b. Problem 6.12, parts 2–5, with the degree of the syndrome and its additivity. \
    Part 1 is not claimed. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The polynomial f is nonzero at every locator, and its degree is the number of checks \
    d - 1. The locators are distinct at the errors, and a zero locator is allowed. The key \
    equation is stated for the error word, and grsResidueSyndrome_add carries it to the received \
    word. The evaluation formula is stated as a product, so dividing by the nonzero factors \
    gives the printed error value. The last theorem states part 5 coefficient by coefficient."

register_result "roth-berlekamp-massey-early-stopping" where
  title := "Early stopping of the Berlekamp–Massey algorithm"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.17",
      locator := "Ch. 6, Problems, p. 215" }
  ]
  theorems := [Cslib.Code.grs_earlyStopping]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 215, at commit \
    a2c8185fb16b. The stopping test of Problem 6.17 has the printed floor. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24986#issuecomment-8246736569"
  scope := "The locators are distinct and the multipliers nonzero at the errors, and a zero \
    locator is allowed. The stopping test is the printed one with r = d - 1 checks. The current \
    pair is the true pair at every index where the test holds, in particular at the first. The \
    test holds after the last step at the latest."

register_result "roth-periodic-fractions" where
  title := "Periodic sequences as fractions of polynomials"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 6.8(2), 6.9(2) and 6.16(3)–(4)",
      locator := "Ch. 6, Problems, pp. 206 and 215" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.periodic_iff_X_pow_sub_one_mul,
    Cslib.LinearRecurringSeq.periodic_iff_of_mul_eq,
    Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf_of_mul_eq,
    Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_of_mul_eq,
    Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_degree_lt]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 206 and 215, at \
    commit 728d414a823d. Problems 6.8(2), 6.9(2) as the case r = 1, and 6.16(3)–(4). Six-point \
    record: https://github.com/cslib-community/cslib-frontier/pull/24996#issuecomment-8247926425"
  scope := "A fraction is stated as a product, denominator times power series equals numerator. \
    The period is the minimal period under the shift, and it is zero when the sequence is not \
    periodic. The exponent of t is the order of X modulo t, with zero for an infinite exponent. \
    The first theorem holds over any ring, the second over any domain and the others over any \
    field. The criterion over a finite field does not need a reduced fraction. Problem 6.9(2) is \
    the case r = 1. The least e in Problem 6.8(2) is the minimal period, since the equivalence \
    holds for each e."

register_result "roth-recurrence-fractions" where
  title := "Solutions of a linear recurrence as fractions of polynomials"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.14",
      locator := "Ch. 6, Problems, p. 214" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.recurrence_iff_mul_eq,
    Cslib.LinearRecurringSeq.card_recurrence]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), p. 214, at commit \
    728d414a823d. Problem 6.14, parts 1–3. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24996#issuecomment-8247926425"
  scope := "The coefficient ring is any ring for the fractions and any commutative ring for the \
    count. The degree of the connection polynomial may be less than L, and L may be zero. The \
    count is a natural number cardinality, so it is zero for an infinite ring and positive L. \
    The printed recurrence has a stray = 0, which is omitted."

register_result "roth-reduced-recurrence" where
  title := "The reduced recurrence of an infinite sequence"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 6.14(1) and 6.16(1)",
      locator := "Ch. 6, Problems, p. 214" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.forall_isRecurrence_trunc_iff,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.existsUnique_isCoprime_isRecurrence]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 197 and 214, at \
    commit 728d414a823d. The closing remark of Problem 6.14(1) with its converse, and Problem \
    6.16(1). Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24996#issuecomment-8247926425"
  scope := "An N-recurrence of a power series is an N-recurrence of its truncation below degree \
    N. The first theorem says that a pair is one for every N exactly when it is normalized and \
    the power series is its fraction. This is the remark in Problem 6.14(1) with its converse. \
    For the reduced pair the denominator only has to be nonzero. The printed condition that it \
    is coprime to x is not needed, since the fraction is a power series."

register_result "roth-coprime-recurrence-minimal" where
  title := "A coprime recurrence of small order is minimal"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.16(2)",
      locator := "Ch. 6, Problems, p. 215" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.IsRecurrence.isMinimal]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 197 and 215, at \
    commit 728d414a823d. Problem 6.16(2). The printed bound is a special case. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/24996#issuecomment-8247926425"
  scope := "The theorem is stated for a polynomial b and one prefix length n. The printed \
    statement takes for b the truncation of the power series and for the pair its reduced \
    recurrence. The printed bound n ≥ 2 ord is a special case, since n + 1 ≥ 2 ord is enough."

register_result "roth-welch-berlekamp" where
  title := "The Welch–Berlekamp equations with re-encoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 6.13, parts 1 and 5–14",
      locator := "Ch. 6, Problems, pp. 210–214" }
  ]
  theorems := [
    Cslib.Code.WelchBerlekamp.parityCheckCode_neg_nodalWeight,
    Cslib.Code.WelchBerlekamp.IsFeasible.eval_mul_add_eq_zero,
    Cslib.Code.WelchBerlekamp.IsFeasible.mul_nodal_compl_eq,
    Cslib.Code.WelchBerlekamp.IsFeasible.nodal_dvd,
    Cslib.Code.WelchBerlekamp.exists_isFeasible,
    Cslib.Code.WelchBerlekamp.exists_isFeasible_nodal,
    Cslib.Code.WelchBerlekamp.IsFeasible.degree_lt_degree,
    Cslib.Code.WelchBerlekamp.minimal_feasible_iff,
    Cslib.Code.WelchBerlekamp.IsFeasible.nodal_dvd_mul_sub,
    Cslib.Code.WelchBerlekamp.isFeasible_row,
    Cslib.Code.WelchBerlekamp.IsFeasible.exists_eq_mul_row,
    Cslib.Code.WelchBerlekamp.exists_eq_C_mul_row,
    Cslib.Code.WelchBerlekamp.dvd_and_dvd_iff_dvd_nodal,
    Cslib.Code.WelchBerlekamp.error_eq_of_notMem,
    Cslib.Code.WelchBerlekamp.error_eq_of_mem]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 6 (DOI \
    10.1017/CBO9780511808968.007; PDF SHA-256 \
    f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e), pp. 210–214, at commit \
    e6ee6db2b2e4. All fifteen theorems, the scope and the degree bounds for odd and even d \
    match. The scope sentence on the degree of B was added afterwards at its suggestion. \
    Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25025#issuecomment-8250613520"
  scope := "The check positions are any set s of n - k positions, and the book takes the first d \
    - 1. The word z of the equations is the received word minus the re-encoded word. The \
    re-encoded polynomial and B are any polynomials with the interpolation property of the \
    source. The sent and the re-encoded polynomial have degree less than k in the source, and \
    here only their difference needs to. B has degree less than n - k, as in the source. Part 1 \
    is stated for positions 1 to n. The degree bounds are the printed ones, written with natural \
    numbers. Part 5 and the feasibility of the row in part 11 hold for every word z. In parts 7 \
    to 9 and in the rest of part 11 the number of errors is at most half of n - k. The locator \
    pair of part 9 is feasible whenever twice the number of errors is at most n - k + 1. Part 12 \
    is stated by the common divisors. The error values are stated for the pair of part 9. Parts \
    2 to 4 are not registered. Parts 2 and 4 follow from the definition of the re-encoded word, \
    and part 3 is unique decoding applied to translated words."
