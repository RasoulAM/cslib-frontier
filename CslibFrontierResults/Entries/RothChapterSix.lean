/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
import CslibFrontier.Foundations.Data.Code.GRSBinaryErrors
import CslibFrontier.Foundations.Data.Code.GRSErrorErasureEuclid
import CslibFrontier.Foundations.Data.Code.GRSKeySystem
import CslibFrontier.Foundations.Data.Code.GRSResidueDecoding
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomon
import CslibFrontier.Foundations.Data.Code.WeightedChecks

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
