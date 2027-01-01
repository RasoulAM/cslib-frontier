/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CyclicPrimePowerLength
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomonDual
import CslibFrontier.Foundations.Data.Code.CyclicWindows

/-!
# Cyclic codes in Roth’s Chapter 8

The generator and check polynomials, the BCH bound and the dimension of BCH codes have entries by
topic. These entries record the problems.
-/

register_result "roth-cyclic-windows" where
  title := "Consecutive columns, systematic form, and generators of intersections, sums and \
    multiples of cyclic codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 8.2 and 8.3",
      locator := "Ch. 8, Problems, p. 256" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.linearIndependent_window,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.exists_map_eq_range_fromCols_one,
    Cslib.Code.cyclicCodeOfGen_inf,
    Cslib.Code.cyclicCodeOfGen_sup,
    Cslib.Code.mem_cyclicCodeOfGen_gcd_mul_iff]
  corollaries := [
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.eq_zero_of_window]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed p. 256, at \
    commit 881b2d8534ac. Compared the cyclic shift, the generator polynomials, the wrapped \
    windows, the order of the columns in the systematic matrix and the three parts of \
    Problem 8.3. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25354#issuecomment-8269176015"
  scope := "The code is over any field. In Problem 8.2 the k columns are consecutive modulo the \
    length, so a window that wraps around the end is included. The systematic generator matrix \
    has the identity in the first k columns. In Problem 8.3 the generators are the least common \
    multiple, the greatest common divisor, and the greatest common divisor of g₁ g₂ and Xⁿ − 1. \
    They are determined up to a unit, and the book's generator polynomial is the monic \
    associate. Each of them divides Xⁿ − 1, so the three sets are cyclic codes by \
    isCyclicSubmodule_cyclicCodeOfGen. The intersection formula holds for all polynomials. The \
    sum assumes that both generators divide Xⁿ − 1, and part 3 assumes this for g₁ only. Part 3 \
    states membership of a word c as the existence of a codeword c₁ of the first code with c ≡ \
    g₂ c₁ modulo Xⁿ − 1."

register_result "roth-reed-solomon-dual-generator" where
  title := "Generator coefficients and duals of cyclic Reed–Solomon codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.5",
      locator := "Ch. 8, Problems, p. 257" }
  ]
  theorems := [
    Cslib.Code.coeff_prod_X_sub_C_pow_ne_zero,
    Cslib.Code.orthogonal_bchCode_self]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed p. 257, at \
    commit 881b2d8534ac. Compared the order of α, the range of coefficients, the roots of \
    the dual code and the exponents modulo n. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25354#issuecomment-8269176015"
  scope := "The element α has multiplicative order n in any field, which need not be finite. \
    The starting exponent b is a natural number, and every integer exponent has such a \
    representative modulo n. Part 1 is for a generator with r roots, where r < n, and states that \
    the coefficients of 1, X, …, X ^ r are nonzero. In part 2 the designed distance is δ, the \
    dimension is k = n − (δ − 1), and the exponent 1 − b is any natural number b' with \
    b + b' ≡ 1 modulo n. The dual has the k roots with exponents b', …, b' + k − 1. Its \
    parameters [n, d − 1, k + 1] and the product form of its generator follow from the theorems \
    on BCH codes. The case without roots, which the book excludes, is included."

register_result "roth-cyclic-prime-power-length" where
  title := "Cyclic codes whose length is a power of the characteristic, and which of them are MDS"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.6",
      locator := "Ch. 8, Problems, pp. 257–258" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.eq_cyclicCodeOfGen_X_sub_one,
    Cslib.Code.X_sub_one_pow_dvd_sum_pow,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.eq_reedSolomon,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.isMDSCode_iff_finrank]
  corollaries := [Cslib.Code.eq_X_sub_one_pow_of_dvd]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 257–258, \
    at commit 881b2d8534ac. Compared the length and the characteristic, the convention for \
    the power 0 ^ 0, the generator matrix of part 3 and the dimensions in part 4. Six-point \
    record: \
    https://github.com/cslib-community/cslib-frontier/pull/25354#issuecomment-8269176015"
  scope := "The book takes the length q over the field with q elements. Here the field is any \
    field of characteristic p and the length is any power p ^ m. Part 2 holds for every natural \
    number i, with the exponent p ^ m − 1 − i cut off at zero. In part 3 the length is p, and the \
    code consists of the values at 0, 1, …, p − 1 of the polynomials of degree less than the \
    dimension, which are the combinations of the rows of the book's matrix. Part 4 assumes \
    m ≥ 2. The dimension is then at most 1 or at least n − 1. The book's list omits the zero \
    code, which satisfies the definition of MDS used here because it has no nonzero codeword."
