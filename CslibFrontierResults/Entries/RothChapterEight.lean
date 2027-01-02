/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHPrimitiveDimension
import CslibFrontier.Foundations.Data.Code.CyclicDefiningSet
import CslibFrontier.Foundations.Data.Code.CyclicGolay
import CslibFrontier.Foundations.Data.Code.CyclicHamming
import CslibFrontier.Foundations.Data.Code.CyclicMDSLength
import CslibFrontier.Foundations.Data.Code.CyclicPrimePowerLength
import CslibFrontier.Foundations.Data.Code.CyclicReedMuller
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

register_result "roth-cyclic-root-exponents" where
  title := "Dimension, number and reversal of cyclic codes from their root exponents"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "§8.3, roots of a cyclic code (used for Problems 8.7, 8.10 and 8.16)",
      locator := "Ch. 8, §§8.3–8.4, pp. 248–251, Prop. 8.7, p. 253, and Problems, pp. 258–263" }
  ]
  theorems := [
    Cslib.Code.finrank_cyclicCodeOfGen_rootGenerator,
    Cslib.Code.ncard_isCyclicSubmodule_finrank_eq,
    Cslib.Code.comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff]
  corollaries := [
    Cslib.Code.finrank_bchCode_eq_sub_card_cosetClosure,
    Cslib.Code.cyclicCodeOfGen_rootGenerator_eq_iff,
    Cslib.Code.cyclicCodeOfGen_rootGenerator_inf,
    Cslib.Code.le_minDist_cyclicCodeOfGen_rootGenerator]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 247–264, \
    at commit fa36792f1f68. Compared the three theorems with §8.3, Proposition 8.7 and \
    Problems 8.7, 8.10 and 8.16, and recomputed the closures, dimensions and counts. \
    Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25468#issuecomment-8272411912"
  scope := "The book poses these problems for particular lengths and fields. The theorems \
    give a method for every finite field with q elements. The element α has order n in an \
    extension of the field, so a positive n is coprime to q. A code is given by exponents s \
    of prescribed roots α ^ s, and the closure consists of the residues of s q ^ i modulo n. \
    The dimension is n minus the size of the closure. An arithmetic progression in the \
    closure whose step is coprime to n gives the BCH bound; the book has step 1 in \
    Proposition 8.7. The count assumes that q is coprime to n and takes one exponent from \
    each cyclotomic coset; the cyclic codes of dimension k correspond to the sets of these \
    exponents whose cosets have n − k elements together. Reversal replaces each exponent s \
    by n − s. The numerical answers of Problems 8.7, 8.10 and 8.16 are checked in \
    CslibFrontierTests, and are not part of the registered statements."

register_result "roth-primitive-bch-dimension" where
  title := "The dimension of primitive BCH codes with small designed distance"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.12",
      locator := "Ch. 8, Problems, p. 260" }
  ]
  theorems := [
    Cslib.Code.finrank_bchCode_primitive_narrow,
    Cslib.Code.finrank_bchCode_primitive_normalized]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 247–264, \
    at commit fa36792f1f68. Compared both parts with Problem 8.12, recomputed the dimensions \
    for small q and m, and confirmed that the printed formula of part 2 fails at designed \
    distance 1. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25468#issuecomment-8272411912"
  scope := "The field has q elements, the length is q ^ m − 1 and α has order q ^ m − 1 in \
    an extension. Part 1 also admits m = 0, where both sides are 0. It has the designed \
    distance D = s + 1 and part 2 has D = s + 2, where s ≤ q ^ ⌈m/2⌉. Part 2 also assumes s \
    < q ^ m − 1, which follows from D ≤ n. The statements add the redundancy to the \
    dimension instead of subtracting, and write ⌈(q − 1)s/q⌉ as s − ⌊s/q⌋. Part 2 does not \
    include D = 1, for which the book's formula fails: the code then has no prescribed roots \
    and its redundancy is 0, not 1."

register_result "roth-shortened-reed-muller-cyclic" where
  title := "Shortened Reed–Muller codes are cyclic"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.13",
      locator := "Ch. 8, Problems, pp. 260–262" }
  ]
  theorems := [
    Cslib.Code.shortenLinear_reedMuller_eq_cyclicCodeOfGen,
    Cslib.Code.exists_isCyclicSubmodule_shortenLinear_reedMuller]
  corollaries := [
    Cslib.Code.apply_sum_smul_pow_mem_reedMuller,
    Cslib.Code.cosetClosure_filter_sum_digits,
    Cslib.Code.shortenLinear_reedMuller_le_bchCode,
    Cslib.Code.comp_mem_bchCode_of_mem_reedMuller]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 250–251 \
    and 260–262, at commit 2d4d218540c8. Compared every part of Problem 8.13 with the \
    statements and checked them by brute force for fields with 2, 3 and 4 elements and small \
    m, also inside larger extension fields, and the closure for q up to 7. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25477#issuecomment-8274167086"
  scope := "The book takes the binary field and the basis of powers of one element. Here \
    the field has q elements, the binary weight of an exponent becomes the sum of its base-q \
    digits, and any family b of m elements of any extension field takes the place of the \
    basis. The nonzero points p of F^m are listed so that the sums of the p_k b_k are the \
    powers of an element α of order q^m − 1. For d < m(q − 1) the code of degree m(q − 1) − \
    d − 1, shortened at zero, is the cyclic code whose roots are the α^s with digit sum at \
    most d. That set of exponents is closed, for every natural number q, so these are all \
    the roots. One order of the nonzero points makes the shortened codes of all degrees \
    cyclic. Codes are spaces of evaluation tables of polynomials of bounded total degree, \
    where the book uses a generator matrix of monomials. The shortened code lies in the BCH \
    code with first root 1 and designed distance D = (v + 1)q^u, where u(q − 1) + v = d + 1. \
    The full code lies in the narrow-sense BCH code of designed distance D − 1, extended by \
    a parity symbol. These two containments need only α ≠ 0. For q = 2 and d = r one can \
    take D = 2^(r+1); the book has 2^r. The binary form of each part is in \
    CslibFrontierTests."

register_result "roth-cyclic-mds-length-q-add-one" where
  title := "Cyclic MDS codes of length q + 1"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.15(3)–(4)",
      locator := "Ch. 8, Problems, p. 262" }
  ]
  theorems := [
    Cslib.Code.exists_isCyclicSubmodule_isMDSCode_card_add_one,
    Cslib.Code.finrank_bchCode_card_add_one,
    Cslib.Code.isMDSCode_bchCode_card_add_one]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 247–264, \
    at commit fa36792f1f68. Compared the statements with Problem 8.15(3)–(4) and recomputed \
    the root exponents for q up to 16. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25468#issuecomment-8272411912"
  scope := "For a field with q elements and k ≤ q + 1 there is a cyclic MDS code of length q \
    + 1 and dimension k if q is even or k is odd. The dimension 0 is included for even q; \
    the book starts at k = 1. The codes are BCH codes whose s root exponents b, …, b + s − 1 \
    satisfy 2b + s ≡ 1 modulo q + 1, which makes the run symmetric under negation. MDS means \
    that every nonzero codeword has weight at least n − k + 1. Parts 1 and 2 on the \
    splitting field and the minimal polynomials are checked in CslibFrontierTests."

register_result "roth-cyclic-golay-codes" where
  title := "The binary and ternary Golay codes as cyclic codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Examples 8.12 and 8.13",
      locator := "Ch. 8, §8.5, pp. 255–256" }
  ]
  theorems := [
    Cslib.Code.finrank_and_minDist_binaryGolay_cyclic,
    Cslib.Code.finrank_and_minDist_ternaryGolay_cyclic]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 253–256, \
    at commit 91384e9b9117. Compared both statements with Examples 8.12 and 8.13 and checked \
    the parameters by enumerating all codewords. Corrected the section number. Six-point \
    record: https://github.com/cslib-community/cslib-frontier/pull/25508#issuecomment-8275737791"
  scope := "The binary code of length 23 has the root α of order 23, and the ternary code of \
    length 11 has the root α of order 11, in any extension field. They have the parameters \
    [23, 12, 7] and [11, 6, 5] and attain the sphere-packing bound with radius 3 and 2. Since \
    α⁻¹ has the same order, the statements also cover the code with the root α⁻¹. The book \
    states the distances without a proof and compares them with the BCH bounds 5 and 4. The \
    proof here compares a codeword with its cyclic shifts. That restricts its weight modulo \
    4 or 3. The theorems do not identify these codes with the other constructions of the Golay \
    codes in the library."

register_result "roth-cyclic-hamming-converse" where
  title := "Which cyclic codes with the length and dimension of a Hamming code correct one error"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 8.19",
      locator := "Ch. 8, Problems, p. 264" }
  ]
  theorems := [Cslib.Code.three_le_minDist_cyclicCodeOfGen_iff]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 8 (DOI \
    10.1017/CBO9780511808968.009; PDF SHA-256 \
    c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751), printed pp. 247–264, \
    at commit fa36792f1f68. Compared the equivalence with Problem 8.19 and checked it by \
    brute force for small q and n, with equality and with strict inequality in the length \
    condition. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25468#issuecomment-8272411912"
  scope := "The generator g is a divisor of Xⁿ − 1 of degree m over the field with q \
    elements, and q ^ m ≤ n(q − 1) + 1; the book has equality. It need not be monic. The \
    minimum distance is at least three iff the exponent of g is n, g is irreducible, and n \
    is coprime to q − 1. The exponent is the order of the root of g in F[X]/(g). The book \
    assumes m > 1 and asks for the forward direction; its Examples 8.4 and 8.9 give the \
    other one. If the inequality is strict or m = 0, both sides are false. For n = 1 and m = \
    1 the code is zero, and its minimum distance is infinite by convention. The proof of \
    irreducibility does not follow the book's steps 1–6, whose arithmetic is in \
    CslibFrontierTests. It counts the products of nonzero constants and powers of X modulo \
    g."
