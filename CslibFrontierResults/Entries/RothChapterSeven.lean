/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusBinomial
import CslibFrontier.Foundations.FieldTheory.Finite.GeomSumIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.InverseConjugates
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitiveElementPowers

/-!
# Structure of finite fields in Roth’s Chapter 7

Conjugacy classes, orders of roots, cyclotomic cosets and the counts of irreducible and primitive
polynomials have entries by topic. These entries record the problems.
-/

register_result "roth-primitive-element-powers" where
  title := "Degrees of small powers of a primitive element, and when irreducible binary \
    polynomials are primitive"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 7.1 and 7.9",
      locator := "Ch. 7, Problems, pp. 232 and 235" }
  ]
  theorems := [
    Cslib.natDegree_minpoly_pow_of_le,
    Cslib.natDegree_minpoly_pow_card_pow_add_one,
    Cslib.forall_isPrimitivePolynomial_iff_prime]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 7 (DOI \
    10.1017/CBO9780511808968.008; PDF SHA-256 \
    5eb13f0b69aaf6f3e6a4cb09c19be6b6d43194b5d48ca2f2ce98620b3391d57d), pp. 228, 232 and 235, at \
    commit 8e3676990d7a. Compared both parts of Problem 7.1, with the rounded-up exponent of the \
    bound, and Problem 7.9, including m = 1. Opened IsPrimitivePolynomial. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25214#issuecomment-8264405749"
  scope := "The element α has order q ^ n - 1 in any domain over the field with q \
    elements. A primitive element of the field with q ^ n elements is an example. The bound \
    s ≤ q ^ ⌈n / 2⌉ is stated as s ≤ q ^ ((n + 1) / 2). The answer to Problem 7.1(2) is that \
    the degree is half of n. Problem 7.9 includes m = 1, where X is irreducible and not \
    primitive."

register_result "roth-inverse-conjugates" where
  title := "Elements conjugate to their inverses, and elements of order 3(4^m + 1)"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 7.10",
      locator := "Ch. 7, Problems, pp. 235–236" }
  ]
  theorems := [
    Cslib.three_mul_four_pow_add_one_dvd_iff,
    Cslib.exists_orderOf_eq_three_mul_iff,
    Cslib.isConjRoot_inv_iff,
    Cslib.conjugates_of_orderOf_eq_three_mul]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 7 (DOI \
    10.1017/CBO9780511808968.008; PDF SHA-256 \
    5eb13f0b69aaf6f3e6a4cb09c19be6b6d43194b5d48ca2f2ce98620b3391d57d), pp. 235–236, at commit \
    8e3676990d7a. Compared parts 1–9 of Problem 7.10 and the hint to part 9, including m = 0. \
    Opened IsConjRoot. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25214#issuecomment-8264405749"
  scope := "Parts 1 and 2 are one divisibility criterion, which gives the least exponent 4 \
    m. Part 3 says which finite extensions contain such an element, so the smallest one has \
    2 ^ (4 m) elements. The criterion for an element to be conjugate to its inverse is the \
    step in the hint to part 9. Parts 4–9 are the conjunction in the last theorem: both α \
    and α³ have conjugacy classes of size 4 m, given as degrees of minimal polynomials, α³ \
    has order 4 ^ m + 1, α and α³ are not conjugate, α³ is conjugate to its inverse, and α \
    is not. The field with two elements is any field with that many elements."

register_result "roth-frobenius-binomial" where
  title := "The factorization of X^q - a X over the field with q elements"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 7.4(2)–(6)",
      locator := "Ch. 7, Problems, p. 233" }
  ]
  theorems := [
    Cslib.pow_card_pow_eq_of_pow_card_eq,
    Cslib.card_nthRootsFinset_orderOf,
    Cslib.irreducible_X_pow_orderOf_sub_C,
    Cslib.X_pow_card_sub_C_mul_X_eq_prod]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 7 (DOI \
    10.1017/CBO9780511808968.008; PDF SHA-256 \
    5eb13f0b69aaf6f3e6a4cb09c19be6b6d43194b5d48ca2f2ce98620b3391d57d), p. 233, at commit \
    8e3676990d7a. Compared parts 2–6 of Problem 7.4, including a = 0 and n = 1. Opened nthRoots \
    and nthRootsFinset. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25214#issuecomment-8264405749"
  scope := "For a nonzero element a of order n, the irreducible factors are X and the (q - \
    1) / n binomials X ^ n - b with b ^ ((q - 1) / n) = a. This gives the degrees and their \
    multiplicities in part 3, and the divisibility in part 5. For n = 1 all factors are \
    linear. Part 2 is stated for an element of any algebra on which Frobenius \
    acts as multiplication by a. Part 1 has no separate statement: a nonzero root x in the \
    ground field has x ^ q = x, which forces a = 1, and the ground field is then the \
    splitting field."

register_result "roth-geometric-sum-irreducible" where
  title := "Irreducibility of 1 + X + ⋯ + X^(n-1) over the rational field and over finite \
    fields"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 7.8 and 7.15",
      locator := "Ch. 7, Problems, pp. 234–235 and 239" }
  ]
  theorems := [
    Cslib.prime_of_irreducible_geom_sum,
    Cslib.irreducible_geom_sum_rat_iff,
    Cslib.irreducible_geom_sum_iff]
  review := .agentReviewed
  reviewNote := "Six-point source check on 2026-12-31 by a separate Claude Fable 5.2 agent \
    session, not the author (0 human reviews). Read Roth (2006), chapter 7 (DOI \
    10.1017/CBO9780511808968.008; PDF SHA-256 \
    5eb13f0b69aaf6f3e6a4cb09c19be6b6d43194b5d48ca2f2ce98620b3391d57d), pp. 234–235 and 239, at \
    commit 8e3676990d7a. Compared Problems 7.8 and 7.15 and confirmed that the printed Problem \
    7.15(2) fails for n = 2 and even q. Neither of the author's lists of corrections mentions \
    this. Six-point record: \
    https://github.com/cslib-community/cslib-frontier/pull/25214#issuecomment-8264405749"
  scope := "For a length that is not prime the polynomial is not irreducible over any \
    semiring. Lengths 0 and 1 give the polynomials 0 and 1. The rational criterion uses \
    Mathlib's irreducibility of cyclotomic polynomials in place of the steps in Problem \
    7.8(2)–(6), which are not stated. Problem 7.15(2) is corrected: for n = 2 the polynomial \
    1 + X is irreducible over every field, while an even q is zero modulo 2 and does not \
    generate the units, so n = 2 is a separate case. For n equal to an odd characteristic \
    the order is zero and the polynomial is reducible, as the book says."
