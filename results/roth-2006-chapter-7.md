# Roth (2006), Chapter 7 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 7, *Structure of finite fields*, printed pp. 218–241.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.008).
The chapter PDF used for this audit has SHA-256
`5eb13f0b69aaf6f3e6a4cb09c19be6b6d43194b5d48ca2f2ce98620b3391d57d`.

All twenty numbered results and all sixteen problems have Lean routes below. The
[Lean registry](../CslibFrontierResults/Entries/RothChapterSeven.lean) records the problems. The
[conjugacy classes](../CslibFrontierResults/Entries/FiniteFieldConjugates.lean),
[minimal polynomials](../CslibFrontierResults/Entries/MinpolyRange.lean) and
[primitive polynomials](../CslibFrontierResults/Entries/PrimitivePolynomialCount.lean) have entries
by topic.

Names below are in `Cslib` unless qualified. `OS` abbreviates
`Cslib.FieldTheory.OreStickelberger`. "Tests" is
[FiniteFieldStructure.lean](../CslibFrontierTests/FiniteFieldStructure.lean), which derives the
book's form of a result from the library theorems named in the row. The library uses Mathlib's
`minpoly` for the minimal polynomial and `IsConjRoot` for conjugacy.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
have one item for this chapter, a rewording on p. 240, which this copy already has. The
[later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
correct Problem 7.11(6). Neither list mentions the case `n = 2` of Problem 7.15(2).

## Numbered results

| Item · page | Result | Lean route |
|---|---|---|
| Proposition 7.1 · 218 | Conjugacy is an equivalence relation. | `isConjRoot_iff_exists_pow_card_pow` and `eval₂_pow_card_pow_eq_zero` identify the relation with `IsConjRoot`. Derived in the tests. |
| Proposition 7.2 · 219 | The conjugacy class of an element. | `aroots_eq_map_pow_card_pow`, `injOn_pow_card_pow` and `ncard_isConjRoot`. |
| Proposition 7.3 · 220 | The product over a class has coefficients in the ground field. | `aroots_eq_map_pow_card_pow`. Derived in the tests. |
| Proposition 7.4 · 220 | The minimal polynomial divides every polynomial that vanishes at the element. | Mathlib's `minpoly.dvd`. |
| Proposition 7.5 · 221 | The minimal polynomial is irreducible. | Mathlib's `minpoly.irreducible`. |
| Lemma 7.6 · 221 | The return times of Frobenius. | `pow_card_pow_eq_self_iff`. |
| Proposition 7.7 · 221 | The class size divides the extension degree. | Mathlib's `minpoly.degree_dvd`. |
| Proposition 7.8 · 222 | `x^(q^n) − x` is the product of the distinct minimal polynomials. | `Cslib.Code.rootGenerator_rootSet`. Derived in the tests. |
| Proposition 7.9 · 222 | The minimal polynomials are the monic irreducibles of degree dividing `n`. | `mem_range_minpoly_iff`. |
| Theorem 7.10 · 222 | The factorization of `x^(q^n) − x` over the ground field. | `OS.X_pow_card_pow_sub_X_eq_prod`. |
| Proposition 7.11 · 224–225 | Möbius inversion. | Mathlib's `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`. |
| Theorem 7.12 · 225 | The number of monic irreducible polynomials. | `OS.mul_card_monicIrredOfDeg_eq_sum_moebius`. |
| Theorem 7.13 · 227 | Finite fields of equal size are isomorphic. | Mathlib's `FiniteField.ringEquivOfCardEq`. |
| Proposition 7.14 · 228 | The exponent is the order of every root. | `orderOf_eq_orderOf_root`. |
| Proposition 7.15 · 228 | The degree from the order of an element. | `natDegree_dvd_iff_orderOf_dvd` and `natDegree_minpoly_dvd_iff_orderOf_dvd`. The least exponent is derived in the tests. |
| Proposition 7.16 · 228 | The degree from the exponent of a polynomial. | `natDegree_dvd_iff_orderOf_dvd` at the root of the quotient. Derived in the tests. |
| Proposition 7.17 · 228–229 | Primitive polynomials are the minimal polynomials of primitive elements. | `isPrimitivePolynomial_iff_exists_minpoly_eq`. |
| Theorem 7.18 · 229 | The number of monic primitive polynomials. | `totient_eq_mul_ncard_isPrimitivePolynomial`. |
| Proposition 7.19 · 230 | Simple roots and the splitting field of `x^e − 1`. | `separable_of_coprime_orderOf_root` and `isLeast_finrank_of_isSplittingField`, with `orderOf_root_X_pow_sub_one`. Derived in the tests. |
| Proposition 7.20 · 230 | The factorization of `x^e − 1`. | `Cslib.Code.rootGenerator_rootSet`. Derived in the tests. |

## Worked examples and main text

| Item · page | Lean route |
|---|---|
| Examples 7.1, 7.3, 7.4 · 219, 222, 223 | The tests verify the irreducible factors of `x^8 − x` and `x^16 − x`. The factors for `n = 1, 2` are among them. The assignment of the two cubics to the classes in Example 7.1 has no statement. |
| Example 7.2 · 221 | The minimal polynomial over the reals of a complex number that is not real, in the tests. |
| Example 7.5 and Figure 7.1 · 223–224 | The cosets are those of Table 7.4, and the factors are those of `x^16 − x`. The assignment of the quartics to the classes of the root of `x^4 + x + 1` has no statement. |
| Table 7.1 and Example 7.6 · 225–227 | The counts for degrees 1, 2, 3, 4 and 6 are in the tests. The subfield lattice of Figure 7.2 has no statement. |
| Definition of a primitive polynomial · 228 | `IsPrimitivePolynomial` and `isPrimitivePolynomial_iff_orderOf_eq`. |
| Example 7.7 and Table 7.2 · 228–229 | The tests compute the cyclotomic cosets and the orders. `isConjRoot_pow_iff_modEq` identifies the cosets with the classes. |
| Table 7.3 · 229 | The four counts, in the tests. |
| Cyclotomic cosets · 230 | `isConjRoot_pow_iff_modEq` and `natDegree_minpoly_pow_dvd_iff_modEq`. |
| Examples 7.8, 7.9 and Tables 7.4, 7.5 · 231–232 | The tests compute the cosets of both tables, which `isConjRoot_pow_iff_modEq` identifies with the classes, and prove the factorization of `x^21 − 1`. The splitting degree for `x^21 − 1` is `finrank_splittingField_X_pow_21_sub_one`. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 7.1 · 232 | Covered | `natDegree_minpoly_pow_of_le` and `natDegree_minpoly_pow_card_pow_add_one`. |
| 7.2 · 232 | Covered | Mathlib's `AdjoinRoot.minpoly_root`. |
| 7.3 · 233 | Covered | `minpoly_inv_eq_C_mul_reverse`, whose second part with `ncard_isConjRoot` gives the sizes. |
| 7.4 · 233 | Covered | `pow_card_pow_eq_of_pow_card_eq`, `card_nthRootsFinset_orderOf`, `irreducible_X_pow_orderOf_sub_C` and `X_pow_card_sub_C_mul_X_eq_prod` give parts 2–6. Part 1, that a nonzero root in the ground field forces `a = 1`, is in the tests. That field is then the splitting field. |
| 7.5 · 233–234 | Covered | Parts 1–2 and parts 3–6 are two examples in the tests, for any field with eight elements and any element of order nine. For part 6 they show that the other values are roots of `x^3 + x + 1`, which has no root in the binary field. |
| 7.6 · 234 | Covered | Mathlib's `Field.primitive_element_iff_minpoly_natDegree_eq` and division by the minimal polynomial. Derived in the tests. |
| 7.7 · 234 | Covered | Mathlib's `minpoly.algEquiv_eq`, `AlgHom.ext_of_adjoin_eq_top`, `IsGalois.card_aut_eq_finrank` and `FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`. Assembled in the tests. |
| 7.8 · 234–235 | Covered | `irreducible_geom_sum_rat_iff`. The steps in parts 2–6 have no statement, since Mathlib's `Polynomial.cyclotomic.irreducible_rat` replaces them. |
| 7.9 · 235 | Covered | `forall_isPrimitivePolynomial_iff_prime`. |
| 7.10 · 235–236 | Covered | `three_mul_four_pow_add_one_dvd_iff`, `exists_orderOf_eq_three_mul_iff` and `conjugates_of_orderOf_eq_three_mul`. Part 3 is the statement that such an element exists exactly when `4 m` divides the degree of the field. |
| 7.11 · 236 | Covered, corrected | `mul_trinomial_eq`, `orderOf_two_zmod_three_pow` and `irreducible_trinomial` give parts 1 and 4. The divisibility statements of parts 2 and 3 are steps toward part 4 and are not stated separately. `TrinomialField.orderOf_root` and `ncard_isConjRoot` give parts 5 and 6, in the tests. The class in part 6 has `2 · 3^n` elements, as in the author's errata, and not `2^(2 · 3^n)`. |
| 7.12 · 236–238 | Covered | `LinearRecurringSeq.traceSeq` and its theorems, for `b = α⁻¹`: `aeval_shift_minpoly_traceSeq` (1), `traceSeq_injective` and `range_traceSeq` (2), `shift_iterate_traceSeq` (3), `traceSeq_mul_card_eq_iff` (4), `minimalPeriod_shift_traceSeq` (5), `ncard_phases_traceSeq` (6), `map_mk_traceSeq` (7), `aeval_inv_of_mul_mk_traceSeq` (8), `bijOn_window_traceSeq` and `card_traceSeq_eq` (9). The tests derive the book's form of the recurrence, that the minimal polynomial of `α⁻¹` is the reverse of `σ`, that `α⁻¹` generates the extension, and the coordinates in the powers of `α` in part 8, for `ω` of degree less than `m`. |
| 7.13 · 238 | Covered | A finite check on the coefficients, in the tests. |
| 7.14 · 238–239 | Covered | The tests for 7 and 11 in part 1, and for all three lengths in parts 2–6. In parts 4–5 they compute the cosets. The splitting degree for 17 is `finrank_splittingField_X_pow_17_sub_one`. |
| 7.15 · 239 | Covered, corrected | `prime_of_irreducible_geom_sum` and `irreducible_geom_sum_iff`. For `n = 2` and even `q` the polynomial is `1 + x`, which is irreducible, although `q` is zero modulo 2. |
| 7.16 · 239–240 | Covered | `isSquare_iff_exists_pow_of_orderOf` (1), `isSplittingField_X_pow_sub_one_of_orderOf` (2), `X_pow_sub_one_eq_mul_minpoly_of_orderOf`, `natDegree_minpoly_pow_of_orderOf` and `rootSet_minpoly_pow_of_orderOf` (3), `trace_pow_eq_trace_pow_of_orderOf` and `trace_pow_add_trace_pow_of_orderOf` (4), `trace_pow_eq_ite_of_orderOf` (5). The existence and the choice of `α` are in the tests, with `p = 7` as an example. The closing remarks on the Legendre sequence and its linear complexity have no statement. |

The notes on normal bases and on the automorphisms of cyclotomic extensions of the rational field
(pp. 240–241) are outside this audit.
