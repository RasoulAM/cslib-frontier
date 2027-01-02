# Roth (2006), Chapter 8 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 8, *Cyclic codes*, printed pp. 242–265.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.009).
The chapter PDF used for this audit has SHA-256
`c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751`.

All seven numbered results have Lean routes below, and so do all problems and worked examples. The
[Lean registry](../CslibFrontierResults/Entries/RothChapterEight.lean) records Problems 8.2, 8.3, 8.5,
8.6, 8.12, 8.13, 8.15 and 8.19, Examples 8.12 and 8.13, and the method behind Problems 8.7, 8.10 and
8.16. The
[generator and check polynomials](../CslibFrontierResults/Entries/CyclicCodes.lean), the
[BCH bound](../CslibFrontierResults/Entries/BCHBound.lean) and
[BCH codes](../CslibFrontierResults/Entries/BCHResults.lean) have entries by topic. Problem 8.4 has an
entry for [burst errors](../CslibFrontierResults/Entries/BurstLimit.lean).

Names below are in `Cslib.Code` unless qualified. `BMF` abbreviates
`Cslib.Code.BerlekampMasseyBCHForney`. "Tests" are
[CyclicCodes.lean](../CslibFrontierTests/CyclicCodes.lean) for §8.2 and Examples 8.1 and 8.5, and
[CyclicCodeRoots.lean](../CslibFrontierTests/CyclicCodeRoots.lean) for the rest. They derive the
book's form of a result from the library theorems.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
have no item for this chapter. The remarks on Problems 8.12, 8.13 and 8.17 below are not in them.

## Numbered results

| Item · page | Result | Lean route |
|---|---|---|
| Proposition 8.1 · 244 | The generator polynomial. | `BMF.IsCyclicSubmodule.existsUnique_monic_of_ne_bot`. |
| Proposition 8.2 · 246 | The generator divides `x^n − 1`. | `BMF.IsCyclicSubmodule.dvd_X_pow_sub_one`. |
| Proposition 8.3 · 246 | The parity-check matrix from the check polynomial. | `parityCheckCode_cyclicParityCheck` and `rank_cyclicParityCheck`. |
| Corollary 8.4 · 247 | The generator of the dual code. | `BMF.orthogonal_cyclicCodeOfGen_eq_reciprocal`. |
| Proposition 8.5 · 247 | `a` divides `x^ℓ − 1` iff its exponent divides `ℓ`. | `Cslib.dvd_X_pow_sub_one_iff_orderOf_root_dvd`, with the exponent as the order of the root of `a`. |
| Proposition 8.6 · 248 | Simple roots and the splitting field. | `Cslib.separable_of_coprime_orderOf_root` and `Cslib.isLeast_finrank_of_isSplittingField`. |
| Proposition 8.7 · 253 | The BCH bound. | `BMF.le_minDist_cyclicCodeOfGen`, for any step coprime to the length. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Definition and equation (8.1) · 242–243 | `BMF.IsCyclicSubmodule`, `BMF.wordToPolyF_cyclicShiftWord` and `BMF.IsCyclicSubmodule.polyToWordF_mul_mem`. |
| Example 8.1 · 243 | The parity code and the repetition code, in the tests. |
| Examples 8.2, 8.3 · 243–244 | `isCyclicSubmodule_bchCode`, for a code over the field itself or a subfield. |
| Example 8.4 · 244 | `three_le_minDist_cyclicCodeOfGen_minpoly_iff` and `cyclicHamming_parameters`. |
| Equations (8.2), (8.3) · 245 | `BMF.range_vecMulLinear_cyclicGeneratorMatrix` and `BMF.rank_cyclicGeneratorMatrix`. |
| Example 8.5 · 247 | The tests prove the factorization of `x^7 − 1` and the entries of the parity-check matrix. |
| Parity-check matrix from the roots · 249 | `parityCheckCode_rootParityCheck` and `rank_rootParityCheck`. |
| Example 8.6 · 249–250 | `finrank_cyclicCodeOfGen_rootGenerator`. The tests compute the roots and the dimension. |
| BCH codes, equations (8.5)–(8.7) · 250–251 | `mem_bchCode_iff`, `card_excessRoots`, `redundancy_bchCode_le`, `redundancy_bchCode_binary_narrow` and `redundancy_bchCode_binary_normalized`. |
| Example 8.7 · 252–253 | The tests prove the dimension 5 and the minimum distance 7, with the Griesmer bound for the upper bound. |
| Examples 8.8, 8.9 · 253–254 | `cyclicHamming_parameters`, whose binary case is Example 8.8. |
| Example 8.10 · 254 | `binary_reciprocal_parameters`. |
| Example 8.11 · 255 | The tests prove the dimension 2 and the minimum distance 6. |
| Examples 8.12, 8.13 · 255–256 | `finrank_and_minDist_binaryGolay_cyclic` and `finrank_and_minDist_ternaryGolay_cyclic`: the parameters [23, 12, 7] and [11, 6, 5], and that both codes are perfect. The tests have the root exponents and the codes with the root `α⁻¹`. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 8.1 · 256 | Covered | `BMF.isCyclicSubmodule_cyclicCodeOfGen` and `BMF.range_vecMulLinear_cyclicGeneratorMatrix`. The generator polynomial is the monic associate, in the tests. |
| 8.2 · 256 | Covered | `BMF.IsCyclicSubmodule.linearIndependent_window` and `BMF.IsCyclicSubmodule.exists_map_eq_range_fromCols_one`. |
| 8.3 · 256 | Covered | `cyclicCodeOfGen_inf`, `cyclicCodeOfGen_sup` and `mem_cyclicCodeOfGen_gcd_mul_iff`. |
| 8.4 · 257 | Covered | `BMF.IsCyclicSubmodule.detects_bursts_iff` and `BMF.IsCyclicSubmodule.recovers_burst_erasures_iff`. Both limits are `n − k`. |
| 8.5 · 257 | Covered | `coeff_prod_X_sub_C_pow_ne_zero` and `orthogonal_bchCode_self`. The tests use the integer exponents of the book. |
| 8.6 · 257–258 | Covered | `BMF.IsCyclicSubmodule.eq_cyclicCodeOfGen_X_sub_one` (1), `X_sub_one_pow_dvd_sum_pow` (2), `BMF.IsCyclicSubmodule.eq_reedSolomon` (3) and `BMF.IsCyclicSubmodule.isMDSCode_iff_finrank` (4). The tests take the length `q` over the field with `q` elements. |
| 8.7 · 258 | Covered | `ncard_isCyclicSubmodule_finrank_eq`. The tests prove that pairs exist for the redundancies 0, 1, 8 and 9, and that there are six pairs for 9. They also have the splitting field, the conjugates of `α`, and the factors of `x^17 − 1`, of degrees 1, 8 and 8. |
| 8.8 · 258 | Covered | The tests, from `BMF.IsCyclicSubmodule.exists_eq_cyclicCodeOfGen_rootGenerator` and `three_le_minDist_cyclicCodeOfGen_iff`. The roots have order 17 or 85, and both occur, or 5 for two quadratic factors. Distance 3 forces order 85 and the field with 256 elements. |
| 8.9 · 258–259 | Covered | The tests. They give the parents by their roots, without writing the parity-check matrices. The parents with the roots `1, …, 4`, `1, 2, 3` and `2, 3, 4` give the code, so part 3 has no unique solution. The largest dimension is `n − 2` for `m ≥ 3`. |
| 8.10 · 259 | Covered | `comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff` and `cyclicCodeOfGen_rootGenerator_inf`. The tests prove the reversed generator, the lower bound for the intersection, the dimension 2 with the check polynomial `x^2 + x + 1` for `m = 4`, and the dimension 10 for `m = 5`. |
| 8.11 · 259–260 | Covered | The tests. The conjugacy class of `α` has 4 elements, the splitting field has degree 4, and `x^17 − 1` has one factor of degree 1 and four of degree 4. The largest dimension is 9, with the exponents 2, 6–11 and 15, and the largest Reed–Solomon dimension is 15, with the exponents 7, 8 or 9, 10 for the given `α`. With another element of order 17 the two exponents are any one of 2, 8, 9, 15 and any one of 6, 7, 10, 11. |
| 8.12 · 260 | Covered | `finrank_bchCode_primitive_narrow` (1) and `finrank_bchCode_primitive_normalized` (2). Part 2 needs `D ≥ 2`: for `D = 1` the code has no prescribed roots and its redundancy is 0, but the formula gives 1. |
| 8.13 · 260–262 | Covered | `shortenLinear_reedMuller_eq_cyclicCodeOfGen` for any finite field, with the root set closed by `cosetClosure_filter_sum_digits`. Parts 1–3 are `apply_sum_smul_pow_mem_reedMuller`. Part 6 is `shortenLinear_reedMuller_le_bchCode` and `comp_mem_bchCode_of_mem_reedMuller`, with designed distance `2 ^ (r + 1)` where the book has `2 ^ r`. The tests have the binary form of each part. The theorem has `r < m`; for `r = m`, which part 4 admits, every power of `α` is a root and the code is zero. Part 5 needs `r < m`, since for `r = m` the rank in its hint exceeds the number of columns. |
| 8.14 · 262 | Covered | The tests. The roots have the exponents 2–7, and the code is MDS of dimension 3. The Reed–Solomon code has dimension 6 and minimum distance 4. |
| 8.15 · 262 | Covered | `exists_isCyclicSubmodule_isMDSCode_card_add_one` (3)–(4). The tests have parts 1 and 2. |
| 8.16 · 262–263 | Covered | `ncard_isCyclicSubmodule_finrank_eq`. The tests prove the counts for every dimension, the roots, the dimension 3 and the minimum distance 9. |
| 8.17 · 263 | Covered | The tests prove the dimension 6, the minimum distance 6, and the dimension 2 and the minimum distance 10 of the intersection. The printed reversal has 16 coordinates, for a code of length 15. |
| 8.18 · 263 | Covered | The tests prove parts 1–4 and, for part 5, the step that recovers the missing syndrome at `α` from the one at `α^4`. |
| 8.19 · 264 | Covered | `three_le_minDist_cyclicCodeOfGen_iff`, which has both directions and proves irreducibility without steps 1–6. The tests have the arithmetic of parts 1 and 2, the splitting field (7) and part 8. Parts 3–6 are steps of the book's proof of irreducibility. |

The notes on p. 265 are outside this audit.
