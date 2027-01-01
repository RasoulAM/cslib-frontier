# Roth (2006), Chapter 8 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 8, *Cyclic codes*, printed pp. 242–265.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.009).
The chapter PDF used for this audit has SHA-256
`c197499ce97905539ee1709989c560432940142d2767b6bf0c2e5f80d9cba751`.

All seven numbered results have Lean routes below, and so do the six problems of §8.2. The problems
of §§8.3–8.5 and some worked examples are open. The
[Lean registry](../CslibFrontierResults/Entries/RothChapterEight.lean) records Problems 8.2, 8.3, 8.5 and 8.6. The
[generator and check polynomials](../CslibFrontierResults/Entries/CyclicCodes.lean), the
[BCH bound](../CslibFrontierResults/Entries/BCHBound.lean) and
[BCH codes](../CslibFrontierResults/Entries/BCHResults.lean) have entries by topic. Problem 8.4 has an
entry for [burst errors](../CslibFrontierResults/Entries/BurstLimit.lean).

Names below are in `Cslib.Code` unless qualified. `BMF` abbreviates
`Cslib.Code.BerlekampMasseyBCHForney`. "Tests" is
[CyclicCodes.lean](../CslibFrontierTests/CyclicCodes.lean), which derives the book's form of a
result from the library theorems named in the row.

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
| Example 8.6 · 249–250 | Open: the numerical instance. |
| BCH codes, equations (8.5)–(8.7) · 250–251 | `mem_bchCode_iff`, `card_excessRoots`, `redundancy_bchCode_le`, `redundancy_bchCode_binary_narrow` and `redundancy_bchCode_binary_normalized`. |
| Example 8.7 · 252–253 | Open: the numerical instance. |
| Examples 8.8, 8.9 · 253–254 | `cyclicHamming_parameters`, whose binary case is Example 8.8. |
| Example 8.10 · 254 | `binary_reciprocal_parameters`. |
| Examples 8.11, 8.12, 8.13 · 255–256 | Open: the numerical instances, with the cyclic forms of the two Golay codes. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 8.1 · 256 | Covered | `BMF.isCyclicSubmodule_cyclicCodeOfGen` and `BMF.range_vecMulLinear_cyclicGeneratorMatrix`. The generator polynomial is the monic associate, in the tests. |
| 8.2 · 256 | Covered | `BMF.IsCyclicSubmodule.linearIndependent_window` and `BMF.IsCyclicSubmodule.exists_map_eq_range_fromCols_one`. |
| 8.3 · 256 | Covered | `cyclicCodeOfGen_inf`, `cyclicCodeOfGen_sup` and `mem_cyclicCodeOfGen_gcd_mul_iff`. |
| 8.4 · 257 | Covered | `BMF.IsCyclicSubmodule.detects_bursts_iff` and `BMF.IsCyclicSubmodule.recovers_burst_erasures_iff`. Both limits are `n − k`. |
| 8.5 · 257 | Covered | `coeff_prod_X_sub_C_pow_ne_zero` and `orthogonal_bchCode_self`. The tests use the integer exponents of the book. |
| 8.6 · 257–258 | Covered | `BMF.IsCyclicSubmodule.eq_cyclicCodeOfGen_X_sub_one` (1), `X_sub_one_pow_dvd_sum_pow` (2), `BMF.IsCyclicSubmodule.eq_reedSolomon` (3) and `BMF.IsCyclicSubmodule.isMDSCode_iff_finrank` (4). The tests take the length `q` over the field with `q` elements. |
| 8.7 · 258 | Open | The redundancies shared by binary cyclic codes of lengths 15 and 17. |
| 8.8 · 258 | Open | The quaternary cyclic codes of length 85 and dimension 81. |
| 8.9 · 258–259 | Open | The Reed–Solomon codes whose binary subfield code has checks 1 and 3. |
| 8.10 · 259 | Open | The intersection of a normalized binary BCH code with its reversal. |
| 8.11 · 259–260 | Open | The quaternary codes of length 17. |
| 8.12 · 260 | Open | The redundancy of primitive BCH codes, from Problem 7.1. Part 2 needs `D ≥ 2`: for `D = 1` the code has no prescribed roots and its redundancy is 0, but the formula gives 1. |
| 8.13 · 260–262 | Open | Shortened binary Reed–Muller codes are cyclic. Part 5 needs `r < m`, since for `r = m` the rank in its hint exceeds the number of columns. |
| 8.14 · 262 | Open | The code of length 9 over the field with eight elements. |
| 8.15 · 262 | Open | Cyclic MDS codes of length `q + 1`. |
| 8.16 · 262–263 | Open | The ternary cyclic codes of length 13. |
| 8.17 · 263 | Open | A binary code of length 15 and its reversal. The printed reversal has 16 coordinates, for a code of length 15. |
| 8.18 · 263 | Open | Decoding a quaternary BCH code of length 15 from a shorter syndrome. |
| 8.19 · 264 | Open | The necessary conditions for a cyclic Hamming code. `three_le_minDist_cyclicCodeOfGen_minpoly_iff` has the coprimality condition for an irreducible generator. |

The notes on p. 265 are outside this audit.
