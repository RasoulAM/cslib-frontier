# Roth (2006), Chapter 9 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 9, *List decoding of Reed–Solomon codes*, printed pp. 266–297.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.010).
The chapter PDF used for this audit has SHA-256
`8ed358c56e5b329ad71e0c432e2da742f1e9ede825add25a7f454b870d1150ca`.

All 16 numbered results have Lean routes below, and so do all ten problems. The
[Lean registry](../CslibFrontierResults/Entries/RothChapterNine.lean) records the decoders, their
radii and the problems. The [polynomial-time decoders](../CslibFrontierResults/Entries/ReedSolomonListDecoding.lean)
have entries by topic.

Names below are in `Cslib.Code` unless qualified. `GS` abbreviates `Cslib.Code.GuruswamiSudan`, `RR`
abbreviates `Cslib.Code.RothRuckenstein` and `Biv` abbreviates `Polynomial.Bivariate`. "Tests" are
[ListDecodingRadius.lean](../CslibFrontierTests/Foundations/Data/Code/ListDecodingRadius.lean), and
[RothRuckenstein.lean](../CslibFrontierTests/Foundations/Data/Code/RothRuckenstein.lean) for the
root finder.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
have no item for this chapter, and the
[later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
have one for the notes on p. 296. The remarks on divisibility and on Problems 9.4 and 9.6
below are not in them. Nor are three misprints: Figure 9.4 omits the argument `q` of the radius
twice, the header of Figure 9.5 has `F[x, y]` for `F[x, z]`, and the hint of Problem 9.10(2) bounds
`θ` by the range of `δ`.

## Numbered results

| Item · page | Result | Lean route |
|---|---|---|
| Lemma 9.1 · 268 | `f` is a `z`-root of `Q` iff `z − f` divides `Q`. | Mathlib's `Polynomial.dvd_iff_isRoot` over the ring `F[X]`. |
| Lemma 9.2 · 272 | Interpolation for Sudan's decoder. | `GS.exists_hardMult_interpolant_forall_mem_roots` with `r = 1`, `s = 0`, and `kvRadius_one_zero`. |
| Lemma 9.3 · 273 | Factorization for Sudan's decoder. | `GS.X_sub_C_dvd_of_hardMult` with `r = 1`, `s = 0`. |
| Lemma 9.4 · 276 | Hasse derivatives give a power of `x − β`. | `Biv.VanishesToOrder.X_sub_C_pow_dvd_eval` and `Biv.vanishesToOrder_iff_hasseDerivBiv`. |
| Lemma 9.5 · 277 | Interpolation with multiplicity `r`. | `GS.exists_hardMult_interpolant_forall_mem_roots` with `s = 0`, and `kvRadius_zero_right`. |
| Lemma 9.6 · 278 | Factorization with multiplicity `r`. | `GS.X_sub_C_dvd_of_hardMult` with `s = 0`. |
| Lemma 9.7 · 282 | Interpolation with two multiplicities. | `GS.exists_isWeightedInterpolant_hardMult`, and `GS.exists_hardMult_interpolant_forall_mem_roots` for the radius. The received word is in `F^n`, where the book prints `Φ^n`. |
| Lemma 9.8 · 282 | Factorization with two multiplicities. | `GS.X_sub_C_dvd_of_hardMult`. |
| Proposition 9.9 · 285 | The root finder returns only roots. | `RR.eval_eq_zero_of_mem_rrRoots`. |
| Lemma 9.10 · 286 | The tails of a root are roots along the descent. | `RR.stripX_eval_eq_zero_iff` with `RR.eval_shiftY` (i), and `RR.eval_evalZeroPoly` (ii). |
| Proposition 9.11 · 287 | The root finder returns every root. | `RR.mem_rrRoots_iff`. |
| Lemma 9.12 · 287 | The degree at the next level is at most the multiplicity. | `RR.natDegree_evalZeroPoly_stripX_shiftY_le`. |
| Proposition 9.13 · 288 | At most `ℓ (k − 1)` recursive calls. | `RR.length_rrLevels_le`: at most `ℓ` calls at each of the levels `1, …, k − 1`. |
| Proposition 9.14 · 289 | The refined Johnson bound. | `le_card_mul_refinedJohnsonBound`, around any word. |
| Proposition 9.15 · 290 | A lower bound for the largest weight. | `card_mul_kvRadiusMax_le`, around any word. |
| Theorem 9.16 · 290 | Every code is list decodable up to the radius `Θ_ℓ`. | `isListDecodable_of_lt_kvRadiusMax`. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| List decoders and the decoding radius · 267–268 | `IsListDecodable`. It states that a ball has at most `ℓ` codewords, which is equivalent to the existence of a list-`ℓ` decoder with that radius. The error probability of a list decoder is not defined. |
| Divisibility in `F[x, z]` · 268 | The printed equation `a = c b` for "`a` divides `b`" has `a` and `b` exchanged. |
| List-1 decoding, (9.2)–(9.6) · 269–271 | `berlekampWelch_eq_some_iff` for the decoder, and Problem 9.4 for the connection with the Welch–Berlekamp equations. |
| Example 9.1 · 272 | `gsRadius_self` and the tests. The two forms of the decoding radius as an integer are not stated. |
| Figure 9.1 · 274 | `GS.exists_hardMult_interpolant_forall_mem_roots` with `r = 1`, `s = 0`. `mem_sudan_iff` is a decoder that bounds the list through the weighted degree. |
| Example 9.2 · 274–276 | The tests prove that both polynomials vanish at the 18 points, their factorizations, their roots, and the distances 12, 12 and 15. The third factor has no root of any degree, by the degree bound of Problem 9.3. |
| Radius `Θ_{ℓ,r}`, (9.15) and its maximum · 277–279 | `gsRadius`, `kvRadius_zero_right`, `gsRadiusMax` and `gsRadius_le_succ_iff`. The piecewise formula for the maximum on p. 279 is not stated. |
| Figure 9.2 · 279 | `GS.exists_hardMult_interpolant_forall_mem_roots` with `s = 0`. The degree bound is the one in (9.12), for an integer number of errors. The figure has a bound that can be smaller, which is not stated. |
| Figure 9.3 · 280 | A plot of `gsRadiusMax` for `ℓ = 1, 4` and of the limit in Problem 9.7. |
| Figure 9.4 · 283 | `GS.exists_hardMult_interpolant_forall_mem_roots`, with the entries of the codewords in a subfield. The degree bound is the one in (9.17), as for Figure 9.2. |
| Comparison of (9.15) and (9.19) · 283 | `gsRadiusMax_le_kvRadiusMax`. The tests prove the strict case `q = 64`, `R = 1/7`, `ℓ = 102`. |
| Figure 9.5 · 284 | `RR.rrRoots`, which searches by levels. |
| Running times · 274, 285, 288 | `Cslib.FieldOps.sudanDecode_polyTime` and `Cslib.FieldOps.gsDecode_polyTime`, for decoders that bound the list through the weighted degree. The operation counts in the text are not stated. |
| Inverse of the refined Johnson function · 290 | `strictMonoOn_refinedJohnsonBound`, `continuousOn_refinedJohnsonBound` and Problem 9.9. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 9.1 · 291 | Covered | `isListDecodable_projectiveHamming`. |
| 9.2 · 291 | Covered | Mathlib's `Polynomial.map_dvd_map`. The tests have the form for `F(x)`. |
| 9.3 · 291 | Covered | `Cslib.ForMathlib.Polynomial.Bivariate.exists_natDegree_add_le_of_isRoot` (1) and Mathlib's `Polynomial.IsRoot.dvd_coeff_zero` (2). Part 1 is stated without quotients: some coefficient attains the bound. |
| 9.4 · 291–292 | Covered | `WelchBerlekamp.interpolates_iff_exists_isFeasible`, with the converse. The book prints the converse as `Q = V + z N Ω`, with the two coefficients of part 2 exchanged. Lean has `Q = N Ω + z V`. |
| 9.5 · 292 | Covered | `gsRadius_le_succ_left_iff` with `r = 1`. The tests have the indices of the book. |
| 9.6 · 292–293 | Covered | `gsRadius_le_succ_iff` (1), `gsRadius_le_succ_succ_iff` (2) and `gsRadius_le_succ_left_iff` (3). Part 2 fails for `r = ℓ`, where both sides are `(1 − R)/2` for every `R`. |
| 9.7 · 293 | Covered | `gsRadiusMax_le_succ` (1) and `tendsto_gsRadiusMax` (2). |
| 9.8 · 293 | Covered | `RR.length_rrLevels_le` (1). The tests compute the four polynomials in parts 2 and 3. |
| 9.9 · 293–294 | Covered | `johnsonAffine_le_succ_left` and `johnsonAffine_le_succ_right` (1), `isLeast_refinedJohnsonBound` (2), `isGreatest_johnsonAffineInv` (3), `johnsonAffineInv_eq_kvRadius` (4) and `kvRadiusMax_one_sub_refinedJohnsonBound` (5). |
| 9.10 · 294–295 | Covered | `refinedJohnsonBound_kvRadiusMax` (1), `le_kvRadiusMax_of_lt_one` (2), `tendsto_kvRadiusMax` (3) and `eventually_kvRadiusMax_eq` (4). |

The notes on pp. 295–297 are outside this audit.
