# Roth (2006), Chapter 5 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 5, *Reed–Solomon and related codes*, printed pp. 147–182.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.006).
The chapter PDF used for this audit has SHA-256
`22d1d5882fc38a4ff31c3f35864a76f9e341ec3dfe234731cadf76ae58a93b30`.

The numbered results and worked examples have Lean routes below. Theorem 5.3 has a
formal counterexample and a corrected theorem. Every exercise has a route in
the table below. The remarks in the notes without a Lean statement are listed at the end of this
file. New source endpoints are recorded in the [Lean registry](../CslibFrontierResults/Entries/RothChapterFive.lean)
alongside topic entries for earlier chapter results. Names below are in
`Cslib.Code` unless qualified. Check multipliers refer to columns of a parity-check
matrix. Entropy in the Gilbert–Varshamov statement is in nats, so the source's
base-`q` entropy is `Real.qaryEntropy q δ / Real.log q`.

## Numbered results

| Item · page | Result | Lean route |
|---|---|---|
| Proposition 5.1 · 148 | GRS codes are MDS. | `finrank_minDist_parityCheckCode_grsParityCheck` gives dimension and exact distance for distinct locators and nonzero multipliers. |
| Proposition 5.2 · 148–149 | The dual is GRS at the same locators. | `orthogonal_generalizedReedSolomon` gives reciprocal barycentric scaling. `parityCheckCode_grsParityCheck` translates between parity checks and evaluation. |
| Theorem 5.3 · 179–180 | Character-sum bound with an Artin–Schreier exclusion. | `Cslib.NumberTheory.norm_sum_mulShift_traceAddChar_eval_le` bounds the sum for a nonzero shift μ when μu satisfies the exclusion. It gives the sharper factor `natDegree u - 1` in place of the printed degree-bound parameter. `Cslib.NumberTheory.exists_counterexample_roth_five_three` gives a sum of norm 16 over GF(16) that exceeds the printed bound 12. The printed exclusion tests u, while the corrected theorem tests μu. |
| Theorem 5.4 · 180–181 | Dual weight window and distance bound for singly extended normalized primitive alternant codes. | `weight_mem_orthogonal_alternantCode` gives the weight window for nonconstant words and `le_hammingNorm_of_mem_orthogonal_alternantCode` gives the lower bound for all nonzero words. |
| Corollary 5.5 · 181 | Narrow-sense primitive dual weight window and distance bound. | `weight_mem_orthogonal_alternantCode_narrow` and `le_minDist_orthogonal_alternantCode_narrow`. The latter expresses the real lower endpoint with a natural ceiling. |

## Worked examples

| Item | Lean route |
|---|---|
| 5.1 | `orthogonal_grsParityCheck_primitive` computes the dual multipliers as `α / v`. |
| 5.2 | `rothSimplexConcat` uses GF(8) in the basis determined by `X^3 + X + 1`. `rothSimplexConcat_word_mem` verifies the six binary blocks of Figure 5.3. |
| 5.3 | `rothSimplexConcat_parameters` proves exact dimension 6 and distance 20 at length 42. `minDist_le_of_binary_length_forty_two` proves Griesmer optimality among binary linear codes of dimension 6. |
| 5.4 | `basisExpand_rothFifteen_grsParityCheck` verifies the printed binary check matrix entry by entry in the power basis. `rothFifteenCheckMatrix_parameters` proves dimension at least 7 and exact distance 5 for the code defined by that matrix. |
| 5.5 | `mem_alternantCode_binary_narrow_iff` and `sub_le_finrank_alternantCode_binary_narrow` discard the even checks and bound redundancy. |
| 5.6 | `sub_le_finrank_alternantCode_binary_normalized` includes the zero-locator case. |
| 5.7 | `binary_extended_alternant_length_sixty_four` proves dimension at least 36 and distance at least 12. The ninth-power check contributes at most three binary constraints. |
| 5.8 | `Cslib.finrank_splittingField_X_pow_85_sub_one` and `exists_bchCode_binary_length_eighty_five` verify the splitting degree and parameters. The displayed three check rows are the odd checks from Example 5.5, and `parityCheckCode_basisExpand` gives their binary expansion. |
| 5.9 | `mem_alternantCode_binary_extended_bch_iff` identifies the extended code via BCH membership and the appended parity bit. |

## Problems

| Problem | Lean route or remaining work |
|---|---|
| 5.1 | `orthogonal_grsParityCheck_fullField` gives normalized full-field duality. |
| 5.2 | `ExtendedGeneralizedReedSolomon.lean` gives dimension, exact distance for positive dimension, and duality at the same projective locators. |
| 5.3 | `det_rothLempelCheckMinor` factors the determinant. `rothLempel_parameters_iff` gives the subset-sum criterion and `rothLempelInfinity_parameters_iff` shows that the criterion is unchanged by the appended infinity column. `minDist_rothLempelChecks_of_eq_sum` gives distance equal to the number of checks when the code is not MDS. `triplyExtendedRS_parameters` establishes the characteristic-two construction in part 5. |
| 5.4 | `parityCheckCode_grsProjectiveParityCheck_mobius` handles affine maps, inversions, and Möbius maps on finite locators and infinity. The ordinary finite checks are its restriction via `grsProjectiveParityCheck_finite`. |
| 5.5 | `generalizedReedSolomon_lt_succ` and `hammingCoveringRadius_generalizedReedSolomon` give the strict enlargement and exact covering radius. |
| 5.6 | `inv_vandermonde_transpose_eq_lagrange` gives the claimed inverse. Mathlib's `Lagrange.basis_eq_prod_sub_inv_mul_nodal_div` and `Lagrange.nodalWeight_eq_eval_derivative_nodal` give the basis polynomial formula. |
| 5.7 | `inv_vandermonde_transpose_apply_last`, `mem_grsParityCheck_iff_smul_nodalWeight`, `grsParityCheck_mul_inv_vandermonde_transpose`, and `parityCheckCode_grsParityCheck` give the last row, scalar uniqueness, check-matrix product, and weighted code equality. `parityCheckCode_grsParityCheck_eq_range_inv_vandermonde_transpose` gives the generator from the last rows of the transpose. |
| 5.8 | `generalizedReedSolomon_systematic_row_eq_prod`, `generalizedReedSolomon_systematic_row_eq_cauchy`, and `generalizedReedSolomon_systematic_row_infinity` give the systematic generator entries, their Cauchy form, and the infinity column, row by row. `range_extendedCauchySystematic_eq` gives the matrix form of part 3 with explicit multipliers. |
| 5.9 | `GeneralizedReedSolomonMDS.lean` and `ExtendedGRSSystematic.lean` give the finite and infinity-column equivalences. `exists_extendedCauchy_of_projectiveGRS_systematic` proves the converse of part 1 for every position of the infinity locator, by moving the last parity locator to infinity. `Cslib.ForMathlib.Matrix.isTotallyRegular_scaled_cauchy` and `isTotallyRegular_extendedCauchy_parityBlock` give part 2. `CauchyRecognition.lean` gives the reciprocal-minor criterion in both directions for row and column counts at least two. The size restriction excludes one-dimensional cases where the small-minor conditions are vacuous and the required locators need not exist over the field. |
| 5.10 | `Cslib.ForMathlib.Matrix.det_rothTriangularArray_ne_zero` gives nonsingularity of each square minor contained in the triangular array. |
| 5.11 | `GRSResidueChecks.lean` gives the constant shift, modular inverse, weighted residue and nodal-product divisibility tests, and their subfield restriction. The coefficients in part 2 follow from Mathlib's `Polynomial.coeff_divByMonic_X_sub_C`. |
| 5.12–5.13 | `GRSShortSyndromes.lean` gives the closed forms for one error, two erasures, and one error with one erasure. |
| 5.14 | `exists_orderOf_nine_galoisField`, `rootGenerator_normalized_length_nine`, and `mem_normalized_length_nine_roth_word` verify the field, roots, and worked word. The check and evaluation multipliers specialize `bchCode_eq_parityCheckCode_grsParityCheck` and `mem_bchCode_iff_reedSolomon`. |
| 5.15 | `Cslib.finrank_splittingField_X_pow_17_sub_one` gives least degree 8. `rootGenerator_normalized_length_seventeen` gives the generator. |
| 5.16 | `SystematicCyclic.foldl_step_eq_modByMonic` gives the register remainder for the negated state. `SystematicCyclic.wordToPolyF_register_eq_modByMonic` gives it after every tick with the signs of Figure 5.2. |
| 5.17 | `linearConcatCode` is a submodule. |
| 5.18 | `exists_hammingNorm_reedSolomon_concat_eq` gives all the stated weights using the constant outer evaluation word and a full-space inner code. |
| 5.19 | `gmdDecode_eq` supplies the general decoding theorem. `three_le_finrank_of_orderOf_eq_nine` and `exists_orderOf_eq_nine_of_finrank_eq_three` give the least extension degree. `exists_roth_quaternary_concatenation` gives an extended GRS inner code, and dimension 21 and distance at least 9 at length 45. `gmdDecode_normalized_roth_concatenation_eq` corrects all four-error patterns using two GMD thresholds with the normalized outer decoder. `blockErrors_cases_of_hammingDist_le_four` splits four errors into the cases of parts 6–8. `Cslib.BitString.IsNearestDecoder.eq_of_hammingDist_le`, `outer_eq_sub_single_of_hammingDist_le_one`, and `outer_eq_of_two_blocks_hammingDist_eq_two` give their recoveries. For part 9, `outer_eq_or_of_hammingDist_le_four` shows that one of these recoveries gives the transmitted word, and `outer_eq_of_hammingDist_le_four` shows that a candidate within distance four is that word. |
| 5.20–5.22 | `finrank_linearConcatCode` and `le_minDist_linearConcatCode` give the parameter bounds. `exists_decode_concatenated_burst` gives decoder existence for all three burst widths using their corresponding inner lengths and minimum distances. `concatenated_burst_code_parameters` takes the `[15, 11]` GRS outer code and any inner code of dimension 4, length 4, 7 or 8 and distance at least 1, 3 or 4: dimension 44, distance at least 5, 15 and 20, and the burst decoder. `exists_burst_inner_encoder` gives such inner codes. |
| 5.23 | `exists_alternantCode_eq_of_three_le_minDist` represents any code of distance at least three as a designed-distance-two alternant code over an extension of degree equal to its redundancy. |
| 5.24 | `alternantCode_binary_distance_two_eq_three` gives equality after restriction to binary words and strict inclusion of the underlying GRS codes. |
| 5.25 | `bchCode_binary_three_three_eq_one_five` identifies the binary codes. The exact extension-field parameters follow from `finrank_minDist_bchCode_self`. |
| 5.26 | `sub_le_finrank_alternantCode_narrow` gives the q-ary ceiling bound. |
| 5.27 | `sub_le_finrank_subfieldSubcode`, `minDist_le_minDist_subfieldSubcode`, `traceCode`, `orthogonal_subfieldSubcode`, and `orthogonal_alternantCode`. |
| 5.28 | `exists_minDist_alternantCode_eq` constructs multipliers achieving the designed distance exactly. |
| 5.29 | `card_mem_alternantCode_le`, `exists_le_minDist_alternantCode_of_ball_card_le`, and `exists_alternantCode_of_qaryEntropy_le` prove the counting, finite-volume, and entropy forms of the alternant Gilbert–Varshamov bound. |
| 5.30 | `Cslib.finrank_splittingField_X_pow_21_sub_one` gives least degree 6. `exists_bchCode_binary_length_twenty_one` supplies the element of order 21 and proves dimension at least 8 and distance at least 6. |

The main-text evaluation, interpolation, cyclic generator, systematic encoding,
concatenation, alternant, and BCH constructions use `mem_bchCode_iff`,
`rootGenerator_dvd_X_pow_sub_one`, `SystematicCyclic.encode_mem_cyclicCodeOfGen`,
`sub_le_finrank_alternantCode`, and `le_minDist_alternantCode`.
`CyclicMultiplicationRegister.output_messageInput_eq_coeff` proves the
Figure 5.1 multiplication circuit emits each product coefficient in order.
The notes' identification of product codes with concatenated codes is
`linearConcatCode_span_eq_productCode`. `orthogonal_reedMuller` proves the
q-ary duality in the notes. `reedMuller_eq_eval_restrictDegree_inf` reconciles
the reduced-polynomial formulation and `reedMuller_one_eq_reedSolomon` gives
the one-variable identification. `exists_hammingNorm_one_mem_orthogonal_alternantCode`
gives the weight-one word when exactly one multiplier has nonzero trace.

`orthogonal_alternantCode_comp` gives the dual of a non-extended normalized primitive
alternant code as a punctured code, and `orthogonal_alternantCode_narrow_eq_shortenLinear`
gives the narrow-sense dual as a shortened code (p. 181).
`Cslib.Crypto.Protocols.McEliece.Goppa.goppaCode_eq_alternantCode` identifies binary Goppa
codes as alternant codes with multipliers `1 / g(αᵢ)` (p. 182). Over any base field,
`mem_alternantCode_iff_residueCheck_eq_zero` gives the syndrome test for the alternant code
with these multipliers.

These remarks in the notes have no Lean statement: the cited theorem that finding the minimum
distance of a code is NP-complete (p. 177), the operation counts cited for fast
encoding and remaindering (pp. 177–178), the exact dimension of the dual alternant codes, which the book leaves to
Problem 8.12 (p. 181), and the cited theorem that the relative minimum distance of primitive BCH
codes tends to zero (p. 182).
