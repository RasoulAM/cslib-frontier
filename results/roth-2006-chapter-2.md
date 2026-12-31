# Roth (2006), Chapter 2 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 2, *Linear codes*, printed pp. 26–49.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.003).
The chapter PDF used for this audit has SHA-256
`92579ce7a6795a3f4f9cdb8914ffe614d678b0ecd5921ca84d2ed7ce67b85b00`.
The Lean inventory is a snapshot at Frontier commit `430f72eb48`, together with
`CslibFrontier/Foundations/Data/Code/GeneratorMatrix.lean` and the parity-check and Hamming results
listed below.

Both numbered results follow from library theorems. Linear codes, duality, generator and
parity-check matrices, systematic forms and syndromes have Lean routes. The main gaps are the matrix
forms of the standard constructions, Reed–Muller generator matrices, and decoding tables.

## Conventions

*Covered* means that the named declarations give the claim directly or by routine composition.
*Partial* means that a clause, or a proof with its own argument, is missing. *Open* means that this
pass found no matching statement. *Calculation* is a worked instance with no Lean statement.

Names are in `Cslib.Code` unless qualified. A linear code is a `Submodule F (ι → F)`. A generator matrix
`G` is expressed by `LinearMap.range G.vecMulLinear = C` and independent rows. `parityCheckCode H`
is the kernel of `H`.

| | Covered | Partial | Open | Calculation |
|---|---|---|---|---|
| Numbered results (2) | 2 | 0 | 0 | 0 |
| Worked examples (11) | 6 | 4 | 0 | 1 |
| Problems (24) | 10 | 9 | 3 | 2 |
| Definitions and claims (31) | 23 | 0 | 8 | 0 |

## Numbered results

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| Proposition 2.1 · 28 | Minimum distance is minimum nonzero weight. | Covered | `minDist_eq_iInf_hammingNorm`, `le_minDist_iff_hammingNorm`, with `exists_hammingDist_eq_minDist` for attainment. |
| Theorem 2.2 · 31 | Distance through independent columns of a parity-check matrix. | Covered | `minDist_parityCheckCode_eq_iff_isGreatest`, with the bound form `le_minDist_parityCheckCode_iff_linearIndepOn`, over any commutative ring. |

## Worked examples

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| 2.1 · 27 | The binary [3, 2, 2] parity code. | Covered | `card_range_parityEncode`, `minDist_range_parityComplete`. |
| 2.2 · 27–28 | The [n, n−1, 2] parity code over any field and its generator. | Covered | `finrank_parityCheckCode_replicateRow_one_add_one`, `minDist_parityCheckCode_replicateRow_one`, `mem_parityCheckCode_replicateRow_one`. The code is defined by its check. The printed generator is `range_fromCols_one_eq_parityCheckCode` with A the column of entries −1. |
| 2.3 · 28 | The [n, 1, n] repetition code over any field. | Covered | `finrank_range_replicateRow_one`, `minDist_range_replicateRow_one`. |
| 2.4 · 30 | Parity and repetition codes are dual. | Covered | `orthogonal_range_replicateRow_one`, `orthogonal_parityCheckCode`. A second check matrix is `range_fromCols_one_eq_parityCheckCode` with A the all-one row. It gives [−1 \| I], the printed [I \| −1] with its last column moved to the front. |
| 2.5 · 30 | The [7, 4, 3] Hamming code. | Partial | `minDist_hammingParityCheckCode`, `card_hammingParityCheckCode`, `minDist_range_hamming74Encode`. The printed generator matrix is not checked. |
| 2.6 · 31 | The self-dual [8, 4, 4] extended Hamming code. | Partial | `card_eq_and_minDist_image_parityComplete` gives the size and distance of the parity extension. `MacWilliamsGleason.isTypeII_and_weightEnum_extHamming8` proves self-duality of a code given by another generator. Identifying the two codes, and the printed matrix as check and generator matrix, are missing. |
| 2.7 · 32 | Binary Hamming codes. | Covered | `minDist_hammingParityCheckCode`, `card_hammingParityCheckCode`, with column i the binary form of i+1. |
| 2.8 · 32 | Binary extended Hamming codes. | Partial | `card_eq_and_minDist_image_parityComplete` gives size and distance. The parity-check matrix is missing. |
| 2.9 · 32 | Hamming codes over GF(q). | Partial | `finrank_parityCheckCode_projectiveCheckMatrix_add`, `minDist_parityCheckCode_projectiveCheckMatrix` and `card_simplexPoint_mul` give the parameters. The remark that an extension may still have distance three is missing. |
| 2.10 · 33 | A standard array for a [5, 2, 3] code. | Calculation | |
| 2.11 · 35–36 | A Hamming syndrome locates a single error. | Covered | `hammingCheckMatrix`, `syndrome`, `mem_parityCheckCode`, with Mathlib's `Matrix.mulVec_single_one`. |

## Problems

| Item · page | Claim | Status | Lean route and remaining work |
|---|---|---|---|
| 2.1 · 36 | Union, intersection, sum and direct sum. | Partial | `minDist_anti` and `Submodule.finrank_sup_add_finrank_inf_eq` give parts 3–5 and the subspace facts. The union criterion, block generator and direct-sum distance are missing. |
| 2.2 · 36 | Number of generator matrices. | Covered | `sum_linearCodes_nsmul_eq_sum` with Mathlib's `card_linearIndependent`. |
| 2.3 · 36–37 | Puncturing one coordinate. | Partial | `minDist_le_minDist_puncture_add`, `punctureLinear`. The number of dimension-preserving coordinates is missing. |
| 2.4 · 37 | A nonzero linear form is balanced. | Covered | `Finset.card_filter_dotProduct_eq`. |
| 2.5 · 37 | All words of a binary code, or exactly half, have even weight. | Partial | `AddMonoidHom.card_filter_eq_mul_card_of_surjective` gives the fiber count. The statement about weights is missing. |
| 2.6 · 37 | Symbols are balanced in each nonzero column. | Covered | `AddMonoidHom.card_filter_eq_mul_card_of_surjective`. |
| 2.7 · 37 | Plotkin bound for linear codes. | Covered | `card_mul_sub_le_of_le_minDist`. |
| 2.8 · 37 | Distance through ranks of submatrices of a generator. | Covered | `minDist_range_vecMulLinear_eq_iff_isGreatest`, with the bound form `le_minDist_range_vecMulLinear_iff` over any commutative ring. |
| 2.9 · 37 | Distance of group codes. | Covered | `minDist_eq_iInf_hammingNorm` over ℤ. |
| 2.10, 2.11 · 38 | A ternary and a binary code with decoding. | Calculation | |
| 2.12 · 39 | The (u, u+v) construction. | Partial | `minDist_image2_sumElim_add` gives the distance. The two matrices, the dimension and the decoder are missing. |
| 2.13 · 39–40 | A block construction from three generators. | Partial | `Matrix.mulVec_surjective_iff_exists_right_inverse` gives the right inverse in part 3. The other parts are missing. |
| 2.14 · 40 | Shortening one coordinate. | Covered | `le_minDist_shorten`, `shortenLinear_parityCheckCode`, and `finrank_punctureLinear_add_finrank_shortenLinear_compl` for the dimension bound. |
| 2.15 · 40 | A generator of the dual checks the code. | Covered | `Cslib.BitString.orthogonal_orthogonal`, `Cslib.BitString.orthogonal_range_transpose_mulVecLin`. |
| 2.16 · 40–41 | Weight counts in binary Hamming codes. | Open | `MacWilliamsGleason.homWeightEnum_hammingCode` gives the enumerator, from which no coefficient is extracted. |
| 2.17 · 41 | First-order Reed–Muller codes and their shortenings. | Partial | `minDist_reedMuller` gives the distance. The generator matrix, dimension, weight counts and shortened codes are missing. |
| 2.18 · 41 | Simplex codes have constant weight and meet the Plotkin bound. | Covered | `hammingNorm_simplexEncode`, `minDist_simplexCode`, `finrank_simplexCode`, `card_simplexPoint_mul`, `MacWilliamsGleason.orthogonal_simplexCode`. |
| 2.19 · 41–43 | Binary Reed–Muller codes. | Partial | `Cslib.PropertyTesting.ReedMuller.minDist_and_kwise_reedMuller_zmod2` and `orthogonal_reedMuller` give parts 4 and 6 for the polynomial definition. The matrix, dimension and recursion are missing. |
| 2.20 · 43 | Linear codes over a finite commutative ring. | Covered | `parityCheckCode`, `minDist_parityCheckCode_eq_iff_isGreatest`, `le_minDist_parityCheckCode_of_isUnit_det`. The example over ℤ₆ is checked in `CslibFrontierTests/Code.lean`. |
| 2.21 · 44–45 | Product codes and interleaving. | Partial | `finrank_productCode`, `minDist_productCode`. The systematic encoder and burst correction are missing. |
| 2.22 · 45 | Burst conditions on the columns of a check matrix. | Open | `BerlekampMasseyBCHForney.IsCyclicSubmodule.detects_bursts_iff` treats cyclic codes. |
| 2.23 · 45–46 | Sylvester matrices and the fast transform. | Partial | `Cslib.BitString.sylvesterHadamard_apply_equivFin`, `Cslib.Query.eval_fwht`, `Cslib.Query.countQueries_fwht`, `Matrix.isHadamard_sylvesterHadamard`. The identification of rows with first-order Reed–Muller words is missing. |
| 2.24 · 46–47 | Maximum-likelihood decoding by a Hadamard transform. | Open | `drmDecode_isNearestDecoder` treats one fixed family with hard decisions. |

## Definitions and unnumbered claims

| Item · page | Status | Lean route and scope |
|---|---|---|
| Linear code · 26 | Covered | `Submodule F (ι → F)`. |
| Size and rate · 27 | Covered | `card_linearCode_eq_pow_finrank`, `rate_linearCode_eq_finrank_div_card`. |
| Generator matrix · 27 | Covered | `LinearIndependent F G.row` with `LinearMap.range G.vecMulLinear = C`. |
| Encoding is one-to-one · 28 | Covered | `Matrix.vecMul_injective_iff`. |
| Existence of a systematic form · 29 | Covered | `exists_range_fromCols_one_eq_iff_linearIndependent` over any Artinian commutative ring, and `exists_range_fromCols_one_eq_iff_isUnit` over any commutative ring. |
| Systematic encoding · 29 | Covered | Mathlib's `Matrix.vecMul_fromCols` and `Matrix.vecMul_one`. |
| Equivalent codes · 29, 47 | Covered | A permutation of coordinates is `Submodule.map` along `LinearEquiv.funCongrLeft`. `exists_map_funCongrLeft_eq_range_fromCols_one` gives the systematic form, `minDist_map_funCongrLeft` and `LinearEquiv.finrank_map_eq` the parameters. |
| Parity-check matrix · 29 | Covered | `parityCheckCode`, `mem_parityCheckCode`. |
| Rank of a parity-check matrix · 29 | Covered | `finrank_parityCheckCode_add_rank`. |
| Rows of H span the kernel of G · 29 | Covered | `orthogonal_parityCheckCode`. |
| Check matrix from a systematic generator · 29 | Covered | `range_fromCols_one_eq_parityCheckCode`, over any commutative ring. |
| Dual code · 30 | Covered | `Cslib.BitString.orthogonal`, `Cslib.BitString.mem_orthogonal`. |
| Dimension of the dual · 30 | Covered | `Cslib.BitString.finrank_orthogonal_add_finrank`. |
| Double dual · 30 | Covered | `Cslib.BitString.orthogonal_orthogonal`. |
| Nearest-codeword decoding by minimum-weight error · 32–33 | Covered | `mem_parityCheckCode`, `hammingDist_eq_hammingNorm`; see also `existsUnique_codeword_iff_existsUnique_error`. |
| Standard array · 33 | Open | |
| Number and size of cosets · 34 | Covered | Mathlib's `Submodule.card_eq_card_quotient_mul_card`. |
| Unique coset leader within the packing radius · 34 | Covered | `injOn_syndrome_of_two_mul_lt_minDist`. |
| Syndrome · 34 | Covered | `syndrome`, `mem_parityCheckCode`. |
| Equal syndromes · 34–35 | Covered | Linearity of `Matrix.mulVec` with `mem_parityCheckCode`. |
| Number of syndromes · 35 | Covered | `LinearMap.quotKerEquivRange`. |
| Two-step syndrome decoding · 35 | Covered | The same route as nearest-codeword decoding. No decoder function is defined. |
| Decoding by a smallest set of columns · 35 | Open | |
| Hardness of syndrome decoding · 35, 48 | Open | `Cslib.Complexity.ThreeExactCoverRegular.HeavyKernel.npComplete` concerns heavy kernel words, a different problem. |
| Hardness of minimum distance · 48 | Open | Cited, not proved, in the source. |
| Hardness of code equivalence · 47 | Open | Cited, not proved, in the source. |
| Caps · 47 | Open | |
| Largest binary caps · 47–48 | Open | |
| Largest caps in small dimension and further bounds · 48 | Open | Deferred to Chapter 11 or cited in the source. |
| Reed–Muller codes over larger fields · 48 | Covered | `reedMuller`, `minDist_reedMuller`, `orthogonal_reedMuller`. |
| Fast Hadamard transform · 49 | Covered | `Cslib.Query.fwht`, `Cslib.Query.eval_fwht`. |

## Errata

The [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
correct a cross-reference in Problem 2.13(4) and the codomain of the map in Problem 2.24. The
second-printing change to the notes on p. 47 is already in this copy.

The following is a remark of this audit, not an erratum. The phrase "largest integer d" in
Theorem 2.2 and Problems 2.8 and 2.20 assumes that d−1 is at most the length. The formal statements quantify over every set of fewer than d columns.
