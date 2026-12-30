# Roth (2006), Chapter 3 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 3, *Introduction to finite fields*, printed pp. 50–92.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.004).
The chapter PDF used for this audit has SHA-256
`d6b987bfd3eb70cb06a0b7d47a075789575ff089e287d4a9b4393b94ae0a1c46`.
The Lean inventory is a snapshot at Frontier commit `9848a1ede5`, plus the
declarations added with this audit.

All the numbered results are covered, most of them by Mathlib, and so is the double-error-correcting
code with its decoder. The main gaps are the codes of Problem 3.44 and general forms of several
character and linearized-polynomial results.

## Conventions

*Covered* means that the named declarations give the claim directly or by routine composition.
*Partial* means that a clause, or a proof with its own argument, is missing. *Open* means that this
pass found no matching statement. *Calculation* is a worked instance with no Lean statement.
*Source correction* marks a printed claim that needs a changed hypothesis or formula.

Names are written in full.

| | Covered | Partial | Open | Calculation | Source correction |
|---|---|---|---|---|---|
| Numbered results (17) | 17 | 0 | 0 | 0 | 0 |
| Worked examples (11) | 0 | 1 | 0 | 10 | 0 |
| Problems (44) | 19 | 12 | 6 | 5 | 2 |
| Definitions and claims (22) | 20 | 1 | 1 | 0 | 0 |

## Numbered results

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| Proposition 3.1 · 51 | Every element satisfies a^q = a. | Covered | `FiniteField.pow_card`. |
| Lemma 3.2 · 55 | A coprime divisor of a product divides the other factor. | Covered | `IsCoprime.dvd_of_dvd_mul_left`. |
| Proposition 3.3 · 56 | Irreducible polynomials are prime. | Covered | `Irreducible.prime`. |
| Theorem 3.4 · 56 | Unique factorization. | Covered | `UniqueFactorizationMonoid.factors_unique`. |
| Proposition 3.5 · 60 | Roots and linear factors. | Covered | `Polynomial.dvd_iff_isRoot`. |
| Proposition 3.6 · 60 | x^q − x is the product of all x − β. | Covered | `Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod`. |
| Theorem 3.7 · 60 | Bound on the number of roots. | Covered | `Polynomial.card_roots'`. |
| Theorem 3.8 · 61 | Primitive elements exist. | Covered | Mathlib's `IsCyclic` instance for the units of a finite field. |
| Proposition 3.9 · 63 | Positive characteristic is prime. | Covered | `CharP.char_is_prime_or_zero`. |
| Theorem 3.10 · 63 | Finite fields have prime-power size. | Covered | `FiniteField.card`. |
| Proposition 3.11 · 64 | The p-th power is additive. | Covered | `add_pow_char`, `sub_pow_char`. |
| Corollary 3.12 · 64 | The p^m-th power is additive. | Covered | `add_pow_char_pow`, `sub_pow_char_pow`. |
| Corollary 3.13 · 64 | It is an automorphism of a finite field. | Covered | `iterateFrobenius` with injectivity and finiteness. |
| Proposition 3.14 · 64 | Some finite extension contains all roots. | Covered | `Polynomial.SplittingField.splits`. |
| Lemma 3.15 · 65 | All roots are simple iff the polynomial is coprime to its derivative. | Covered | `Polynomial.separable_def`, `Polynomial.rootMultiplicity_le_one_of_separable`, `Polynomial.nodup_aroots_iff_of_splits`. |
| Proposition 3.16 · 66 | The roots of x^(q^n) − x form an extension of degree n. | Covered | `Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq`, in any extension where the polynomial splits. |
| Theorem 3.17 · 66 | Extensions of GF(p) of every degree. | Covered | `GaloisField.finrank`, `GaloisField.card`. |

## Worked examples

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| 3.1 · 51 | Arithmetic in GF(7). | Calculation | |
| 3.2 · 52–54 | A polynomial greatest common divisor. | Calculation | |
| 3.3 · 54 | x² + 1 is irreducible over ℝ. | Calculation | |
| 3.4 · 54–55 | Table of small binary irreducible polynomials. | Calculation | `Cslib.isIrreducibleCode_iff` verifies an executable test. |
| 3.5 · 57 | ℝ[x]/(x² + 1) is the complex field. | Partial | `AdjoinRoot.powerBasis` gives degree two. The isomorphism is not stated. |
| 3.6–3.8 · 57–61 | Power tables for GF(8) and GF(16). | Calculation | `Cslib.powModCode` and `Cslib.orderOf_root_of_checkOrder` provide verified computation. |
| 3.9–3.11 · 67–69 | The printed check matrices and their ranks. | Calculation | |

## Problems

| Item · page | Claim | Status | Lean route and remaining work |
|---|---|---|---|
| 3.1 · 70 | Generators of the units of GF(11). | Calculation | |
| 3.2 · 70 | F[x] is an integral domain. | Covered | Mathlib's `IsDomain` instance. |
| 3.3 · 71–72 | Invariants of the extended Euclidean algorithm. | Partial | `Cslib.PolynomialEuclid.bezout`, `Cslib.PolynomialEuclid.degree_identity` give parts 2 and 3. The determinant, the degrees of the first cofactors and the gcd conclusion are missing for these rows. |
| 3.4 · 72 | x^r − 1 divides x^s − 1 iff r divides s. | Covered | `Cslib.dvd_X_pow_sub_one_iff_orderOf_root_dvd`, `Cslib.orderOf_root_X_pow_sub_one`. |
| 3.5 · 72 | Their greatest common divisor. | Covered | The same two theorems. |
| 3.6, 3.7 · 72 | A power table and a multiplication matrix. | Calculation | |
| 3.8 · 73 | Arithmetic formulas in GF(4) with operation counts. | Open | |
| 3.9 · 73–74 | Companion matrices and residue rings. | Partial | `Cslib.Matrix.FrobeniusRCF.charpoly_and_minpoly_companionMat` gives part 1. `Cslib.Code.SystematicCyclic.foldl_step_eq_modByMonic` gives a register remainder. The ring isomorphism and field criterion are missing. |
| 3.10 · 74 | Inverse formula in a quadratic extension. | Open | |
| 3.11 · 74 | The roots of x^q − x in an extension are the base field. | Covered | `Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod`, mapped to the extension. |
| 3.12 · 75 | Minimal polynomials. | Covered | `minpoly.natDegree_le`, `minpoly.irreducible`, `minpoly.dvd`, `linearIndependent_pow`. The instance in part 6 is a calculation. |
| 3.13 · 75–76 | Vandermonde determinant. | Covered | `Matrix.det_vandermonde`. |
| 3.14 · 76 | Unique interpolation and Lagrange's formula. | Source correction | The sum in part 2 must run to r, the number of nodes, and not to n. The corrected claim is `Lagrange.eq_interpolate_iff`. |
| 3.15 · 76 | Every function on GF(q) is a unique polynomial of degree below q. | Covered | `Lagrange.eq_interpolate_iff` with all elements as nodes. |
| 3.16 · 76 | Root multiplicity after translation. | Partial | `Polynomial.rootMultiplicity_eq_rootMultiplicity`, `Polynomial.rootMultiplicity_eq_natTrailingDegree`. The coefficient criterion is not stated. |
| 3.17, 3.18 · 77 | A power table and a primitive element in GF(16). | Calculation | `Cslib.orderOf_mk_of_checkElementOrder` provides a verified order test. |
| 3.19 · 77 | All elements other than 0 and 1 are primitive iff 2^m − 1 is prime. | Partial | `IsCyclic.card_orderOf_eq_totient` gives the count. The equivalence is not stated. |
| 3.20 · 77 | A primitive element has power −1 at (q−1)/2. | Covered | `FiniteField.pow_dichotomy` with the order of the element. |
| 3.21 · 77 | The product of the nonzero elements is −1. | Covered | `FiniteField.prod_univ_units_id_eq_neg_one`. |
| 3.22 · 77 | Power sums below q − 1 vanish. | Covered | `FiniteField.sum_pow_lt_card_sub_one`. |
| 3.23 · 77–78 | Quadratic residues and shifted counts. | Partial | `FiniteField.isSquare_iff`, `FiniteField.isSquare_neg_one_iff`, `Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph` and `Cslib.Combinatorics.Design.isSymmetricDesign_paleyDesignInc`. No public theorem counts the squares over a general odd field. |
| 3.24 · 78 | Irreducible quadratics in odd characteristic. | Open | |
| 3.25 · 78–79 | Multiplicative characters. | Partial | `MulChar.ofRootOfUnity`, `MulChar.eq_iff`, `MulChar.sum_eq_zero_of_ne_one` give the basic parts, and `jacobiSum_nontrivial_inv` is an ingredient for part 7. The shifted correlation for a general character is missing. |
| 3.26 · 79–80 | The Legendre symbol and its sequence. | Partial | `legendreSym.mul`, `legendreSym.eq_pow` give parts 1 and 2. `Cslib.NumberTheory.FiniteField.sum_quadraticChar_mul_add` is the field form behind the autocorrelation, which is not stated for the sequence. |
| 3.27 · 81 | Fourier transform over a finite field. | Partial | `Cslib.dft_dft_neg`, `Cslib.dft_coeff_eq_eval`, `Cslib.dft_cyclicConv`. The reduction modulo x^n − 1 is not identified with cyclic convolution. |
| 3.28 · 81–82 | An explicit polynomial for the discrete logarithm. | Open | |
| 3.29 · 82 | A binomial criterion for primality. | Source correction | At n = 1 the condition holds vacuously. The claim needs n ≥ 2. `Cslib.AKS.prime_iff_add_pow_eq` is the corresponding theorem over `ZMod n`. |
| 3.30 · 82 | Roots are closed under q-th powers. | Covered | `Cslib.eval₂_pow_card_pow_eq_zero`. |
| 3.31 · 83 | The trace, in nine parts. | Partial | `FiniteField.algebraMap_trace_eq_sum_pow`, `Algebra.trace_surjective`, `traceForm_nondegenerate`. The fiber sizes in part 5 and the factorizations in parts 6 and 7 are missing. |
| 3.32 · 83–84 | Linearized polynomials. | Partial | `Cslib.IsLinearized` treats q = 2. For general q, `linearIndependent_algHom_toLinearMap` supplies independence of the Frobenius powers and `Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly_spec` one family. The statements for all linearized polynomials are missing. |
| 3.33 · 84 | A Moore matrix is nonsingular iff its elements are independent. | Covered | `Cslib.FieldTheory.OreStickelberger.linearIndependent_iff_det_oreMooreMatrix_ne_zero`. |
| 3.34 · 84 | The polynomial of a subspace is linearized. | Covered | `Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly_spec`. |
| 3.35 · 85 | Dual bases. | Covered | `Module.Basis.traceDual`, `Module.Basis.traceDual_eq_iff`, `Module.Basis.traceDual_repr_apply`. |
| 3.36 · 85–86 | Additive characters. | Partial | `Cslib.NumberTheory.exists_mulShift_traceAddChar` gives part 6 and `Cslib.NumberTheory.sum_addChar_mul_left_eq_zero` gives parts 7 and 8. The values on a basis and the form in powers of ω, parts 4 and 5, are not stated. |
| 3.37 · 86–87 | Correlation of trace sequences. | Open | The two theorems cited for Problem 3.36 are ingredients. |
| 3.38 · 87 | Rules for the formal derivative. | Covered | `Polynomial.derivative_add`, `Polynomial.derivative_C_mul`, `Polynomial.derivative_mul`, `Polynomial.derivative_comp`. |
| 3.39 · 87 | Multiple roots and the derivative. | Covered | `Polynomial.one_lt_rootMultiplicity_iff_isRoot`. The example in part 2 is a calculation. |
| 3.40 · 87–88 | Hasse derivatives. | Partial | `Polynomial.hasseDeriv_one` and `Polynomial.hasseDeriv_mul` give parts 1 and 2. `Polynomial.taylor_coeff` with `Polynomial.rootMultiplicity_eq_natTrailingDegree` gives part 5. The shifted-power formula and commutation with translation, parts 3 and 4, are not stated. |
| 3.41 · 88 | Factorization of x^n − 1 and two products. | Covered | `Polynomial.X_pow_sub_one_splits`, `IsPrimitiveRoot.nthRoots_one_nodup`, `Polynomial.X_pow_sub_one_eq_prod`, `IsPrimitiveRoot.prod_one_sub_pow_eq_order`. The first product follows by cancelling x − 1. |
| 3.42 · 88–89 | Quadratics in characteristic two. | Covered | `Cslib.natCard_sq_add_mul_add_eq_zero` counts the roots by a trace, which gives parts 1 to 4. `Cslib.irreducible_X_sq_add_C_mul_X_add_C_iff_trace` gives part 5, with `bijective_frobenius` for the single root when the linear coefficient is zero. |
| 3.43 · 89 | Failure output of the decoder in Figure 3.1. | Covered | `Cslib.Code.doubleErrorDecode_eq_none`. |
| 3.44 · 89 | Codes with parameters [q²+1, q²−3, 4]. | Open | `Cslib.Code.le_minDist_parityCheckCode_iff_det` is the nearest criterion. |

## Definitions and unnumbered claims

| Item · page | Status | Lean route and scope |
|---|---|---|
| Prime fields · 50 | Covered | Mathlib's `Field` instance for `ZMod p`. |
| Division with remainder · 52 | Covered | `EuclideanDomain.div_add_mod`; `Polynomial.div_modByMonic_unique` for uniqueness with a monic divisor. |
| Bézout identity · 53–54 | Covered | `EuclideanDomain.gcd_eq_gcd_ab`. |
| Residue field of an irreducible polynomial · 56–57 | Covered | `AdjoinRoot.instField`, `AdjoinRoot.powerBasis`. |
| Finite fields of equal size are isomorphic · 57 | Covered | `FiniteField.ringEquivOfCardEq`. |
| Conjugate factorization · 59–60 | Covered | `Cslib.aroots_eq_map_pow_card_pow`. |
| Which powers are primitive · 62 | Covered | `IsPrimitiveRoot.pow_iff_coprime`. |
| Number of primitive elements · 62 | Covered | `IsCyclic.card_orderOf_eq_totient`. |
| Integers of a field · 62–63 | Covered | `CharP.cast_eq_iff_mod_eq`, `ZMod.castHom`. |
| Uniqueness of splitting fields · 65 | Covered | `Polynomial.IsSplittingField.algEquiv`. |
| Hamming code with field elements as columns · 67 | Covered | `Cslib.Code.cyclicHamming_parameters`, with columns ordered as powers of a primitive element. |
| Adding the squares to the checks changes nothing · 67 | Covered | `Cslib.Code.mem_alternantCode_binary_narrow_iff` at designed distance three. |
| Checks on first and third powers · 68 | Covered | `Cslib.Code.mem_alternantCode_binary_narrow_iff`. |
| Double-error-correcting code · 68–70 | Covered | `Cslib.Code.sub_le_finrank_alternantCode_binary_narrow`, `Cslib.Code.le_minDist_alternantCode` give dimension at least n − 2m and distance at least 5. |
| Some decoder corrects two errors · 69–70 | Covered | `Cslib.Code.correctsErrors_iff`. |
| Locator quadratic for two errors · 69–70 | Covered | `Cslib.Code.sq_add_mul_add_eq_zero_iff_of_cubes`. |
| Decoder of Figure 3.1 · 69–71 | Covered | `Cslib.Code.doubleErrorDecode` with `Cslib.Code.doubleErrorDecode_eq_some_iff` and `Cslib.Code.doubleErrorDecode_eq_none_iff`. Operation counts are not covered. |
| Solving the quadratic by linear equations · 70, 89 | Open | |
| An infinite family of binary irreducible trinomials · 90 | Covered | `Cslib.irreducible_trinomial`. |
| Primitivity test · 91 | Covered | `orderOf_eq_of_pow_and_pow_div_prime`. |
| Characters of a cyclic group · 91 | Covered | `AddChar.zmod_intCast`, `AddChar.zmodAddEquiv`. |
| Characters of a finite abelian group · 91–92 | Partial | `CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity` gives the isomorphism. The explicit product form is not a public statement. |

The complexity statements cited in the notes were not audited.

## Errata

The Chapter 3 items in the author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
are already in this copy. The
[later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
have none for this chapter. Neither list mentions the corrections to Problems 3.14 and 3.29 above.
