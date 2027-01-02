# Roth (2006), Chapter 6 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 6, *Decoding of Reed–Solomon codes*, printed pp. 183–217.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.007).
The chapter PDF used for this audit has SHA-256
`f894bd8c555d75d4348793d6f9e8201c1048c32468684a52d7d766b1d417645e`.

All eleven numbered results, both worked examples and all seventeen problems have Lean routes
below. The circuits of Figures 6.3 and 6.4 have no Lean model. The [Lean registry](../CslibFrontierResults/Entries/RothChapterSix.lean) records the
problems, and the numbered results have entries by topic.

Names below are in `Cslib.Code` unless qualified. `BM` abbreviates
`Cslib.Code.BerlekampMasseyBCHForney`. Lean uses `r = d - 1` checks. Row `i + 1` of
`Cslib.PolynomialEuclid.row` is row `i` of Figure 6.1. The degree of the zero polynomial is `⊥`.

## Numbered results

| Item · page | Result | Lean route |
|---|---|---|
| Proposition 6.1 · 188 | Solutions of the key equation. | `grs_key_solutions`, with the independent degree bounds of the author's correction to (6.8). |
| Lemma 6.2 · 192 | Bézout and degree identities. | `Cslib.PolynomialEuclid.bezout` and `Cslib.PolynomialEuclid.degree_identity`. |
| Proposition 6.3 · 192–193 | Reduced solutions occur as rows. | `Cslib.PolynomialEuclid.exists_approximation`, including the case of a zero remainder. |
| Proposition 6.4 · 193–194 | The row is the first below half the degree. | `Cslib.PolynomialEuclid.approximation_at_half` and `Cslib.PolynomialEuclid.stopIndex_spec`. |
| Corollary 6.5 · 194 | Euclid's algorithm solves the key equation. | `grs_keySolvers`. |
| Proposition 6.6 · 197 | A least-order recurrence is coprime, and unique when its order is at most `N / 2`. | `BM.RecurrencePair.IsMinimal.isCoprime` and `BM.RecurrencePair.IsMinimal.lt_order_of_ne`. |
| Lemma 6.7 · 199–200 | Lower bound on the recurrence order. | `BM.RecurrencePair.minimum_order_lower_bound`. |
| Lemma 6.8 · 200–201 | Every computed pair is a recurrence. | The first part of `BM.RecurrencePair.run_isMinimal`. |
| Lemma 6.9 · 202 | Upper bound on the computed orders. | `BM.RecurrencePair.run_order_succ` gives the exact update. |
| Proposition 6.10 · 203 | The computed orders are least. | `BM.RecurrencePair.run_isMinimal` and `BM.RecurrencePair.run_order_succ`. |
| Corollary 6.11 · 203 | The output has least order. | `BM.RecurrencePair.run_isMinimal`. |

## Worked examples and main text

| Item · page | Lean route |
|---|---|
| Syndrome and (6.1)–(6.3) · 184–185 | `BM.bchSyndromePrefix`, whose coefficients are the syndrome entries. `grs_key_equation` uses the received word and shows that only the error word matters. |
| Example 6.1 · 184 | `BM.bmForneyDecode_eq_of_mem_cyclicCodeOfGen` decodes words given by consecutive roots, with these locators and multipliers. The exponent `b` is a natural number, which is enough because the locator has finite order. |
| Key equation (6.4)–(6.6) · 186 | `grs_key_equation`. `BM.bchLocatorOn_eval_inv_eq_zero_iff` identifies the roots of the locator. |
| Linear system (6.7) · 187–189 | `grs_locator_dvd_iff` shows that the last rows hold exactly for the multiples of the locator within the degree bound. Gaussian elimination is not modelled. |
| Power series · 189–190 | Mathlib's `PowerSeries.coeff_mul`, `PowerSeries.isUnit_iff_constantCoeff` and `PowerSeries.coeff_inv`. Divisibility by `x ^ t` needs zero coefficients for `i < t`, where the book prints `i ≤ t`. Mathlib's `PowerSeries.X_pow_dvd_iff` has the strict bound. |
| Example 6.2 · 190 | Mathlib's `PowerSeries.mk_one_mul_one_sub_eq_one` after applying the ring homomorphism `PowerSeries.rescale β`. There is no separate statement. |
| Infinite syndrome (6.11)–(6.13) · 190 | `grsErrorPair_powerSeries`. |
| Forney's algorithm · 194–195 | `grs_forney`. |
| Figure 6.2 · 195 | `grsForneyErrors_eq` for the error values. `Cslib.Query.grsDecodeEuclid_spec` and `Cslib.Query.grsDecodeBM_spec` give the whole decoder with bounds on field operations. |
| Decoding alternant codes · 197 | `BM.bmForneyDecode_eq_of_mem_cyclicCodeOfGen` for codes given by roots in an extension field. In general the theorems above apply in the extension field, since an alternant codeword is a codeword of the underlying code. |
| Recurrence (6.19) · 197 | `BM.RecurrencePair.IsRecurrence` is the congruence. `BM.RecurrencePair.IsMinimal.order_eq_length` identifies the least order with the shortest register length. |
| Figure 6.5 · 200 | `BM.RecurrencePair.run`. `grs_keySolvers` shows that its last pair is the locator and the evaluator. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 6.1 · 204 | Covered | `exists_grs_syndrome_ne_zero`, `exists_support_grs_syndrome_eq_zero` and `grs_syndrome_of_single`. |
| 6.2 · 205 | Covered | An example in `CslibFrontierTests/Code.lean` computes the syndrome `(ξ³+ξ²+ξ+1, ξ³+1, ξ³+ξ², ξ)`, the locator `1 + (ξ³+1)x + ξ³x²` and the evaluator `(ξ³+ξ²+ξ+1) + (ξ²+ξ+1)x`. |
| 6.3 · 205 | Covered | Part 1 is `mem_alternantCode_binary_narrow_iff` at designed distance 5. Part 2 is `BM.sum_mul_pow_two_mul`. Parts 3–4 are `grsErrorPair_binary_two`. |
| 6.4 · 205 | Covered | `grsErrorPair_binary` and `isSquare_grsErrorPair_binary`. |
| 6.5 · 206 | Covered | Mathlib's `IsDomain` instance for power series. |
| 6.6 · 206 | Covered | Mathlib's `PowerSeries.isUnit_iff_constantCoeff` and `PowerSeries.coeff_inv`. |
| 6.7 · 206 | Covered | A short derivation from Mathlib, as in Example 6.2. |
| 6.8 · 206 | Covered | Mathlib's `Function.IsPeriodicPt.minimalPeriod_dvd` with `Cslib.LinearRecurringSeq.isPeriodicPt_shift_iff` gives part 1. `Cslib.LinearRecurringSeq.periodic_iff_X_pow_sub_one_mul` gives part 2. |
| 6.9 · 206 | Covered | `Cslib.isLeast_orderOf_root` gives part 1. `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf_of_mul_eq` and `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_degree_lt` with numerator 1 give part 2. |
| 6.10 · 207 | Covered, corrected | `Cslib.PolynomialEuclid.exists_mul_approximation`. The added hypothesis `deg r < deg a` holds whenever `t ≠ 0`. It is needed, since `t = 0` and `r = a` satisfy the printed conditions. |
| 6.11 · 207–208 | Covered | `grs_modifiedSyndrome_eq_zero_iff` and `grs_evaluatorOn_eq_zero_iff` give parts 1 and 3. `BM.isCoprime_bchLocatorOn_bchEvaluatorOn` and `BM.bchEvaluatorOn_eq_zero_or_natDegree_lt` give parts 2 and 4, with `BM.bchLocatorOn_natDegree` for the degree of the locator. `BM.bch_key_equation_dvd_on` is part 5 after multiplication by the locator. `grs_errorErasure_euclid` gives parts 6 and 7. |
| 6.12 · 208–209 | Covered | `Cslib.Code.dvd_sub_mul_grsResidueColumn` gives the inverses behind part 1, which has no single statement: it follows from the definition of `grsResidueSyndrome` and `grsResidueSyndrome_add`. `degree_grsResidueSyndrome_lt` bounds the degree of `Z_f`. `isCoprime_grsResidueEvaluator`, `degree_grsResidueEvaluator_lt`, `grsResidue_key`, `grsResidueSyndrome_add`, `grsResidue_euclid`, `eval_grsResidueEvaluator` and `coeff_grsResidueSyndrome_X_pow` give parts 2–5. |
| 6.13 · 210–214 | Covered | Part 1 is `WelchBerlekamp.parityCheckCode_neg_nodalWeight`. Parts 2–4 have no statement of their own. Part 2 is that `y - ỹ` is the re-encoded codeword. In part 3 the closest codeword is `ĉ = c - c̃`: subtracting `c̃` preserves distances and the code, so `eq_of_hammingDist_le_reedSolomon` applies to `ỹ`. In part 4, `ỹ j = u (α j) - ũ (α j)` is `y j = u (α j)` after cancelling `ũ (α j)`. `WelchBerlekamp.exists_isFeasible` gives part 5, `WelchBerlekamp.IsFeasible.eval_mul_add_eq_zero` part 6, `WelchBerlekamp.IsFeasible.mul_nodal_compl_eq` part 7, `WelchBerlekamp.IsFeasible.nodal_dvd` part 8, `WelchBerlekamp.minimal_feasible_iff` and `WelchBerlekamp.IsFeasible.degree_lt_degree` part 9, `WelchBerlekamp.IsFeasible.nodal_dvd_mul_sub` part 10, `WelchBerlekamp.isFeasible_row`, `WelchBerlekamp.IsFeasible.exists_eq_mul_row` and `WelchBerlekamp.exists_eq_C_mul_row` part 11, `WelchBerlekamp.dvd_and_dvd_iff_dvd_nodal` part 12, and `WelchBerlekamp.error_eq_of_notMem` and `WelchBerlekamp.error_eq_of_mem` parts 13 and 14. |
| 6.14 · 214 | Covered | `Cslib.LinearRecurringSeq.recurrence_iff_mul_eq` gives parts 1 and 2, and `Cslib.LinearRecurringSeq.card_recurrence` gives part 3. The recurrence in part 1 has a stray `= 0` in print. |
| 6.15 · 214 | Covered | This is Proposition 6.6. |
| 6.16 · 214–215 | Covered | Part 1 is `BM.RecurrencePair.existsUnique_isCoprime_isRecurrence` and part 2 is `BM.RecurrencePair.IsRecurrence.isMinimal`. `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_of_mul_eq`, `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf_of_mul_eq` and `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_degree_lt` give parts 3 and 4. |
| 6.17 · 215 | Covered | `grs_earlyStopping`. |

These parts of the text have no Lean statement: the circuits of Figures 6.3 and 6.4 (pp. 195–198),
the asymptotic operation counts and fast algorithms cited in the notes (pp. 215–217), and the
two-round decoder for singly-extended codes (p. 216). Problem 6.12 with an irreducible polynomial
also decodes singly-extended codes with at least two checks.
