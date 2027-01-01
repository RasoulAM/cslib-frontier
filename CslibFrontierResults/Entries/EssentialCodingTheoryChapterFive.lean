/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Foundations.Data.Code.AlternantEvaluation
import CslibFrontier.Foundations.Data.Code.BCHIndependence
import CslibFrontier.Foundations.Data.Code.BiasedProjections
import CslibFrontier.Foundations.Data.Code.ChineseRemainder
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Data.Code.HermitianCurve
import CslibFrontier.Foundations.Data.Code.HermitianEvaluation
import CslibFrontier.Foundations.Data.Code.MDSProjection
import CslibFrontier.Foundations.Data.Code.PolynomialRemainder
import CslibFrontier.Foundations.Data.Code.ReedSolomonBursts
import CslibFrontier.Foundations.Data.Code.ReedSolomonExpansion
import CslibFrontier.Foundations.Data.Code.ReedSolomonFingerprint
import CslibFrontier.Foundations.FieldTheory.Finite.AdjoinRoot
import CslibFrontier.Probability.PMF.IrreducibleSampling
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 5

The coverage audit in `results/guruswami-rudra-sudan-2025.md` also lists the reused results,
the source corrections, and the outstanding algorithmic costs.
-/

register_result "grs-quotient-field" where
  title := "Finite fields as polynomial quotients"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Theorem 5.1.7, Lemma 5.1.8, Corollary 5.1.10 and Exercise 5.6 (algebra only)",
      locator := "Chapter 5, pp. 96–97, 103" }]
  theorems := [
    Cslib.ForMathlib.AdjoinRoot.nonempty_algEquiv_adjoinRoot_iff,
    Cslib.ForMathlib.AdjoinRoot.range_modByMonicHom,
    Cslib.ForMathlib.AdjoinRoot.modByMonicHom_one,
    Cslib.ForMathlib.AdjoinRoot.modByMonicHom_mul,
    Cslib.ForMathlib.AdjoinRoot.modByMonicHom_inv]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Field isomorphism for irreducible moduli and arithmetic of canonical \
    representatives for monic moduli. Bit encoding and runtime remain open."

register_result "grs-irreducible-count" where
  title := "Counting monic irreducible polynomials"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Theorem 5.1.9",
      locator := "Chapter 5, p. 97" }]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.sum_mul_card_monicIrredOfDeg,
    Cslib.FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_bounds]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "For positive degree s, s times the count is between q^s/2 and q^s."

register_result "grs-irreducible-tests" where
  title := "Irreducibility tests and gcd counts"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.4 and Exercise 5.5 (normalized gcd for monic inputs)",
      locator := "Chapter 5, pp. 102–103" }]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.irreducible_quadratic_iff,
    Cslib.FieldTheory.OreStickelberger.irreducible_iff_properDivisorGcds,
    Cslib.FieldTheory.OreStickelberger.irreducible_iff_primeFactorGcds,
    Cslib.FieldTheory.OreStickelberger.two_pow_card_primeFactors_le_card_divisors]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Checks the unique binary irreducible quadratic. Counts gcd checks with a \
    full-degree remainder for the proper-divisor version."

register_result "grs-irreducible-sampling" where
  title := "Uniform rejection sampling of irreducible polynomials"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Algorithm 5.1.1 (corrected) and Corollary 5.1.11 (expected proposals only)",
      locator := "Chapter 5, p. 98" }]
  theorems := [
    Cslib.Probability.PMF.irreducibleStep_none_lt_one,
    Cslib.Probability.PMF.rejectionSample_irreducibleStep,
    Cslib.Probability.PMF.irreducibleStep_expected_trials_le]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Corrects the omitted divisor one. The unbounded loop takes at most twice the \
    degree in expected proposals. Bit complexity remains open."

register_result "grs-minimum-weight" where
  title := "Explicit minimum-weight evaluation words"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.2 (positive dimension)",
      locator := "Chapter 5, p. 102" }]
  theorems := [
    Cslib.Code.reedSolomon_nodal_mem_and_hammingNorm]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "The nodal witness requires positive dimension at most the length."

register_result "grs-systematic-interpolation" where
  title := "Systematic interpolation"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.7",
      locator := "Chapter 5, pp. 103–104" }]
  theorems := [
    Cslib.Code.systematic_reedSolomon]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "The evaluation map on interpolated messages has the original code as its \
    image."

register_result "grs-mds-projections" where
  title := "Unique extension on information sets"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 5.3.3 and Exercise 5.14(2–3) (field-valued projections)",
      locator := "Chapter 5, pp. 101–102, 106" }]
  theorems := [
    Cslib.Code.bijective_restrict_of_singleton_eq,
    Cslib.Code.not_surjective_restrict_of_card_le,
    Cslib.Code.exists_code_bijective_restrict]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "No linearity assumption for the bijection. A larger coordinate set exists \
    only below full dimension."

register_result "grs-evaluation-duals" where
  title := "Duality for full and nonzero evaluation sets"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 5.8 and 5.10(3–4)",
      locator := "Chapter 5, pp. 104–105" }]
  theorems := [
    Cslib.Code.orthogonal_reedSolomon_primitive,
    Cslib.Code.orthogonal_reedSolomon_fullField]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Dimension at most the length. The nonzero evaluation set has locators as dual \
    multipliers."

register_result "grs-bch-redundancy" where
  title := "Binary BCH checks and the redundancy bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.11 and Exercise 5.15 (corrected seed budget)",
      locator := "Chapter 5, pp. 105, 107" }]
  theorems := [
    Cslib.Code.alternantCode_eq_subfieldSubcode_reedSolomon,
    Cslib.Code.mem_binary_bch_three_iff,
    Cslib.Code.exists_binary_code_bch,
    Cslib.Code.pow_le_factorial_mul_pow_redundancy,
    Cslib.Code.exists_binary_uniform_projections]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Shortening permits n below 2^m. Exact projection counts use at most \
    floor(k/2) times ceil(log₂(n+1)) plus k mod 2 seed bits. The printed \
    budget fails at k = 1."

register_result "grs-subfield-multipliers" where
  title := "Changing multipliers between evaluation and parity checks"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.12 (multiplier change and part 3)",
      locator := "Chapter 5, p. 106" }]
  theorems := [
    Cslib.Code.exists_equiv_subfieldSubcode_grs,
    Cslib.Code.card_mem_subfieldSubcode_grs_le]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "The multiplier bijection transfers the finite alternant bounds. No asymptotic \
    rate limit is asserted."

register_result "grs-independent-bits" where
  title := "Independent bits by expansion"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.14(3)",
      locator := "Chapter 5, p. 106" }]
  theorems := [
    Cslib.Code.exists_binary_expansion,
    Cslib.Code.le_pow_mul_binary_expansion_width]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Exact finite fiber counts. A basis gives uniform samples from the linear \
    source."

register_result "grs-dyadic-bias" where
  title := "Dyadic bias by membership testing"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.14(4)",
      locator := "Chapter 5, pp. 106–107" }]
  theorems := [
    Cslib.Code.natCard_allTrue_blocks,
    Cslib.Code.exists_dyadic_biased_projections]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Finite uniform seeds give exact joint preimage counts for dyadic biases."

register_result "grs-multiple-bursts" where
  title := "Correction of several bursts"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.16",
      locator := "Chapter 5, p. 107" }]
  theorems := [
    Cslib.Code.burstErrors_one_iff,
    Cslib.Code.CorrectsErrors.correctsBursts,
    Cslib.Code.exists_correctsBursts_of_quarter,
    Cslib.Code.exists_correctsBursts_of_reedSolomon,
    Cslib.Code.eventually_exists_correctsBursts]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Union of at most s intervals of width t. The large-length bound uses padding \
    and the threshold εt ≥ 4 ceil(log₂ n)."

register_result "grs-residue-distance" where
  title := "Weighted and ordinary distance of Chinese remainder codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.17",
      locator := "Chapter 5, pp. 107–108" }]
  theorems := [
    Cslib.Code.prod_lt_mul_prod_ne_mod,
    Cslib.Code.le_hammingDist_mod]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Compares natural residues, multiplying through by the message bound to avoid \
    rounding."

register_result "grs-derivative-codes" where
  title := "Iterated derivatives and derivative codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 5.18–5.19",
      locator := "Chapter 5, pp. 108–109" }]
  theorems := [
    Cslib.Code.iterate_derivative_eq_factorial_smul,
    Cslib.Code.iterate_derivative_eq_zero_of_char_le,
    Cslib.Code.pow_dvd_iff_iterate_derivative_eq_zero,
    Cslib.Code.card_iterate_derivative_zeros_le,
    Cslib.Code.mem_derivativeCode,
    Cslib.Code.derivativeCode_parameters]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Ordinary derivatives through order m minus one recover multiplicities when m \
    is at most the characteristic."

register_result "grs-polynomial-remainders" where
  title := "Polynomial remainder codes and folded evaluations"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.20 (corrected) and 5.21 (derivative order below characteristic)",
      locator := "Chapter 5, pp. 109–110" }]
  theorems := [
    Cslib.Code.frsEval_parameters,
    Cslib.Code.polynomialRemainder_parameters,
    Cslib.Code.polynomialRemainder_eq_reedSolomon,
    Cslib.Code.polynomialRemainder_eq_derivativeCode,
    Cslib.Code.polynomialRemainder_eq_frsEval]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "All folded evaluation points must be distinct, including within blocks. The \
    printed disjointness condition alone is insufficient. The derivative \
    identification requires invertible factorials."

register_result "grs-hermitian-points" where
  title := "Point count and irreducibility of the Hermitian curve"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.22 (application) and Exercise 5.23(1–2)",
      locator := "Chapter 5, pp. 110–111" }]
  theorems := [
    Cslib.Code.natCard_hermitianCurve,
    Cslib.Code.irreducible_hermitianCurve]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Quadratic extension of any finite field for the count. The equation is monic \
    in the first variable up to sign."

register_result "grs-hermitian-evaluation" where
  title := "Hermitian code parameters from affine Bézout"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.23(3–6) (conditional on affine Bézout, corrected dimension range)",
      locator := "Chapter 5, p. 111" }]
  theorems := [
    Cslib.Code.le_hammingNorm_hermitian_of_bezout,
    Cslib.Code.finrank_hermitianMessage,
    Cslib.Code.hermitian_parameters_of_bezout]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Assumes the general affine Bézout bound permitted in part 3. Uses triangular \
    coefficient arrays, q ≤ l+1 for the count and positive designed distance \
    for injectivity. Here q denotes the base field size."

register_result "grs-streaming-fingerprints" where
  title := "One-sided fingerprints for field updates and evaluation words"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 5.24 (algebraic fingerprint bounds only)",
      locator := "Chapter 5, p. 112" }]
  theorems := [
    Cslib.Code.update_fingerprint,
    Cslib.Code.syndromeFactor_eq,
    Cslib.Code.reedSolomon_fingerprint]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer fivesource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25350#issuecomment-8269068584."
  scope := "Counts failing seeds in an extension field. A field at least three times the \
    checked vector length suffices. Machine time, space and extension \
    construction remain open."
