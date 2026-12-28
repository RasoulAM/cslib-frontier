/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin

/-!
# Collected results: Ore–Moore determinants, normal bases, Rabin, and Stickelberger–Swan
-/

register_result "ore-moore-determinant-and-linearized-vanishing" where
  title := "Ore–Moore determinant formula and linearized subspace vanishing polynomials"
  topic := "coding theory"
  sources := [
    { paper := Ore1933, theorem := unverified, locator := unverified },
    { paper := LidlNiederreiter1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.det_oreMooreMatrix,
    Cslib.FieldTheory.OreStickelberger.linearIndependent_iff_det_oreMooreMatrix_ne_zero,
    Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly_spec
  ]
  corollaries := [
    Cslib.FieldTheory.OreStickelberger.eval_subspaceVanishingPoly_linear,
    Cslib.FieldTheory.OreStickelberger.card_image_eval_subspaceVanishingPoly
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    inspected all 5 declarations and definitions in MooreAndLinearized.lean with no internal Lean \
    defects found, but neither cited source (Ore1933 gated by AMS anti-bot check / JSTOR paywall; \
    LidlNiederreiter1997 paywalled) could be retrieved for direct verification. Not yet verified."
  scope := "Proves the Moore determinant factorization over finite-field extensions L / K \
    (det_oreMooreMatrix), the K-linear independence criterion via nonvanishing Moore \
    determinant (linearIndependent_iff_det_oreMooreMatrix_ne_zero), and the q-linearized \
    vanishing polynomial of any finite-dimensional K-subspace W ≤ L (subspaceVanishingPoly_spec). \
    Historical attribution also includes E. H. Moore (1896)."

register_result "hensel-ore-normal-basis-count" where
  title := "Hensel–Ore count of normal basis generators via the polynomial Euler totient"
  topic := "coding theory"
  sources := [
    { paper := Ore1933, theorem := unverified, locator := unverified },
    { paper := LidlNiederreiter1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.card_normalBasisElems_eq_polyEulerTotient,
    Cslib.FieldTheory.OreStickelberger.card_normalBasisElems_char_pow
  ]
  corollaries := [
    Cslib.FieldTheory.OreStickelberger.polyEulerTotient_mul_coprime,
    Cslib.FieldTheory.OreStickelberger.polyEulerTotient_irred_pow
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    inspected all 4 declarations and definitions in NormalBasis.lean with no internal Lean defects \
    found, but neither cited source (Ore1933 gated by AMS anti-bot check / JSTOR paywall; \
    LidlNiederreiter1997 paywalled) could be retrieved for direct verification. Not yet verified."
  scope := "For a finite-field extension L / K of degree n, proves that the number of normal \
    basis elements equals Φ_q(X^n - 1) (card_normalBasisElems_eq_polyEulerTotient), with the \
    closed form q^(n-1)(q - 1) when n = p^k (card_normalBasisElems_char_pow). Historical \
    attribution also includes K. Hensel (1888)."

register_result "gauss-moebius-and-rabin-irreducibility" where
  title := "Gauss–Möbius irreducible polynomial count and Rabin's irreducibility test"
  topic := "coding theory"
  sources := [
    { paper := Rabin1980b, theorem := unverified, locator := unverified },
    { paper := LidlNiederreiter1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_eq_sum_moebius,
    Cslib.FieldTheory.OreStickelberger.rabin_irreducible_iff
  ]
  corollaries := [
    Cslib.FieldTheory.OreStickelberger.X_pow_card_pow_sub_X_eq_prod
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    inspected GaussRabin.lean with zero internal Lean defects. Retrieved Rabin preprint \
    MIT/LCS/TR-213 (Jan 1979, SHA-256 6f2bd82a), whose §1 Lemma 1 (printed pp. 7-8 / PDF pp. \
    11-12) verifies rabin_irreducible_iff (generalized from Z_p to finite field F), but TR-213 \
    does not contain the Gauss-Moebius inversion identity mul_card_monicIrredOfDeg_eq_sum_moebius \
    or X_pow_card_pow_sub_X_eq_prod, and LidlNiederreiter1997 / published SIAM Rabin1980b are \
    paywalled. Not yet verified."
  scope := "Proves the Gauss–Möbius inversion identity n · I_q(n) = ∑_{d | n} μ(n/d) q^d for \
    monic irreducibles over a finite field F and Rabin's algebraic irreducibility criterion \
    f ∣ (X^(q^n) - X) and ∀ p prime ∣ n, IsCoprime f (X^(q^(n/p)) - X) (rabin_irreducible_iff, \
    algebraic characterization without runtime analysis)."

register_result "stickelberger-carlitz-swan-finite-field-factorization" where
  title := "Stickelberger, Carlitz–Stickelberger mod 8, and Swan binary trinomial factorization"
  topic := "coding theory"
  sources := [
    { paper := Swan1962,
      theorem := "Section 2 Corollary 1, Corollary 3 (integer-lift specialization), and Example \
        (8 ∣ n binary trinomial specialization); Section 4 Theorem 2 and Corollary 5",
      locator := "Pacific J. Math. 12(3) (MSP open PDF pjm-v12-n3-p27-s.pdf, SHA-256 db8a7349), \
        §2 printed pp. 1101–1103 (PDF pp. 4–6) and §4 printed pp. 1105–1106 (PDF pp. 8–9)" }
  ]
  theorems := [
    Cslib.FieldTheory.OreStickelberger.stickelberger_parity_iff,
    Cslib.FieldTheory.OreStickelberger.carlitz_stickelberger_mod_eight,
    Cslib.FieldTheory.OreStickelberger.swan_zmod_two_trinomial_iff,
    Cslib.FieldTheory.OreStickelberger.swan_not_irreducible_trinomial_of_eight_dvd
  ]
  corollaries := [
    Cslib.FieldTheory.OreStickelberger.discr_trinomial_general,
    Cslib.FieldTheory.OreStickelberger.discr_trinomial
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked monicIrredFactorCount, \
    swanSquarefreeEvenFactors, all four primary theorems, and both trinomial-discriminant \
    corollaries against Swan1962 MSP open PDF \
    (https://msp.org/pjm/1962/12-3/pjm-v12-n3-p27-s.pdf, 11 PDF pp., SHA-256 db8a7349): §2 \
    Cor. 1 (p. 1101 / PDF p. 4), Cor. 3 (p. 1102 / PDF p. 5), Example (pp. 1102–1103 / PDF \
    pp. 5–6), and §4 Thm. 2 & Cor. 5 with reciprocal-trinomial remark (pp. 1105–1106 / PDF \
    pp. 8–9)."
  scope := "Proves Stickelberger's discriminant parity criterion over odd-characteristic finite \
    fields (stickelberger_parity_iff, Swan 1962 Cor. 1; historically Stickelberger 1897), the \
    mod-8 integer-lift discriminant criterion over 𝔽₂ (carlitz_stickelberger_mod_eight, Swan \
    1962 Cor. 3 — stated there for monic lifts over the 2-adic integers ℤ₂, specialized here to \
    monic integer lifts f : Polynomial ℤ; historically Carlitz 1953), the trinomial discriminant \
    formula (Swan 1962 Thm. 2), and Swan's binary trinomial parity and 8 ∣ n reducibility \
    theorems (swan_zmod_two_trinomial_iff, swan_not_irreducible_trinomial_of_eight_dvd, Swan \
    1962 Cor. 5 with the p. 1106 reciprocal reduction x^n + x^(n-k) + 1 for odd n, odd k, and \
    §2 Example specialized to binary trinomials x^(8k) + x^m + 1 over ZMod 2 rather than general \
    f(x)^8 + x^m over arbitrary characteristic-2 finite fields)."
