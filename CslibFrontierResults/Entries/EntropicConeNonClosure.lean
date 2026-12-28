/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.EntropicConeNonClosure

/-! # Collected results: Non-closure of `EntropicRegion`, conditional Ingleton, and group density -/

open Cslib.Probability.PMF in
register_result "entropic-region-non-closure" where
  title := "Non-closure of the entropic region Γ*_n ⊂ closure(Γ*_n) for all n ≥ 3"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    entropic_xor3_eq_logb_nat,
    entropicRegion_ssubset_almostEntropic
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Lean statements in EntropicConeNonClosure.lean:156 and :255 are internally clean and \
    non-vacuous, but ZhangYeung1997 (IEEE TIT, doi:10.1109/18.641561) is paywalled and could not \
    be inspected directly. Not yet verified."
  scope := "Finite-alphabet random variables modeled as PMF (∀ i : Fin n, α i) over \
    Cslib.Probability.PMF. Proves that any entropic vector whose restriction to three coordinates \
    matches the pairwise-independent XOR profile (h{i} = h{j} = h{k} = c and all pairs/triple \
    have entropy 2c) must satisfy c = log₂ m for some positive integer m, and concludes that \
    (1 / 2) • h_XOR3 ∈ AlmostEntropicCone n \\ EntropicRegion n for all n ≥ 3. The paywalled \
    ZhangYeung1997 IEEE TIT PDF was not inspected locally."

open Cslib.Probability.PMF in
register_result "conditional-ingleton-not-relaxable" where
  title := "Kaced–Romashchenko essentially conditional Ingleton inequality (I5') for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := KacedRomashchenko2013,
      theorem := "Section III-B, Corollary 1, (I5') and Section IV-A, Claim 5, eq. (9) \
        (up to the A ↔ B symmetry of □_{AB,CD})",
      locator := "arXiv:1207.5742v4, §III-B Corollary 1 (I5') p. 8 and §IV-A Claim 5 eq. (9) \
        p. 11" }
  ]
  theorems := [
    ingleton_of_condMutualInfo_eq_zero,
    ingleton_condMutualInfo_not_relaxable
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against KacedRomashchenko2013 primary PDF arXiv:1207.5742v4 \
    (https://arxiv.org/pdf/1207.5742v4, SHA-256 3f5baa37, §III-B Cor. 1 (I5') p. 8 and §IV-A \
    Claim 5 eq. (9) p. 11 — the (I5') case of §IV Thm. 3 p. 9) and Lean declarations ingletonExpr, \
    ingleton_of_condMutualInfo_eq_zero, and ingleton_condMutualInfo_not_relaxable. Confirmed \
    exact equivalence with paper's (I5') (I(B:C|D) = I(C:D|B) = 0 ⇒ □_{AB,CD} ≥ 0) under the \
    A ↔ B symmetry of □_{AB,CD} = ingletonExpr h C D A B. IEEE TIT 2013 journal pagination was \
    not inspected directly."
  scope := "Finite-alphabet random variables over Cslib.Probability.PMF for all n ≥ 4. Proves \
    both the positive conditional inequality (I5') on AlmostEntropicCone n (derived from \
    matusFirst_ineq_almostEntropic as s → ∞) and the full non-relaxability theorem for \
    all real multipliers l₁, l₂ ∈ ℝ via the explicit 4-atom binary distribution from Claim 5 as \
    ε → 0⁺. Other conditional inequalities in KacedRomashchenko2013 are outside the scope of this \
    PR."

open Cslib.Probability.PMF in
register_result "chan-yeung-group-density" where
  title := "Chan–Yeung density of the group-characterizable cone and linear-inequality equivalence"
  topic := "probability"
  sources := [
    { paper := ChanYeung2002,
      theorem := "Section IV, Theorem 4.1 and Corollary 4.1 (convex closure con̄(Υ_n) = Γ̄*_n, \
        formalized via closure(cone(Υ_n))) and Section V, eqs. (20)–(25) (equivalence of linear \
        information inequalities and linear group-index inequalities)",
      locator := "IEEE Trans. Inf. Theory 48(7):1992–1995 (2002), MIT 6.454 PDF \
        (mit.edu/~6.454/www_fall_2002/dslun/chan_yeung.pdf), §IV Theorem 4.1 pp. 1993–1994 \
        (PDF pp. 2–3), Corollary 4.1 p. 1994 (PDF p. 3), and §V eqs. (20)–(25) p. 1994 (PDF p. 3)" }
  ]
  theorems := [
    entropicRegion_approx_groupCharacterizable,
    closure_cone_groupCharacterizable_eq_almostEntropic,
    linear_ineq_groupCharacterizable_iff_almostEntropic,
    linear_ineq_groupCharacterizable_iff_entropic
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against ChanYeung2002 printed IEEE TIT PDF \
    (https://www.mit.edu/~6.454/www_fall_2002/dslun/chan_yeung.pdf, SHA-256 948f6714, §IV \
    Thm. 4.1 pp. 1993–1994, Cor. 4.1 p. 1994, §V eqs. (20)–(25) p. 1994; Lemma 4.1 p. 1993 is an \
    external Method-of-Types Stirling estimate omitted from sources) and \
    Lean declarations GroupCharacterizableRegion, entropicRegion_approx_groupCharacterizable, \
    closure_cone_groupCharacterizable_eq_almostEntropic, \
    linear_ineq_groupCharacterizable_iff_almostEntropic, and \
    linear_ineq_groupCharacterizable_iff_entropic. Note Cor. 4.1 states convex closure \
    con̄(Υ_n) = Γ̄*_n, equivalent to closure(cone(Υ_n)) since 0 ∈ Υ_n and Υ_n is closed under \
    positive integer multiples. Confirmed faithful."
  scope := "Finite-alphabet random variables and finite-group subgroup-index entropy vectors \
    GroupCharacterizableRegion n over Cslib.Probability.PMF for all n : ℕ. Proves \
    entropicRegion_approx_groupCharacterizable using coordinate stabilizers in Equiv.Perm (Fin N) \
    acting on empirical type classes with self-contained Method-of-Types bounds, derives \
    closure(cone(Υ_n)) = AlmostEntropicCone n, and establishes the one-to-one equivalence between \
    linear inequalities valid on GroupCharacterizableRegion n, EntropicRegion n, and \
    AlmostEntropicCone n."
