/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
import CslibFrontier.GameTheory.PredictionMarket.LMSR

/-!
# Collected results: proper scoring rules and Hanson's LMSR
-/

register_result "savage-proper-scoring-rule-characterization" where
  title := "Savage / Gneiting-Raftery characterization of proper and strictly proper scoring rules"
  topic := "game theory"
  sources := [
    { paper := GneitingRaftery2007,
      theorem := "Theorem 1, Section 2.2 Eq. (7), and Theorem 2 (McCarthy, Savage)",
      locator := "JASA 102(477), March 2007, Section 2.1 p. 361, Section 2.2 p. 361 \
        (Fig. 1 p. 364), Section 3.1 p. 362" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.isProperOn_iff_exists_savage,
    Cslib.GameTheory.PredictionMarket.isStrictlyProperOn_iff_exists_savage,
    Cslib.GameTheory.PredictionMarket.isProperOn_savageScoringRule_of_convexOn,
    Cslib.GameTheory.PredictionMarket.isStrictlyProperOn_savageScoringRule_of_strictConvexOn,
    Cslib.GameTheory.PredictionMarket.savageScoringRule_score_gap_eq_bregmanDivergence
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GneitingRaftery2007 (JASA 102(477), March 2007, Section 2.1 Theorem 1 and Section 2.2 Eq. \
    (7) p. 361, Fig. 1 p. 364, Section 3.1 Theorem 2 p. 362): all five theorems faithfully match \
    the real-valued Savage/Gneiting-Raftery characterization and Bregman divergence gap on convex \
    subsets P of probSimplex Ω; fixed scope type typo g : (Ω → ℝ) → Ω → ℝ and populated verified \
    GneitingRaftery2007 locators. Paywalled historical credit omitted from sources: Savage1971 \
    (JASA 66(336):783-801). Pinned source: \
    https://sites.stat.washington.edu/raftery/Research/PDF/Gneiting2007jasa.pdf (SHA-256 \
    d31a0c5f0ae8fec1)."
  scope := "Finite outcome space Ω and real-valued scoring rules on any convex subset P of the \
    probability simplex probSimplex Ω (where real-valued finiteness on P discharges \
    Gneiting-Raftery's regularity condition; historical credit: Savage 1971). Characterization is \
    stated in terms of (strictly) convex potentials G : (Ω → ℝ) → ℝ and (strict) subgradient maps \
    g : (Ω → ℝ) → Ω → ℝ, together with differentiable sufficiency via Fréchet derivatives within \
    P and exact Bregman divergence gap."

register_result "nrtv-quadratic-scoring-rule" where
  title := "Strict propriety and sharp range bounds of the quadratic (Brier) scoring rule"
  topic := "game theory"
  sources := [
    { paper := FriedmanResnickSami2007,
      theorem := "Exercise 27.7",
      locator := "Chapter 27, p. 697 (see also §27.4.2, pp. 686–687)" },
    { paper := GneitingRaftery2007,
      theorem := "Section 3.1, Example 1 (quadratic or Brier score)",
      locator := "JASA 102(477), 2007, Section 3.1, Example 1, pp. 362-363" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.isStrictlyProper_quadraticScore,
    Cslib.GameTheory.PredictionMarket.isStrictlyProper_brierScore,
    Cslib.GameTheory.PredictionMarket.quadraticScore_bounds
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    FriedmanResnickSami2007 (CUP 2007, Ch. 27, Exercise 27.7 p. 697 and Section 27.4.2 Def. 27.1 \
    p. 686) and GneitingRaftery2007 (JASA 102(477), 2007, Section 3.1 Example 1, pp. 362-363): all \
    three theorems faithfully formalize strict propriety of the quadratic and Brier scores on \
    arbitrary finite simplices and sharp [-1, 1] bounds. Brier1950 (MWR 78(1), pp. 1-3) was not \
    retrieved (AMS HTTP 405) and remains unverified. Uninspected historical credit omitted from \
    sources: Brier1950. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); \
    https://sites.stat.washington.edu/raftery/Research/PDF/Gneiting2007jasa.pdf (SHA-256 \
    d31a0c5f0ae8fec1)."
  scope := "Any finite outcome type Ω on the full closed simplex probSimplex Ω. Exercise 27.7 \
    states the 2-event affine form a + b * quadraticScore without writing b > 0; here \
    quadraticScore and brierScore are proved strictly proper on arbitrary finite Ω with [-1, 1] \
    range bounds (giving [a - b, a + b] and strict propriety for b > 0 via \
    ScoringRule.IsStrictlyProperOn.affine)."

register_result "nrtv-logarithmic-scoring-rule" where
  title := "Strict propriety of the logarithmic scoring rule (full simplex via EReal, \
    open simplex over ℝ)"
  topic := "game theory"
  sources := [
    { paper := GneitingRaftery2007,
      theorem := "Section 3.1, Definition 2 and Example 3 (strict propriety of the logarithmic \
        scoring rule on the finite simplex)",
      locator := "JASA 102(477), 2007, §3.1, Definition 2 and Example 3, pp. 362–363 \
        (quasi-integrability convention §2.1, p. 360)" },
    { paper := FriedmanResnickSami2007,
      theorem := "Definition 27.1 and Section 27.4.2 (strictly proper scoring rules and \
        worked two-outcome logarithmic example)",
      locator := "Chapter 27, §27.4.2, pp. 686–687" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.isStrictlyProper_elogScore,
    Cslib.GameTheory.PredictionMarket.logScore_expectedScore_lt,
    Cslib.GameTheory.PredictionMarket.isStrictlyProperOn_openProbSimplex_logScore
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GneitingRaftery2007 (JASA 102(477), 2007, Section 2.1 p. 360 and Section 3.1 Definition 2 and \
    Example 3 pp. 362-363) and FriedmanResnickSami2007 (CUP 2007, Ch. 27, Section 27.4.2 \
    Definition 27.1 and pp. 686-687): all three theorems faithfully formalize strict propriety of \
    the logarithmic scoring rule on the full simplex (via EReal) and open simplex (over Real). \
    Pinned sources: https://sites.stat.washington.edu/raftery/Research/PDF/Gneiting2007jasa.pdf \
    (SHA-256 d31a0c5f0ae8fec1); \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608)."
  scope := "Any finite outcome type Ω. The extended-real logarithmic scoring rule elogScore \
    (mapping p ω ≤ 0 to ⊥ = -∞ in EReal, matching GneitingRaftery2007 §3.1 Definition 2 and \
    Example 3, pp. 362–363, where the finite-simplex categorical logarithmic rule assigns -∞ to \
    zero-probability reports) is proved strictly proper on the full closed probability simplex \
    probSimplex Ω (isStrictlyProper_elogScore); elogScore never takes ⊤, so its EReal expected \
    scores satisfy Gneiting–Raftery's §2.1 (p. 360) quasi-integrability convention unconditionally \
    (avoiding EReal.bot_add's ⊤ + ⊥ = ⊥ totalization). Its real-valued specialization logScore \
    (where Lean's Real.log 0 = 0 is anti-proper at zero-probability reports) is proved strictly \
    proper on openProbSimplex Ω (isStrictlyProperOn_openProbSimplex_logScore) and whenever \
    supp(q) ⊆ supp(p) on probSimplex Ω (logScore_expectedScore_lt); FriedmanResnickSami2007 \
    (§27.4.2, pp. 686–687) supplies Definition 27.1 and a worked two-outcome first-order argument \
    on strictly positive posteriors."

register_result "gneiting-raftery-spherical-scoring-rule" where
  title := "Strict propriety of the spherical scoring rule"
  topic := "game theory"
  sources := [
    { paper := GneitingRaftery2007,
      theorem := "Section 3.1, Example 2 (spherical score, alpha = 2)",
      locator := "JASA 102(477), 2007, Section 3.1, Example 2, pp. 362-363" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.isStrictlyProper_sphericalScore
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GneitingRaftery2007 (JASA 102(477), 2007, Section 3.1, Example 2, pp. 362-363): \
    isStrictlyProper_sphericalScore faithfully formalizes strict propriety of the traditional \
    spherical scoring rule (alpha = 2) on the full closed finite probability simplex. Pinned \
    source: https://sites.stat.washington.edu/raftery/Research/PDF/Gneiting2007jasa.pdf (SHA-256 \
    d31a0c5f0ae8fec1)."
  scope := "Any finite outcome type Ω on the full closed simplex probSimplex Ω."

register_result "nrtv-hanson-lmsr-market-maker" where
  title := "Hanson's LMSR: softmax gradient, MSR equivalence, and bounded worst-case loss"
  topic := "game theory"
  sources := [
    { paper := PennockSami2007,
      theorem := "Section 26.4.1 (Hanson's LMSR)",
      locator := "Chapter 26, §26.4.1, pp. 663-664" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.hasFDerivAt_lmsrCost,
    Cslib.GameTheory.PredictionMarket.hasDerivAt_lmsrCost_update,
    Cslib.GameTheory.PredictionMarket.lmsrTraderPayoff_eq_msrStepPayoff,
    Cslib.GameTheory.PredictionMarket.sum_lmsrTraderPayoff_eq_msrTotalPayoff,
    Cslib.GameTheory.PredictionMarket.exists_shares_lmsrTraderPayoff_eq_msrStepPayoff,
    Cslib.GameTheory.PredictionMarket.lmsrTraderPayoff_zero_le,
    Cslib.GameTheory.PredictionMarket.lmsrTraderPayoff_zero_seq_le,
    Cslib.GameTheory.PredictionMarket.exists_lmsrTraderPayoff_zero_gt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Pennock and \
    Sami (NRTV 2007, Ch. 26, Section 26.4.1, pp. 663-664) and Hanson (Jan. 2002 working paper \
    preprint of Hanson 2007, mktscore.pdf, pp. 4-6): all eight theorems match Pennock and Sami \
    Section 26.4.1 cleanly. Uninspected historical credits omitted from sources: Hanson2003 and \
    Hanson2007 (Hanson's 2002 preprint uses inventory-price differential form eq. (6) rather than \
    Pennock-Sami's C(q) cost-function formulation). Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://hanson.gmu.edu/mktscore.pdf (SHA-256 fb1520ff080adaf8)."
  scope := "Any nonempty finite outcome type Ω and liquidity parameter b > 0. Proves exact \
    Fréchet gradient and coordinate partial derivatives of C(q) = b * log (∑ exp (q ω / b)) \
    giving softmax prices, pointwise and sequential equivalence with Hanson's scaled logarithmic \
    market scoring rule (including realizability of any open-simplex report sequence), and the \
    sharp worst-case market-maker loss bound b * log |Ω| starting from zero shares (historical \
    credit: Hanson 2003, 2007)."
