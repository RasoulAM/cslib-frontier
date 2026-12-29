/-
Copyright (c) 2026 Vincent Liew, Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Jiahao Zhang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity

/-!
# Collected results: `𝔽₂`-polynomials and Siegenthaler's theorem
-/

register_result "odonnell-f2-polynomial-degree" where
  title := "F₂-polynomial coefficients, full F₂-degree, and F₂-degree at most Fourier degree"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 6.21, Corollary 6.22, Proposition 6.23",
      locator := "arXiv:2105.10386v1, §6.2, printed pp. 149–150" }
  ]
  theorems := [
    Cslib.BitString.subsetMobius_eq_sum_of_charTwo,
    Cslib.BitString.totalDegree_bitVal_eq_card_iff,
    Cslib.BitString.totalDegree_bitVal_le_totalDegree_signVal
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §6.2, printed pp. 149-150, Proposition 6.21, Corollary \
    6.22, Proposition 6.23): verified all three statements, ring generalizations, and Nonempty \
    iota guard for Corollary 6.22."
  scope := "Functions on the cube (ι → Bool) over a finite coordinate type, with n = card ι. \
    Proposition 6.21: over ZMod 2, and over every commutative ring of characteristic two, the \
    coefficient of the monomial of S, the subset Möbius transform at S, is the sum of the \
    function over the points that are false outside S. Corollary 6.22: for nonempty ι, a \
    Boolean function read as 0/1 in such a ring has total degree n \
    exactly when it is true at an odd number of points; with no coordinates the constant false \
    has total degree 0 = n, where the source gives the zero polynomial a negative degree. \
    Proposition 6.23: the total degree over ZMod 2, and over every commutative ring, is at most \
    the total degree over ℝ of the function read as signs, its Fourier degree."

register_result "siegenthaler-correlation-immune-f2-degree" where
  title := "Siegenthaler's theorem: correlation immunity and resilience bound the F₂-degree"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Siegenthaler's Theorem (unnumbered), Proposition 6.24",
      locator := "arXiv:2105.10386v1, §6.2, printed pp. 150–151" },
    { paper := Siegenthaler1984, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub,
    Cslib.BitString.IsCorrelationImmune.totalDegree_le_card_sub_sub_one
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b3357, §6.2, printed = PDF pp. 150-151, Proposition 6.24 and \
    unnumbered Siegenthaler's Theorem; Defs 6.15 and 6.20 pp. 147, 149). Verified both theorems \
    and IsCorrelationImmune/totalDegree in CorrelationImmunity.lean; all 6 points match. Kept at \
    .recorded because co-cited secondary source Siegenthaler1984 (IEEE paywalled) remains \
    unverified."
  scope := "Boolean functions f on (ι → Bool) over a finite coordinate type, n = card ι. \
    IsCorrelationImmune k f says the Fourier coefficients of f read as signs vanish on every \
    nonempty set of at most k coordinates ((0, k)-regularity, Definition 6.15). Siegenthaler's \
    Theorem: such f has total degree over ZMod 2, and over every commutative ring of \
    characteristic two, at most n - k (truncated subtraction; the \
    source assumes k < n, and for k ≥ n the bound 0 also holds). Proposition 6.24: if moreover \
    𝔼 x, signVal (f x) = 0 (k-resilience) and k + 1 < n, that total degree is at most \
    n - k - 1. The proof is the source's counting argument. Theorem 6.25 is registered separately \
    as odonnell-correlation-immunity-bound."
