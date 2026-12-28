/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick

/-!
# Weighted-twig formula shrinkage (`Γ = 25/16`) and Andreev `ω(N^(5/2))` lower bound

Result registry entry accompanying `PatersonZwick.lean`. Registered as an independent
fixed-rational (`α = 2/7`, `Γ = 25/16`) formulation (`original := true`) after `PatersonZwick1993`
(Warwick CS-RR-171, Sec. 2) and `Jukna2012` (Sec. 1.5.2, Sec. 6.3, and Sec. 6.4, Theorem 6.14);
paywalled RSA 1993 pagination and `Andreev1987` are recorded in `scope` and `reviewNote`.
-/

register_result "paterson-zwick-weighted-twig-shrinkage" where
  title := "Weighted-twig De Morgan formula shrinkage (Γ = 25/16) and Andreev ω(N^(5/2)) \
    lower bound"
  topic := "circuit complexity"
  original := true
  sources := [
    { paper := PatersonZwick1993,
      theorem := "after Theorem 2.1 and Corollaries 2.2-2.4 (fixed rational alpha = 2/7 \
        specialization, Gamma = 25/16)",
      locator := "Warwick CS-RR-171 (Jan. 1991), Section 2, printed pp. 2-3 (PDF pp. 4-5)" },
    { paper := Jukna2012,
      theorem := "Theorem 6.14 (Andreev's lower bound; with formula lower-bound overview in \
        Section 1.5.2 and shrinkage-exponent overview in Section 6.3)",
      locator := "Author draft bool-V7.pdf, Section 1.5.2, printed pp. 37-38 (PDF pp. 44-45); \
        Section 6.3, printed pp. 167-168 (PDF pp. 174-175); and Section 6.4, printed \
        pp. 168-169 (PDF pp. 175-176)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.sum_extensions_formulaSize_sub_pow_sixteen_le,
    Cslib.Circuits.Boolean.exists_withFree_formulaSize_sub_pow_sixteen_le,
    Cslib.Circuits.Boolean.two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen,
    Cslib.Circuits.Boolean.two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen,
    Cslib.Circuits.Boolean.exists_const_mul_pow_five_lt_formulaSize_andreev_sq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, \
    commit f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Warwick CS-RR-171 via WRAP/Figshare 33641467 \
    (https://ndownloader.figshare.com/files/68471503, Jan. 1991, SHA-256 2ed469ad6fe032fc, \
    visually inspected printed pp. 2-3 / PDF pp. 4-5) and Jukna2012 author draft bool-V7.pdf \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef12631c393e1, Sec. 1.5.2 \
    pp. 37-38 / PDF pp. 44-45, Sec. 6.3 pp. 167-168 / PDF pp. 174-175, and Sec. 6.4 Thm. 6.14 \
    pp. 168-169 / PDF pp. 175-176). Opened all five registered theorems and definitions in \
    PatersonZwick.lean: Lean soundly proves the fixed rational alpha = 2/7 specialization \
    (mu = 7 L + 2 tw, Gamma = 25/16 = 1.5625, factor 8/7 = 200/175, additive offset 63/175), \
    strictly weaker than Warwick CS-RR-171 p. 3 Theorem 2.1 / Corollary 2.2 (universal alpha in \
    [0, 1], Gamma = min{(3 + 2 alpha)/(2 + alpha), 2 - alpha/2}, factor 1 + alpha/2, no additive \
    offset on non-constant f) and Corollaries 2.3-2.4 (alpha = sqrt(3) - 1, Gamma = \
    (5 - sqrt(3))/2 ~ 1.634, L(A_n) = Omega(n^((7 - sqrt(3))/2 - o(1)))). Registered with \
    original := true leaving PatersonZwick1993 Corollaries 2.3-2.4 open. Paywalled RSA 1993 \
    pagination and Andreev1987 were not directly inspected and are credited in scope rather than \
    sources; Jukna Theorem 6.14 is in Section 6.4 (not Section 6.5)."
  scope := "Independent combinatorial fixed-k restriction shrinkage (PartialAssignment.extensions \
    k and PartialAssignment.withFree (Fin n) k) for De Morgan formula input-leaf size formulaSize \
    (Cslib.Circuits.Formula over {const, not, and, or}), using the fixed rational two-weight twig \
    potential μ(F) = 7 L(F) + 2 tw(F) (α = 2/7) after the weighted-twig method of Paterson and \
    Zwick (PatersonZwick1993, Warwick CS-RR-171 Sec. 2, printed pp. 2-3). Yields pure-Nat \
    explicit-constant inequalities with factor 8/7 = 200/175, additive offset 63/175, and \
    rational shrinkage exponent Γ = 25/16 = 1.5625 (strictly exceeding Subbotovskaya's 3/2 and \
    Impagliazzo-Nisan's (21 - √73)/8 with zero o(1) exponent loss), and the resulting Andreev \
    lower bounds (historical credit: Andreev1987, paywalled/not directly inspected; see Jukna2012 \
    Sec. 6.4 Theorem 6.14, printed pp. 168-169 / PDF pp. 175-176, with explicit formula \
    lower-bound overview in Sec. 1.5.2 pp. 37-38 and shrinkage-exponent overview in Sec. 6.3 \
    pp. 167-168): Ω(N^(41/16) / polylog N) at m = 2^b and uniform ω(N^(5/2)) across \
    2^b / b ≤ m ≤ 2^b on N = 2^b + b * m bits. Formula leaf size only; no general-circuit lower \
    bound. Differs from PatersonZwick1993 Warwick CS-RR-171 p. 3 Theorem 2.1 and Corollaries \
    2.2-2.4 (universal α ∈ [0, 1] with Γ = min{(3 + 2α)/(2 + α), 2 - α/2}, factor 1 + α/2, and \
    no additive offset on non-constant f; Corollary 2.3 at α = √3 - 1 giving Γ = (5 - √3)/2 ≈ \
    1.634; Corollary 2.4 giving Ω(n^((7 - √3)/2 - o(1)))) and Sec. 5 multi-weight extensions, \
    which remain open. RSA 1993 journal pagination and Andreev1987 are paywalled and were not \
    directly inspected; PatersonZwick.lean docstrings cite Jukna Section 6.5 (Nechiporuk) in \
    place of Section 6.4 (Theorem 6.14)."
