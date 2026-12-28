/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.LocallyDecodable.LinearTwoQuery
import CslibFrontier.Computability.LocallyDecodable.LowerBound
import CslibFrontier.Computability.LocallyDecodable.Smoothing
import CslibFrontier.Computability.LocallyDecodable.TwoQueryExponential

/-!
# Collected results: Katz–Trevisan smoothing and lower bounds for locally decodable codes
-/

register_result "katz-trevisan-ldc-smoothing" where
  title := "Katz–Trevisan smoothing: every locally decodable code is smooth"
  topic := "codes"
  sources := [
    { paper := KatzTrevisan2000,
      theorem := "Theorem 1 and §4 adaptive-to-nonadaptive reduction",
      locator := "STOC 2000 author PDF (stoc00kt.pdf): §2 Defs 1-2 & Thm 1 p. 3, §4 p. 6" },
    { paper := KerenidisDeWolf2004,
      theorem := "Theorem 9",
      locator := "Appendix B, p. 14 (arXiv:quant-ph/0208062v2)" },
    { paper := Yekhanin2012,
      theorem := "Lemma 5.2 (Steps 1–2)",
      locator := "§5.1, pp. 57–58 (author draft LDC_now.pdf; published monograph pagination \
        unverified)" }
  ]
  theorems := [
    Cslib.Code.isSmoothDecoder_mask_heavyPositions,
    Cslib.Code.isSmoothDecoder_mask_nonadaptivePlan,
    Cslib.Code.IsLocalDecoder.isSmoothDecoder_adaptive,
    Cslib.Code.IsLocallyDecodable.isSmoothCode
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KatzTrevisan2000 (stoc00kt.pdf, SHA-256 b5676053, §2 Defs 1-2 & Thm 1 p. 3, §4 p. 6) and \
    KerenidisDeWolf2004 (arXiv:quant-ph/0208062v2, SHA-256 9aa21894, Appendix B printed p. 14 / \
    PDF p. 15, Theorem 9). Verified all 4 theorems in Smoothing.lean and definitions in \
    Basic.lean; all 6 points match. Co-cited Yekhanin2012 (LDC_now.pdf) was unavailable during \
    this pass. Kept at .recorded because co-cited source Yekhanin2012 remains unverified."
  scope := "For messages ι → Bool and codewords P → Γ over a finite alphabet Γ, local decoders \
    are worst-case q-query ProbOracleComp programs (IsQueryBounded q), while IsSmoothDecoder \
    requires non-adaptive q-query decoding (IsNonadaptive q) and bounds expected reads of each \
    position by c / |P| (which upper-bounds per-position read probability). Masking heavy \
    positions against a fixed word smooths any non-adaptive (q, δ, ε) decoder \
    (isSmoothDecoder_mask_heavyPositions, isSmoothDecoder_mask_nonadaptivePlan) to a non-adaptive \
    (q, q / δ, ε) smooth decoder with no loss in advantage. For arbitrary adaptive q-query \
    decoders over a finite nonempty alphabet Γ, guessing the first q - 1 oracle answers uniformly \
    at random with early-stop attenuation (nonadaptivize) scales output bias by |Γ| ^ -(q - 1) \
    and yields a non-adaptive (q, q / δ, ε / |Γ| ^ (q - 1)) smooth decoder and smooth code \
    (IsLocalDecoder.isSmoothDecoder_adaptive, IsLocallyDecodable.isSmoothCode; no loss at \
    q ≤ 1). Formalizes Steps 1–2 of Yekhanin2012 Lemma 5.2 (Step 3 hypergraph matchings are in \
    Matching.lean; Step 4's binary XOR normal form, Definition 5.1, is not formalized here). \
    Checked against KatzTrevisan2000 (STOC 2000 author PDF stoc00kt.pdf, §2 p. 3, §4 p. 6), \
    KerenidisDeWolf2004 (arXiv:quant-ph/0208062v2, Appendix B, p. 14), and Yekhanin2012 (author \
    draft LDC_now.pdf, §5.1, pp. 57-58; published monograph pagination unverified)."

register_result "katz-trevisan-ldc-lower-bound" where
  title := "Katz–Trevisan Ω(k^(q/(q-1))) length lower bound for q-query locally decodable codes"
  topic := "codes"
  sources := [
    { paper := KatzTrevisan2000,
      theorem := "Theorem 2 (entropy recovery), Lemmas 4-5, Theorem 6 (smooth/nonadaptive LDC \
        lower bound), and §4 adaptive reduction",
      locator := "STOC 2000 author PDF (stoc00kt.pdf): §2 Defs 1-2 & Thm 1 p. 3, §3.1 Thm 2 p. 4, \
        §3.3 Lemmas 4-5 & Thm 6 pp. 5-6, §4 p. 6" },
    { paper := Yekhanin2012,
      theorem := "Lemma 5.3 and Theorem 5.4",
      locator := "§5.2, pp. 61–63 (author draft LDC_now.pdf; published monograph pagination \
        unverified)" }
  ]
  theorems := [
    Cslib.Code.card_mul_one_sub_binEntropy_le_logb_card,
    Cslib.Code.IsSmoothCode.pow_le_pow,
    Cslib.Code.IsSmoothCode.rpow_le_card,
    Cslib.Code.IsLocalDecoder.pow_le_pow_of_nonadaptivePlan,
    Cslib.Code.IsLocalDecoder.rpow_le_card_of_nonadaptivePlan,
    Cslib.Code.IsLocallyDecodable.pow_le_pow,
    Cslib.Code.IsLocallyDecodable.rpow_le_card
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against primary source \
    KatzTrevisan2000 (stoc00kt.pdf, SHA-256 b5676053, §2 Defs 1-2 & Thm 1 p. 3, §3.1 Thm 2 p. 4, \
    §3.3 Lemmas 4-5 & Thm 6 pp. 5-6, §4 p. 6). Verified all 7 theorems in LowerBound.lean and \
    definitions in Basic.lean; all 6 points match. Co-cited survey Yekhanin2012 (LDC_now.pdf) was \
    unavailable during this pass (MSR HTTP 403, MIT/Wayback 404) so its Lemma 5.3 / Theorem 5.4 \
    locators were not re-verified. Kept at .recorded because co-cited source Yekhanin2012 remains \
    unverified."
  scope := "Unconditional information-theoretic length lower bounds for (q, c, ε) smooth codes \
    and (q, δ, ε) locally decodable codes C : (ι → Bool) → P → Γ (k = |ι|, n = |P|) over an \
    arbitrary finite alphabet Γ, with worst-case query budget IsQueryBounded q (ProbOracleComp) \
    and no linearity or binary XOR-normal-form assumption (proved via deterministic edge-predictor \
    hypergraph matchings, DecodingMatching). For Lemma 5.3, \
    card_mul_one_sub_binEntropy_le_logb_card takes deterministic per-coordinate predictors \
    g i : R → Bool recovering each i ∈ T with probability ≥ 1 / 2 + η and gives \
    |T| * (1 - h₂(1 / 2 + η)) ≤ log₂ |R| (implying Yekhanin's randomized-decoder statement by \
    averaging). The sharp binary-entropy bounds IsSmoothCode.pow_le_pow, \
    pow_le_pow_of_nonadaptivePlan, and IsLocallyDecodable.pow_le_pow hold for all 1 ≤ q, 0 < c \
    (or 0 < δ), 0 < ε, and [Nonempty Γ] (giving a logarithmic-in-|Γ| upper bound on |ι| at q = 1). \
    For 2 ≤ q, 2 ≤ |Γ|, and 0 < ε, IsSmoothCode.rpow_le_card (0 < c), \
    rpow_le_card_of_nonadaptivePlan (0 < δ), and IsLocallyDecodable.rpow_le_card (0 < δ) apply \
    Pinsker's inequality to give |P| ≥ C_0 * |ι| ^ (q / (q - 1)) with explicit constants \
    (ε ^ (2q + 1) / (q * c * (4 log₂ |Γ|) ^ q)) ^ (1 / (q - 1)) (smooth codes), \
    (δ * ε ^ (2q + 1) / (q ^ 2 * (4 log₂ |Γ|) ^ q)) ^ (1 / (q - 1)) (non-adaptive LDCs), and \
    (δ * ε ^ (2q + 1) / (q ^ 2 * |Γ| ^ ((q - 1)(2q + 1)) * (4 log₂ |Γ|) ^ q)) ^ (1 / (q - 1)) \
    (adaptive LDCs). The binary XOR normal form (Yekhanin2012 Definition 5.1 / Lemma 5.2 Step 4) \
    is not covered here; binary two-query exponential lower bounds are covered separately by \
    kerenidis-de-wolf-two-query-ldc-exponential (TwoQueryExponential.lean). Checked against \
    KatzTrevisan2000 (STOC 2000 author PDF stoc00kt.pdf, §2 p. 3, §3.1 p. 4, §3.3 pp. 5-6, \
    §4 p. 6) and Yekhanin2012 (author draft LDC_now.pdf, §5.2, pp. 61-63; published monograph \
    pagination unverified)."

register_result "gkst-linear-two-query-combinatorial-lemma" where
  title := "Goldreich–Karloff–Schulman–Trevisan combinatorial lemma for linear 2-query decoding \
    matchings"
  topic := "codes"
  sources := [
    { paper := GoldreichKarloffSchulmanTrevisan2006,
      theorem := "Lemma 3.3",
      locator := "Section 3.2, p. 9 of ECCC TR01-080 (author copy dated November 14, 2001)" }
  ]
  theorems := [
    Cslib.Code.linear_two_wldc_lower_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GoldreichKarloffSchulmanTrevisan2006 (ECCC TR01-080 dated Nov 14, 2001 via Wayback, SHA-256 \
    1eb987f3, §3.2 printed p. 9 / PDF p. 10, Lemma 3.3; cross-checked CCC 2002 CaltechAUTHORS PDF, \
    SHA-256 e80fce5c, §3.2 p. 5). Verified IsLinearWeakLDC and linear_two_wldc_lower_bound; all 6 \
    points match with sharper exponent 2^(2*delta*k) <= n and Lemma-3.3-only scope accurately \
    disclosed."
  scope := "Combinatorial matching-family lower bound for linear codes over ZMod 2: given a linear \
    map C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) with 1 ≤ n admitting 2-uniform \
    pairwise-disjoint families H i on Fin n whose edges linearly decode message bit i \
    (∑ v ∈ e, C b v = b i for all b) and whose sizes satisfy δ * n * k ≤ ∑ i, (H i).card (the \
    average-matching-size 'Furthermore' premise of Lemma 3.3, with Lean's k, n, δ matching GKST's \
    n, m, γ), proves the sharp exponential bound 2 ^ (2 * δ * k) ≤ n for all real δ (sharpening \
    GKST's stated 2 ^ (γ * n) by a factor of 2 in the exponent and attaining equality on the \
    Hadamard code at δ = 1 / 2). Proved via Cslib.BitString.sum_mul_logb_add_sum_min_le. \
    Formalizes Lemma 3.3 (Combinatorial Lemma) only; the full reduction from \
    Cslib.Code.IsLocallyDecodable to linear 2-query matchings (GKST Lemmas 3.1–3.2, Corollary \
    3.4, and Theorem 1.3) remains open under #2929. Checked against ECCC TR01-080 / author copy \
    dated November 14, 2001 (§3.2, Lemma 3.3, p. 9; §§3.3–3.4, pp. 9–11); published journal \
    pagination unverified."

register_result "kerenidis-de-wolf-two-query-ldc-exponential" where
  title := "Kerenidis–de Wolf exponential length lower bound for binary 2-query locally \
    decodable codes via quantum random access codes"
  topic := "coding theory"
  sources := [
    { paper := KerenidisDeWolf2004,
      theorem := "Theorem 2, Theorem 4 (exponential form), and Section 3.3 Remark (1)",
      locator := "§3.2 p. 7 (PDF p. 8) and §3.3 p. 9 (PDF p. 10) (arXiv:quant-ph/0208062v2)" },
    { paper := Yekhanin2012,
      theorem := "Theorems 5.5 and 5.6",
      locator := "§5.3, p. 64 (author draft LDC_now.pdf, PDF p. 68)" },
    { paper := Nayak1999,
      theorem := "Theorem 2.3",
      locator := "§2, p. 2 (arXiv:quant-ph/9904093v3)" }
  ]
  theorems := [
    Cslib.Code.nayak_qrac_sum_le_logb_card,
    Cslib.Code.DecodingMatching.exp_two_mul_le_card,
    Cslib.Code.IsSmoothDecoder.exp_le_card,
    Cslib.Code.IsSmoothCode.exp_le_card,
    Cslib.Code.IsLocalDecoder.exp_le_card_of_nonadaptivePlan,
    Cslib.Code.IsLocallyDecodable.exp_le_card,
    Cslib.Code.hadamard_nayak_qrac_eq
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Kerenidis–de Wolf arXiv:quant-ph/0208062v2 (SHA-256 9aa21894, \
    §3.2 Thm. 2 p. 7, §3.3 Thm. 4 & Remark (1) p. 9), Yekhanin LDC_now.pdf (SHA-256 96609f6b, \
    §5.3 Thms. 5.5–5.6 p. 64 / PDF p. 68), Nayak arXiv:quant-ph/9904093v3 (SHA-256 fc9bf1cc, \
    §2 Thm. 2.3 p. 2; published JCSS, Foundations and Trends, and FOCS pagination not inspected), \
    and all 7 Lean declarations; dropped unformalized KDW Theorem 3."
  scope := "Proves an unconditional exponential length lower bound for binary-alphabet (Γ = Bool) \
    2-query locally decodable codes and smooth codes via the one-query quantum superposition \
    codeword state, signed-matching POVMs, Parseval elimination of degree-1 terms, and the \
    uniform-prior Nayak/Holevo QRAC bound (nayak_qrac_sum_le_logb_card, with exact equality on \
    the Hadamard code in hadamard_nayak_qrac_eq): Real.exp (δ² ε⁴ / 32 * |ι|) ≤ |P| for \
    non-adaptive 2-query decoders (when 64 ≤ δ² ε⁴ |ι|), Real.exp (δ² ε⁴ / 512 * |ι|) ≤ |P| \
    for arbitrary adaptive 2-query LDCs (when 1024 ≤ δ² ε⁴ |ι|), and \
    Real.exp (ε⁴ / (8 c²) * |ι|) ≤ |P| for (2, c, ε) smooth binary codes (when \
    16 c² ≤ ε⁴ |ι|). Matches Yekhanin Theorem 5.6's Ω(δ² ε⁴ k) exponent while carrying a \
    strictly weaker (δ, ε) dependence than Kerenidis–de Wolf Theorem 4's 1 - H(1/2 + 3 δε / 14). \
    Non-binary alphabets and q ≥ 3 matching-vector bounds are not covered."
