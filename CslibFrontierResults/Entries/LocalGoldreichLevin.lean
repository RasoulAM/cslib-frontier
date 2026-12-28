/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.LocalGoldreichLevinAndNWCSD

/-!
# Constant-depth Goldreich–Levin local list decoding and Nisan–Wigderson CSD
-/

register_result "const-depth-local-goldreich-levin-and-nw-reconstructor" where
  title := "Constant-depth local Goldreich–Levin inverter and Nisan–Wigderson CSD reconstructor"
  topic := "circuit complexity"
  sources := [
    { paper := GoldreichLevin1989, theorem := unverified, locator := unverified },
    { paper := NisanWigderson1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_glLocalWordCircuit,
    Cslib.Circuits.Boolean.exists_glLocalInverter,
    Cslib.Circuits.Boolean.exists_constDepth_nw_gl_reconstructor
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): cited \
    NisanWigderson1994 (JCSS 49(2):149-167) is paywalled and unavailable (only FOCS 1988 extended \
    abstract NW88.pdf, SHA-256 22415c9d, was retrieved). Retrieved GoldreichLevin1989 (gl.pdf, \
    STOC 1989 section 3 Theorem 1 and Lemma 1, p. 28 / PDF p. 4) gives a uniform probabilistic and \
    log-depth parallel algorithm rather than the constant-depth majority-gate subset-sum circuit \
    construction here (cf. Viola 2005 / Trevisan 2009 noted in module docstrings). All 3 Lean \
    theorems and definitions were inspected with no internal defects; not human review."
  scope := "Nonuniform Boolean circuits over any signature σ extending Unbounded.extSignature \
    with an interpretation preserving odd-arity Cslib.majority gates. Depth is the unweighted \
    Cslib.Circuits.Circuit.depth counting every gate including constants and negations. \
    exists_glLocalWordCircuit compiles a predictor circuit C of depth d into a depth ≤ d + 3 \
    Goldreich–Levin candidate word circuit. For n ≥ 1 and ε ∈ (0, 1/2], exists_glLocalInverter \
    yields a depth ≤ d + 3 inverter recovering x from f x on at least an ε³ / (10 n) fraction \
    of inputs. For t, M ≥ 1, any (ℓ, n + t, a, M) Nisan–Wigderson design, and a depth-d \
    distinguisher with two-sided advantage ε > 0 (Generator.advantage), \
    exists_constDepth_nw_gl_reconstructor yields a \
    depth ≤ d + 7 circuit recovering f x on at least an ε³ / (10 t M³) fraction of inputs. \
    Nonuniform circuit-level reductions only (not uniform PPT Turing machines); Shaltiel–Viola \
    (2010) is background motivation for using majority gates rather than a proved lower bound."

register_result "hadamard-list-decoding-tight-bounds" where
  title := "Strict Parseval upper bound and majority lower bound for Hadamard list decoding"
  topic := "coding theory"
  sources := [
    { paper := ODonnell2014,
      theorem := "Parseval's Theorem, Proposition 1.9, parenthetical Parseval list-size remark \
        under Goldreich-Levin Theorem, and Theorem 5.19",
      locator := "arXiv:2105.10386v1, Section 1.4 printed/PDF pp. 25-26, Section 3.5 \
        printed/PDF p. 83, and Section 5.3 printed/PDF pp. 122-123" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.card_filter_two_mul_agreement_sub_one_le,
    Cslib.Circuits.Boolean.card_filter_agreement_ge_lt,
    Cslib.Circuits.Boolean.card_filter_agreement_ge_le_ceil_sub_one,
    Cslib.Circuits.Boolean.hadamardCode_isListDecodable_ceil_sub_one,
    Cslib.Circuits.Boolean.exists_hadamard_listCode_ceil_sub_one,
    Cslib.Circuits.Boolean.le_listSize_of_hadamard_listDecodes
  ]
  corollaries := [
    Cslib.Circuits.Boolean.card_filter_two_mul_agreement_ipBent_eq,
    Cslib.Circuits.Boolean.card_filter_agreement_ipBent_eq,
    Cslib.Circuits.Boolean.exists_majority_agreement_list_lb
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    arXiv:2105.10386v1 (https://arxiv.org/pdf/2105.10386v1.pdf, SHA-256 624b33577351086b): fixed \
    Parseval's Theorem page typo from p. 26 to p. 25 (with Proposition 1.9 on p. 26) and \
    clarified Section 3.5 p. 83 as the parenthetical Parseval list-size remark rather than the \
    algorithmic Goldreich-Levin Theorem; verified Theorem 5.19 pp. 122-123 and all 6 theorems \
    and 3 corollaries. Preserves prior check by up-srccheck-batch-b and historical-credits note \
    (GoldreichLevin1989, KushilevitzMansour1993, Trevisan2001 kept in scope only)."
  scope := "Exact finite-domain bounds over BitString n (uniform agreement under \
    PMF.uniformOfFintype) for the binary Hadamard code BitString.hadamardCode. For ε > 0, at most \
    1 / (4 ε²) strings achieve two-sided correlation ≥ 2 ε (attained sharply by ipBent m at \
    ε = 1 / 2^(m+1)). For 0 < ε < 1/2, strictly fewer than 1 / (4 ε²) (hence at most \
    ⌈1 / (4 ε²)⌉ - 1) strings achieve one-sided agreement ≥ 1/2 + ε, yielding combinatorial \
    Code.IsListDecodable and ListCode.ListDecodes at radius 1/2 - ε with list size \
    ⌈1 / (4 ε²)⌉ - 1. Conversely, for 0 < ε ≤ 1/4 and n ≥ ⌊1 / (8 ε²) + 1/2⌋, odd-arity \
    Cslib.majority forces every ListCode list-decoding BitString.hadamardCode at radius 1/2 - ε \
    to have list size at least max 1 (⌊1 / (8 ε²)⌋ - 1). Historical credits to Goldreich-Levin \
    (1989), Kushilevitz-Mansour (1993), and Trevisan (2001) are omitted from sources because their \
    primary texts were not directly audited here."
