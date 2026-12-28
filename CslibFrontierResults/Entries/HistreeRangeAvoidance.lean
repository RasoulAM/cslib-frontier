/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance
import CslibFrontier.Computability.Complexity.Classes.L2P.HistreeOrder

/-!
# Collected results: two-tree `Histree` Range Avoidance in `sv-FS₂P` and `LOP` (`Li2024`,
`KortenPitassi2024`)
-/

register_result "li-range-avoidance-sv-fs2p" where
  title := "Li: Cook–Levin-free two-tree Histree Range Avoidance in single-valued FS₂P"
  topic := "search problems"
  sources := [
    { paper := Li2024,
      theorem := "Section 4.2, Lemma 4.2 (Histree selector) and Theorem 4.3 (single-valued FS₂P \
        Range Avoidance for C : {0,1}^n → {0,1}^{2n})",
      locator := "arXiv:2310.17762v2, §4.2 pp. 10–11" }
  ]
  theorems := [
    Cslib.Complexity.rangeAvoidance_sv_FS2P,
    Cslib.Complexity.avoidSelectBits_spec,
    Cslib.Complexity.computableInPolyTime_avoidSelectBits
  ]
  corollaries := [
    Cslib.Complexity.selectDesc_honest,
    Cslib.Complexity.computableInPolyTime_selectDesc
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against Li2024 primary PDF arXiv:2310.17762v2 \
    (https://arxiv.org/pdf/2310.17762v2, SHA-256 a0c2d9db, §4.2 Lemma 4.2 pp. 10–11, Theorem 4.3 \
    p. 11; Histree framework §3.3 Def. 3.5 p. 8 & Lemma 3.7 p. 9 noted as context) and Lean \
    declarations rangeAvoidance_sv_FS2P, avoidSelectBits_spec, \
    computableInPolyTime_avoidSelectBits, selectDesc_honest, and computableInPolyTime_selectDesc. \
    Confirmed faithful match to Lemma 4.2 and Theorem 4.3 (length-doubling stretch n → 2n). \
    Paywalled STOC 2024 proceedings pagination was not inspected directly."
  scope := "Unconditional polynomial-time deterministic symmetric selector \
    (avoidCircuitSelector, avoidSelectBits) for multi-output fan-in-two De Morgan circuits \
    C : {0, 1}^N → {0, 1}^{2N} (1 ≤ N). Uses two stacked height-4N GGM Histree selectors \
    (S2P.Histree) without Cook–Levin, CNF formulas, or randomness: for every length-doubling \
    circuit C, there exist a polynomial-length witness w* and a canonical non-image \
    y* ∉ Range(C) selected symmetrically against every challenger w' of the same length. \
    Formalizes the single-valued FS₂P Range Avoidance endpoint; downstream S₂E circuit lower \
    bounds of Li2024 are not formalized in this module."

register_result "korten-pitassi-two-tree-histree-linear-order" where
  title := "Korten-Pitassi: polynomial-time strict linear ordering for Range Avoidance via \
    two-tree Histree"
  topic := "search problems"
  sources := [
    { paper := KortenPitassi2024,
      theorem := "Section 4 Lemmas 11-12 (2n-stretch Weak Avoid reduction to LOP; step of \
        Theorem 1)",
      locator := "ECCC TR24-076, §4 pp. 26-29 (Theorem 1 stated §1 p. 3, restated §4 p. 26, \
        proved §4 p. 30)" },
    { paper := Li2024,
      theorem := "Section 3.3 Definition 3.5 and Lemma 3.7, Section 4.2 Lemma 4.2 (single-tree \
        GGM Histree framework)",
      locator := "arXiv:2310.17762v2, §3.3 pp. 8-9, §4.2 pp. 10-11" }
  ]
  theorems := [
    Cslib.Complexity.isStrictLinearOrder_twoTreeOrderLt,
    Cslib.Complexity.twoTreeExtract_min_spec,
    Cslib.Complexity.computableInPolyTime_twoTreeOrderLt,
    Cslib.Complexity.computableInPolyTime_twoTreeExtract
  ]
  corollaries := [
    Cslib.Complexity.isStrictLinearOrder_histreeBitsLt,
    Cslib.Complexity.exists_unique_min_of_isStrictLinearOrder
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KortenPitassi2024 ECCC TR24-076 (36 pp., 2024-04-18, Wayback archive \
    https://web.archive.org/web/20260808014846id_/https://eccc.weizmann.ac.il/report/2024/076/\
    download/, SHA-256 8962bd6357a3, §4 Lemmas 11-12 pp. 26-29, Theorem 1 pp. 3, 26, 30; FOCS \
    2024 pagination not checked) and Li2024 arXiv:2310.17762v2 (https://arxiv.org/pdf/2310.17762, \
    14 pp., 2024-04-04, SHA-256 a0c2d9dbee8e, §3.3 Def. 3.5 and Lemma 3.7 pp. 8-9, §4.2 Lemma \
    4.2 pp. 10-11; STOC 2024 pagination not checked): updated bare proceedings/preprint locators \
    to exact sections/pages and corrected attribution because Li2024 uses a single height-(2n+1) \
    GGM Histree while two-tree stacking is this formalization's proof route (HistreeOrder.lean:20 \
    docstring cleanup remains a follow-up outside registry files)."
  scope := "Constructs a polynomial-time strict linear order twoTreeOrderLt on fixed-width \
    avoidWitnessLen N bit strings and a polynomial-time extractor twoTreeExtract for any \
    polynomial-time length-doubling map C : {0, 1}^N → {0, 1}^{2N} (1 ≤ N), proving that \
    twoTreeOrderLt is a strict linear order whose unique minimum extracts a 2N-bit string \
    outside Range(C). Achieves the 2n-stretch Weak Avoid reduction to LOP of KortenPitassi2024 \
    §4 Lemmas 11-12 (the factor-2 stretch core of Theorem 1, whereas full Theorem 1 covers \
    n -> n + 1 stretch via [Kor21] + Theorem 5 and KortenPitassi2024 uses Forest Termination + \
    LCA order). Proof-route note: Li2024 (§3.3, §4.2) constructs a single height-(2n+1) GGM \
    Histree, whereas the two-tree stacked Histree linear order here is this formalization's own \
    proof route. The separate depth-3 AC⁰ lower bound for strong range avoidance in \
    KortenPitassi2024 is not formalized here."
