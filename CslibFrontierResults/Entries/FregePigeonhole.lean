/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole

/-!
# Collected results: polynomial-size Frege refutations of PHP and separation from resolution
-/

register_result "buss-frege-pigeonhole-separation" where
  title := "Buss: polynomial-size Frege refutations of the pigeonhole principle and exponential \
    separation from resolution"
  topic := "proof complexity"
  sources := [
    { paper := Buss1987,
      theorem := "Main Theorem 7 and Theorem 10",
      locator := "Journal of Symbolic Logic 52(4), 1987, §2 (pp. 917-918), §3 (p. 918), \
        §4 Lemmas 5-6 and Main Theorem 7 (pp. 923-925), Theorem 10 (p. 926)" },
    { paper := BeamePitassi1996,
      theorem := "Theorem 2",
      locator := "FOCS 1996, §2-§3 (pp. 275-277; Theorem 2 on p. 277)" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.exists_frege_refutation_pigeonhole_poly,
    Cslib.Logic.PL.CNF.two_pow_le_of_forall_frege_refutableInSize_pigeonhole,
    Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Buss1987 \
    (FregePHP_OCR.pdf, JSL 52(4), 1987, SHA-256 5ce99a57, Section 2 pp. 917-918, Section 3 p. 918, \
    Section 4 Lemmas 5-6 and Main Theorem 7 pp. 923-925, Theorem 10 p. 926) and BeamePitassi1996 \
    (beame-pitassi.pdf, FOCS 1996, SHA-256 cb1ba2e9, Sections 2-3 pp. 275-277, Lemma 1 p. 276, \
    Theorem 2 p. 277). Opened CNF.pigeonhole, Frege.IsProof, Frege.proofSize, CNF.RefutableInSize, \
    and all 3 theorems; all 6 checks pass. Historical source Haken1985 (paywalled) was not \
    inspected. Pinned source: \
    https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf (JSL 52(4), Dec \
    1987, pp. 916-927, SHA-256 5ce99a57ad413dd8); \
    https://www.cs.toronto.edu/~toni/Papers/beame-pitassi.pdf (FOCS 1996 pp. 274-282, 9 pp., \
    SHA-256 cb1ba2e9f27ad7a7). Uninspected historical credit (Haken1985) kept out of sources."
  scope := "Buss (1987) counts printed formula symbols including variable-index digits (§2, \
    pp. 917–918) and proves the pigeonhole tautology (§3, p. 918; §4 Lemmas 5–6 and Main \
    Theorem 7, pp. 923–925; Theorem 10, p. 926). Here we refute the unsatisfiable non-onto CNF \
    PHP^(n+1)_n (CNF.pigeonhole (n + 1) n: every row inhabited and every column containing at most \
    one true entry, allowing multiple true entries per row), encoded as Frege hypotheses via \
    Clause.toFormula (preserving semantics by Clause.eval_toFormula). The native Hilbert calculus \
    (Cslib.Logic.PL.Frege), bundled CNF hypotheses, hole-first invariant, balanced ripple-carry \
    adder tree (Frege.countBits with evaluation law Frege.lsbValue_map_countBits), and \
    quantitative Kalmar truth-table instantiation are the corresponding model and proof choices. \
    Lean's Frege.proofSize counts each atom as one AST node (Proposition.size); variable \
    coordinates add at most a logarithmic name-length factor, and the explicit unoptimized bound \
    Frege.proofSize L ≤ 2^92 * (n + 2)^20 is for AST node count. On the resolution side, Lean \
    measures clause lines (CNF.RefutableInSize) and imports \
    CNF.two_pow_le_of_refutableInSize_pigeonhole (2^⌊n/24⌋), which follows the Beame–Pitassi \
    (FOCS 1996, §2–§3, pp. 275–277; Theorem 2, p. 277) bottleneck simplification with a different \
    constant and floor, retaining Haken (1985) as historical attribution. \
    not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole rules out any polynomially \
    bounded translation from Frege AST size to resolution line count on PHP^(n+1)_n; full \
    Cook–Reckhow p-simulation packaging with explicit bit encodings is not included here."
