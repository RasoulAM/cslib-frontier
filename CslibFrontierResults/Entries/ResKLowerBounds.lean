/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy
import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound

/-! # Segerlind–Buss–Impagliazzo `Res(k)` lower bounds and strict `Res(k) ⊊ Res(k + 1)` hierarchy -/

register_result "segerlind-buss-impagliazzo-resk-hierarchy" where
  title := "Strict infinite exponential hierarchy Res(k) ⊊ Res(k + 1) for constant-width CNFs"
  topic := "proof complexity"
  sources := [
    { paper := SegerlindBussImpagliazzo2004,
      theorem := "Theorem 3.3, Corollary 3.4, Theorem 5.1, Corollary 5.2, Definition 9.1, \
        Theorem 9.2, Lemmas 9.4-9.5, Definition 9.6, Lemma 9.7, Corollary 9.8, and Theorem 9.9",
      locator := "§3 pp. 5-6, §5 pp. 10-11, §9 pp. 26-28 (SIAM J. Comput. author PDF \
        resKSIAM.pdf)" },
    { paper := Krajicek2001,
      theorem := "Definition 1.1",
      locator := "§1, p. 125 (Fundamenta Mathematicae 170, open-access IMPAN PDF p. 3)" }
  ]
  theorems := [
    Cslib.Logic.PL.ResKHierarchy.refutableInSize_xorLiftCNF_of_res1,
    Cslib.Logic.PL.ResKHierarchy.le_of_refutableInWidth_restrictBy_xorLiftCNF,
    Cslib.Logic.PL.ResKHierarchy.blockSwitching_prob_le,
    Cslib.Logic.PL.ResKHierarchy.resK_size_lower_bound_xorLiftCNF,
    Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_exponential,
    Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_superpolynomial,
    Cslib.Logic.PL.ResKHierarchy.resolution_vs_res2_exponential_separation
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    SegerlindBussImpagliazzo2004 (https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf, \
    30 pp., SHA-256 8d9b92d7d80554f3, §3 pp. 5-6, §5 pp. 10-11, §9 pp. 26-28) and Krajicek2001 \
    (https://www.impan.pl/shop/publication/transaction/download/product/88753?download.pdf, \
    18 pp., SHA-256 57b1ed71a504529b, Fund. Math. 170, §1 Def. 1.1 p. 125 / PDF p. 3): fixed \
    item list (9.6 is Definition 9.6 on p. 27, added Corollary 9.8 on p. 28) and moved paywalled \
    background paper EstebanGalesiMessner2004 out of sources into scope. All 7 theorems verified \
    with disclosed xorLiftCNF family (ResKHierarchy.lean:47-49 stale docstring cleanup remains a \
    follow-up outside registry files)."
  scope := "Establishes the strict infinite exponential separation Res(k) ⊊ Res(k + 1) for every \
    k ≥ 1 using the explicit (3 * (k + 1))-CNF family resKHierarchyCNF k n = \
    xorLiftCNF k (CNF.orderingExt n) (the (k + 1)-ary XOR gadget lift of the 3-CNF extended \
    ordering principle EGT_n, rather than Segerlind-Buss-Impagliazzo §9's bounded-degree \
    neighborly-graph ordering principle GOP^{⊕(k+1)}(G)). Proves O_k(n³) DAG-like Res(k + 1) \
    refutations via canonical resolution simulation, deterministic Atserias-Dalmau width \
    preservation under block-projecting random restrictions, the block-projecting covering-number \
    switching lemma, and a 2^Ω_k(n) lower bound on every DAG-like Res(k) refutation (including \
    the explicit k = 1 Resolution vs. Res(2) separation on 6-CNFs). Background tree-like Res(k) \
    reference EstebanGalesiMessner2004 (TCS 2004, paywalled and not directly inspected) is \
    excluded from sources."

register_result "segerlind-buss-impagliazzo-resk-lower-bound" where
  title := "Exponential lower bounds for general DAG-like Res(k) refutations of constant-width \
    CNFs (after Segerlind-Buss-Impagliazzo)"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.SBI.sbi_resK_size_lower_bound_of_expanding,
    Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_size_ge,
    Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_superpolynomial
  ]
  corollaries := [
    Cslib.Logic.PL.SBI.sbiSwitching_prob_le,
    Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf,
    Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    SegerlindBussImpagliazzo2004 (https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf, \
    30 pp., SHA-256 8d9b92d7d80554f3, §3 pp. 5-7, §5 pp. 10-11, §7 pp. 16-18) and Krajicek2001 \
    (https://www.impan.pl/shop/publication/transaction/download/product/88753?download.pdf, \
    18 pp., SHA-256 57b1ed71a504529b, Fund. Math. 170, §1 Def. 1.1 p. 125 / PDF p. 3): \
    reclassified as original := true with sources := [] removing the misattributed Lemma 7.5 and \
    Theorem 7.7 citations because Lean proves an existential expanding-CNF bound at width \
    16k(k+1) via ordinary decision-tree depth under 1/M restrictions rather than w.h.p. random \
    (4k^2+2)-CNFs (Theorem 7.7) or strong-representation height (Theorem 3.3 / Corollary 3.7). \
    All 3 theorems and 3 corollaries are sound (stale docstrings in ResKLowerBound.lean:58-60 \
    and SwitchingLemma.lean:40-42 remain follow-ups outside registry files)."
  scope := "Independent existential expander-CNF formulation (original := true) after \
    SegerlindBussImpagliazzo2004 (resKSIAM.pdf §3 Theorem 3.3 and Definition 3.5 pp. 5-7, §5 \
    Theorem 5.1 and Corollary 5.2 pp. 10-11) and Krajicek2001 (Fund. Math. 170, §1 Def. 1.1 \
    p. 125 / IMPAN PDF p. 3). Proves a covering-number switching lemma using ordinary decision-\
    tree depth under independent 1 / M small random restrictions (sbiSwitching_prob_le; differing \
    from SBI Theorem 3.3 / Corollary 3.7's strong-representation height h(F|_ρ) under \
    2-restrictions), finite-counting existence of unsatisfiable expanding w-CNFs with 2^w * n \
    clauses surviving small restrictions with linear resolution width, and the existential \
    constant-k exponential lower bound for general (DAG-like) Res(k): for every k ≥ 1 and \
    w = 16 * k * (k + 1), for all sufficiently large n there exists an unsatisfiable w-CNF on \
    Fin n with 2^w * n clauses whose every DAG-like Res(k) refutation has size at least \
    2^(n^(1 / (4 * k * (k + 1))) / 2). High-probability 1 - o(1) random (4k² + 2)-CNF statements \
    (SBI Lemma 7.5 robustness and Theorem 7.7) and weak PHP^{2n}_n bounds up to \
    k ≤ √(log n / log log n) (SBI Theorem 6.16) are outside the scope of this module."
