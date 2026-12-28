/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap

/-! # Exponential pivoting traps and block-pivoting contrast for P-matrix LCPs -/

register_result "murty-lemke-lcp-exponential-pivots" where
  title := "Murty–Lemke exponential 2^n - 1 and 2^n pivot traps for P-matrix LCPs"
  topic := "combinatorial optimization"
  sources := [
    { paper := Murty1978,
      theorem := unverified,
      locator := unverified },
    { paper := Lemke1965,
      theorem := "Section B (eqs. (9)–(11), Lemma 2, Theorem 4)",
      locator := "Management Science 11(7), pp. 685–688 (HAL hal-01885823v1, PDF pp. 6–9)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.LCP.isPMatrix_murtyUpperMatrix,
    Cslib.Algorithms.Lean.LCP.lcp_unique_of_unitUpperTriangular,
    Cslib.Algorithms.Lean.LCP.murtyLCP_unique,
    Cslib.Algorithms.Lean.LCP.murtyBardRun_exact,
    Cslib.Algorithms.Lean.LCP.murtyMostNegativeRun_exact,
    Cslib.Algorithms.Lean.LCP.lemkeRun_murty_exact,
    Cslib.Algorithms.Lean.LCP.exists_lemkeRun_murty_eq_outOfFuel_iff
  ]
  corollaries := [
    Cslib.Algorithms.Lean.LCP.compW_sub_mulVec_compZ_upperBasicVal,
    Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray,
    Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray_neg_iff,
    Cslib.Algorithms.Lean.LCP.upperPrincipalRun_sound,
    Cslib.Algorithms.Lean.LCP.compW_compZ_murty_top,
    Cslib.Algorithms.Lean.LCP.lemkeConeVal_eq,
    Cslib.Algorithms.Lean.LCP.lemkeCone_nonneg_iff
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    all seven theorems and seven corollaries in MurtyLemkeTrap were inspected and show no internal \
    defects, but Murty (1978) is paywalled and Lemke (1965) could not be re-retrieved in this pass \
    without bypassing an anti-bot gate on HAL (prior check verified Lemke1965 via HAL \
    hal-01885823v1, SHA-256 31088d1f, Management Science 11(7) pp. 681-689, eqs. (9)-(11) and \
    Theorem 4 on pp. 685-688 / PDF pp. 6-9). Not yet verified."
  scope := "Over any linearly ordered field K, Murty's parametric unit upper-triangular P-matrix \
    LCP family murtyLCP α n (M_α = (Simplex.avisChvatalMatrix α n)ᵀ, q_α(i) = -α^(n - 1 - i)) \
    has every principal minor equal to 1 > 0 (isPMatrix_murtyUpperMatrix) and unique solution \
    murtyUniqueSolution hα n (lcp_unique_of_unitUpperTriangular, murtyLCP_unique; historical \
    background: Samelson–Thrall–Wesler 1958, Stickney–Watson 1978, Szabó–Welzl 2001). Starting \
    from the all-slack basis, both Murty's smallest-index Bard rule (α > 0, murtyBardRun_exact) \
    and the most-negative pivoting rule (1 ≤ α, including Murty's unscaled α = 1 instance, \
    murtyMostNegativeRun_exact) execute exact 2^n - 1 pivots via backward-substitution principal \
    pivoting upperPrincipalRun (sound for unit upper-triangular matrices). At α = 2 with covering \
    vector d = 1 and n ≥ 1, Lemke's complementary pivot algorithm lemkeRun (executed via \
    Simplex.Dictionary.pivot) visits all 2^n complementary cones and terminates at the unique \
    solution in exact 2^n nondegenerate pivots with z_0(k) = 2^(n - 1) / k (lemkeRun_murty_exact, \
    exists_lemkeRun_murty_eq_outOfFuel_iff). Counts exact algebraic pivots only; no bit-length or \
    Turing-machine time complexity is certified."

register_result "kostreva-block-pivot-murty-lcp" where
  title := "Kostreva simultaneous block principal pivoting solves Murty's P-matrix LCP in n steps"
  topic := "combinatorial optimization"
  sources := [
    { paper := Kostreva1978,
      theorem := unverified,
      locator := unverified },
    { paper := Murty1978,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun_sound,
    Cslib.Algorithms.Lean.LCP.kostrevaBlockRun_exact
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Lean statements in PrincipalPivot.lean were inspected and show no internal defects, but \
    Kostreva (1978) (LAA 21(3):207-215, DOI 10.1016/0024-3795(78)90083-6, ScienceDirect HTTP 403) \
    and Murty (1978) (paywalled) could not be retrieved for direct verification. Not yet verified."
  scope := "Over any linearly ordered field K, Kostreva's simultaneous all-switches block \
    principal pivoting runner upperKostrevaBlockRun (sound for unit upper-triangular matrices via \
    upperKostrevaBlockRun_sound) started from the all-slack basis on murtyLCP α n (α > 0) \
    terminates at the feasible reflected-Gray basis grayBasis n (2^n - 1) in exact n block steps \
    (exhausting fuel iff f < n; kostrevaBlockRun_exact). Counts exact algebraic block pivots \
    only; general-matrix block pivoting and bit-length/TM runtime are not formalized."
