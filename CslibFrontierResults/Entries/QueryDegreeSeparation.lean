/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.DegreeSeparation

/-!
# Query complexity versus real polynomial degree separation (`log₃ 6`)

Result registry entry accompanying `DegreeSeparation.lean`. Records Kushilevitz's 6-variable
hemi-icosahedron function (`ODonnell2014`, Exercise 1.1(n) and Chapter 1 Notes) and its iterated
`log₃ 6` decision-tree versus degree separation (`NisanWigderson1995`, `unverified` pending direct
inspection of a primary copy).
-/

register_result "query-complexity-degree-separation" where
  title := "Kushilevitz / Nisan-Wigderson log₃ 6 separation between decision-tree depth and real \
    polynomial degree"
  topic := "query complexity"
  sources := [
    { paper := NisanWigderson1995, theorem := unverified, locator := unverified },
    { paper := ODonnell2014,
      theorem := "Chapter 1, Exercise 1.1(n) and Notes (base 6-variable hemi-icosahedron \
        function)",
      locator := "arXiv:2105.10386v1, Section 1.7, printed p. 34, Figure 1.2, and Chapter 1 \
        Notes, printed p. 41" }
  ]
  theorems := [
    Cslib.QueryComplexity.degree_kushilevitz6,
    Cslib.QueryComplexity.complexity_kushilevitzIter,
    Cslib.QueryComplexity.degree_kushilevitzIter,
    Cslib.QueryComplexity.complexity_eq_degree_rpow_kushilevitzIter
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, \
    commit f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BuhrmanDeWolf2002 CWI preprint dectree.pdf \
    (https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf, SHA-256 7002019660c498b6, \
    Sec. 4.3 Ex. 3 p. 11) and ODonnell2014 (https://arxiv.org/pdf/2105.10386.pdf, \
    SHA-256 624b33577351086b, Ch. 1 Ex. 1.1(n) p. 34, Fig. 1.2, and Notes p. 41). All four Lean \
    theorems in DegreeSeparation.lean are sound (degree 3 for kushilevitz6, complexity 6^t, \
    degree 3^t, and D(f) = deg(f)^(log_3 6)). Removed BuhrmanDeWolf2002 Sec. 4.3 Ex. 3 from \
    sources because it proves Nisan-Szegedy's 3-variable E12 separation (exponent log_2 3) and \
    mentions Kushilevitz only in a one-line parenthetical pointer to NisanWigderson1995 footnote \
    1 p. 560 without defining the 6-variable function or stating log_3 6. ODonnell2014 Ex. 1.1(n) \
    and Notes verify the base 6-variable hemi-icosahedron function crediting Kushilevitz / \
    NisanWigderson1995. Demoted from .agentReviewed to .recorded because NisanWigderson1995 \
    (footnote 1, p. 560) and KushilevitzNisan1997 are paywalled and not yet directly inspected \
    for the iterated log_3 6 separation."
  scope := "Deterministic decision-tree complexity DecisionTree.complexity versus exact real \
    multilinear polynomial degree QueryComplexity.degree on total Boolean functions BitString n \
    → Bool. Defines Kushilevitz's 6-variable hemi-icosahedron function kushilevitz6 (exact \
    degree 3, full sensitivity at 0; verified in ODonnell2014 Ch. 1 Ex. 1.1(n) p. 34, Fig. 1.2, \
    and Notes p. 41 crediting Kushilevitz / NisanWigderson1995) and its t-fold iterated \
    composition kushilevitzIter t on 6 ^ t variables, proving \
    DecisionTree.complexity (kushilevitzIter t) = 6 ^ t, degree (kushilevitzIter t) = 3 ^ t, \
    and (DecisionTree.complexity (kushilevitzIter t) : ℝ) = (degree (kushilevitzIter t) : ℝ) ^ \
    log₃ 6 for all t : ℕ. Secondary pointers: BuhrmanDeWolf2002 Sec. 4.3 Ex. 3 (CWI preprint \
    dectree.pdf, p. 11) treats Nisan-Szegedy's 3-variable E12 function (exponent log_2 3) and \
    only points parenthetically to NisanWigderson1995 footnote 1 (p. 560); NisanWigderson1995 \
    and KushilevitzNisan1997 are paywalled and have not been directly inspected (note that \
    DegreeSeparation.lean docstrings still carry a stale BuhrmanDeWolf2002 Ex. 3 attribution). \
    Communication-complexity log-rank corollaries are not included."
