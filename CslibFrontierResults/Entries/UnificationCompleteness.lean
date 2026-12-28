/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Unification.Completeness

/-!
# Collected results: logspace P-completeness of explicit finite unifiability
-/

register_result "explicit-finite-unification-logspace-p-complete" where
  title := "Explicit finite first-order unifiability is P-complete under logspace reductions"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Unification on strings, Proposition 1, naive-unification and Theorem 2 \
        (finite decision adaptation)",
      locator := "MIT-LCS-TM-257 (Nov 1983), Abstract (p. 1), Sections 1 (pp. 1-2), 2.2 \
        Proposition 1 (pp. 4-6), 3 naive-unification (p. 7), and 4 Theorem 2 (pp. 9-10)" }
  ]
  theorems := [Cslib.Complexity.Unification.logSpaceComplete]
  corollaries := [
    Cslib.Complexity.Unification.mem_unifiable_iff_validEquivalence,
    Cslib.Complexity.Unification.isLeast_related,
    Cslib.Complexity.Unification.solve_eq_true_iff_homogeneous_and_acyclic,
    Cslib.Complexity.Unification.solve_eq_true_iff,
    Cslib.Complexity.Unification.computableInPolyTime_solve,
    Cslib.Complexity.Unification.mem_P,
    Cslib.Complexity.Unification.logSpaceHard_of_subset,
    Cslib.Complexity.Unification.logSpaceHard,
    Cslib.Complexity.Unification.mcvToUnification_mem_iff,
    Cslib.Complexity.Unification.mcvToUnification_mem_unifiable_iff,
    Cslib.Complexity.Unification.computableInLogSpace_mcvToUnification,
    Cslib.Complexity.Unification.logSpaceReducible_compl_monotoneCircuitValue
  ]
  scope := "Logspace many-one P-completeness of deciding unifiability for two explicit \
    finite terms over one binary constructor and two constants. Each prefix symbol is a \
    framed binary number. The multitape upper bound uses Horn forward chaining and extends \
    to any signature with polynomial-time access to the variable tag and function arity."
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    DworkKanellakisMitchell1984 MIT-LCS-TM-257 (Nov 1983, SHA-256 eb5d5b3e): verified Abstract (p. \
    1), Sec. 1 (pp. 1-2), Sec. 2.2 Proposition 1 (p. 5), Sec. 3 naive-unification (p. 7), and Sec. \
    4 Theorem 2 (pp. 9-10); typeset JLP 1(1) 1984 pagination (pp. 35-46) was not separately \
    verified. Unification.logSpaceComplete and its 12 corollaries match with documented \
    multitape/decision-predicate conventions. Pinned source: Dwork-Kanellakis-Mitchell \
    MIT-LCS-TM-257 pre-publication technical report \
    (https://groups.csail.mit.edu/tds/papers/Dwork/TM-257.pdf, Nov 1983, 20 pp., SHA-256 \
    eb5d5b3e64d763a9). Model/conventions notes: DKM use RAM conventions and ask for a most general \
    unifier graph on success (p. 40); we use the string representation (p. 38) and the decision \
    predicate (p. 39). DKM cite earlier work for membership in P; we implement §3 by Horn \
    saturation. The same circuit reduction gives the lower bound for possibly infinite solutions \
    on explicit inputs in explicit-unrestricted-unification-logspace-p-complete; \
    term-dag-finite-unification and term-dag-unrestricted-unification cover the two forms of \
    unifiability on shared inputs."
