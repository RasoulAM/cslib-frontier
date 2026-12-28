/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.Select.MedianFive

/-!
# Median selection in six comparisons
-/

register_result "median-of-five-six-comparisons" where
  title := "Six comparisons suffice to select the median of five"
  topic := "comparison selection"
  sources := [
    { paper := RuzickaWiedermann1979, theorem := "Fig. 3",
      locator := "§2, p. 322, case 2b on p. 323 and Figure 3 on p. 324." }
  ]
  theorems := [Cslib.Query.eval_medianFive, Cslib.Query.medianFive_countQueries]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Ruzicka and \
    Wiedermann (1979) Aplikace matematiky 24(5) pp. 321-325 (DML-CZ PDF, SHA-256 cc2aabea, \
    verified via rendered page images), Section 2 p. 322, case 2b p. 323, and Figure 3 p. 324. \
    Verified medianIndex implements the exact uniform 6-comparison tree of Figure 3 and \
    eval_medianFive / medianFive_countQueries match the constructive upper bound with clean \
    total-preorder stability."
  scope := "The source selects the third largest of five distinct inputs. Lean's decision tree \
    returns the third occurrence in stable sorted order under any total preorder, breaking ties by \
    input position. Every Boolean comparison oracle induces exactly six queries. The result gives \
    the constructive upper bound. Worst-case optimality and average-case comparisons are separate."
