/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.EditDistance.Unit

/-! # Collected results on edit distance -/

register_result "unit-edit-distance-sequential" where
  title := "Levenshtein distance is the minimum number of sequential single-letter edits"
  topic := "string algorithms"
  sources := [
    { paper := WagnerFischer1974, theorem := "Theorem 1",
      locator := "§3, p. 171, following properties (P1) and (P2) on pp. 169–170; \
        edit sequences and the metric criterion in §2, p. 169" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.EditDistance.isLeast_editDist_unit,
    Cslib.Algorithms.Lean.EditDistance.editDist_unit_comm,
    Cslib.Algorithms.Lean.EditDistance.editDist_unit_triangle,
    Cslib.Algorithms.Lean.EditDistance.editDist_unit_eq_zero_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    WagnerFischer1974 J. ACM 21(1) Section 2 p. 169 and Section 3 Theorem 1 pp. 169-171 \
    (https://computingbiology.github.io/docs/wagner1974.pdf, SHA-256 0df02c501fb92de7): all 6 \
    criteria pass. isLeast_editDist_unit and the three unit metric laws in EditDistance/Unit.lean \
    faithfully formalize the unit-cost Levenshtein specialization of Theorem 1 and the Section 2 \
    metric remark."
  scope := "Unit-cost specialization to finite words over an alphabet with decidable equality. \
    Insertions, deletions and changes to a different letter cost one and can be performed \
    anywhere in each successive word. A free aligned match contributes zero steps."
