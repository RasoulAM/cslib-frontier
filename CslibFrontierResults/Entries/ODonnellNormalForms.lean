/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.NormalFormSize
import CslibFrontier.Logics.Propositional.DNF.Complexity
import CslibFrontier.Logics.Propositional.DNF.Monotone

/-!
# Collected results: normal forms of Boolean functions
-/

register_result "odonnell-decision-tree-normal-forms" where
  title := "Size and width of the two normal forms of a decision tree"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 4.5",
      locator := "arXiv:2105.10386v1, §4.1, printed p. 94, with Definition 3.14 on p. 74" }
  ]
  theorems := [
    Cslib.DecisionTree.length_toDNF_add_length_toCNF_le,
    Cslib.DecisionTree.nodup_of_mem_toCNF
  ]
  corollaries := [
    Cslib.DecisionTree.eval_toDNF, Cslib.DecisionTree.eval_toCNF,
    Cslib.DecisionTree.length_le_depth_of_mem_toDNF,
    Cslib.DecisionTree.length_le_depth_of_mem_toCNF,
    Cslib.DecisionTree.nodup_of_mem_toDNF
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.1, Proposition 4.5, printed p. 94, and Definition \
    3.14, printed p. 74): opened toDNF, toCNF, and all seven registered theorems and corollaries \
    in NormalFormSize.lean and NormalForm.lean; statements faithfully formalize and strengthen \
    Proposition 4.5."
  scope := "The path DNF and CNF compute the tree. Each term and clause uses distinct \
    variables and has length at most the depth. The combined number of terms and clauses \
    is at most the number of leaves, even if the tree repeats queries."

register_result "odonnell-dnf-complexity" where
  title := "Minimum DNF size and width, truth tables and Boolean duality"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 4.3 and Exercises 4.1–4.2",
      locator := "arXiv:2105.10386v1, §4.1 and §4.6, printed pp. 93–94 and 107" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.minSize_le_iff, Cslib.Logic.PL.DNF.minWidth_le_iff,
    Cslib.Logic.PL.DNF.exists_bounded, Cslib.Logic.PL.CNF.eval_as_dnf
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.1 Definition 4.3 pp. 93-94 and §4.6 Exercises \
    4.1-4.2 p. 107): minSize/minWidth attainment with distinct variables per term, the 2^n size / \
    n width DNF construction, and CNF-as-DNF Boolean duality match the source faithfully."
  scope := "Every n-bit Boolean function has a DNF of size at most 2^n and width at most n. \
    The separate minima over all list formulas are attained with distinct variables per term. \
    Reading a CNF as a DNF without changing literal signs computes the Boolean dual."

register_result "odonnell-monotone-dnf" where
  title := "Monotone functions and positive DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.3",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 107" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.Positive.monotone,
    Cslib.Logic.PL.DNF.monotone_iff_exists_positive,
    Cslib.Logic.PL.DNF.exists_not_positive_of_nonempty
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.6, printed p. 107, Exercise 4.3; Def 4.1 p. 93): \
    Positive.monotone, monotone_iff_exists_positive, and exists_not_positive_of_nonempty match all \
    three parts of Exercise 4.3, with the nonpositive witness enforcing distinct variables per \
    term to respect Def 4.1."
  scope := "Over finite variable types, monotone Boolean functions are exactly those with \
    a DNF using only positive literals. With a variable available, a DNF with a negative \
    literal can also compute a monotone function, even with distinct variables per term."
