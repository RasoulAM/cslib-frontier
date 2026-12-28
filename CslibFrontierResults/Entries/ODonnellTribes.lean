/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Logics.Propositional.Tribes

/-!
# Collected results: Fourier coefficients and CNF size of Tribes
-/

register_result "odonnell-tribes-fourier-coefficients" where
  title := "The Fourier coefficients of Tribes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 4.14",
      locator := "arXiv:2105.10386v1, §4.2, printed p. 97" }
  ]
  theorems := [Cslib.BitString.fourierCoeff_signVal_tribes_empty,
    Cslib.BitString.fourierCoeff_signVal_tribes_of_ne_empty]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (2014), arXiv:2105.10386v1, SHA-256 624b3357, §4.2, printed p. 97, Proposition 4.14 (with sign \
    convention on p. 96): verified both Fourier coefficient formulas (T = empty and T != empty), \
    tribePart indexing, and exact sign convention true -> -1."
  scope := "For all w s : ℕ, Tribes_{w,s} is tribes w s on s * w bits, bit i of tribe j being \
    coordinate finProdFinEquiv (j, i), read as signs through signVal (true ↦ -1, the book's \
    True). A set T of coordinates is split into its parts tribePart T j : Finset (Fin w), the \
    book's T_j. With k = #{j | tribePart T j ≠ ∅} the number of tribes T meets, the \
    coefficient on ∅ is 2 (1 - 2^(-w))^s - 1, and on T ≠ ∅ (equivalently k > 0) it is \
    2 (-1)^(k + #T) 2^(-k w) (1 - 2^(-w))^(s - k). These are the book's two cases, with no \
    restriction on w or s."

register_result "odonnell-tribes-cnf-size" where
  title := "Exact CNF size of Tribes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.14",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 109, using Tribes on p. 96" }
  ]
  theorems := [Cslib.Logic.PL.CNF.isLeast_length_of_eval_eq_tribes]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (2014), arXiv:2105.10386v1, SHA-256 624b3357, §4.6, printed p. 109, Exercise 4.14 (using \
    Tribes on p. 96 and CNF size in Definition 4.4 on p. 94): verified \
    isLeast_length_of_eval_eq_tribes proves both the w^s CNF clause lower bound and matching upper \
    bound for all w, s."
  scope := "For every width w and tribe count s, the least number of clauses in a CNF \
    computing the disjunction of s disjoint conjunctions of w variables is w^s. The lower \
    bound permits either literal polarity and unrestricted clause lengths. The matching \
    construction uses one positive literal from each tribe in every clause."
