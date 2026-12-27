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
  scope := "For every width w and tribe count s, the least number of clauses in a CNF \
    computing the disjunction of s disjoint conjunctions of w variables is w^s. The lower \
    bound permits either literal polarity and unrestricted clause lengths. The matching \
    construction uses one positive literal from each tribe in every clause."
