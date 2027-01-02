/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.ParityReduction

/-! # The Valiant–Vazirani reduction to odd satisfiability -/

register_result "arora-barak-valiant-vazirani-odd-sat" where
  title := "Arora–Barak: Valiant–Vazirani reduction from SAT to Odd-SAT"
  topic := "randomized complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Theorem 9.15",
      locator := "web draft dated 2007-01-08, §9.3.1, printed pp. 180–181 (PDF pp. 196–197)" }
  ]
  theorems := [Cslib.Complexity.ValiantVazirani.exists_polyTime_parityReduction]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-vv-25488 at \
    1d249cda947eabced03be994fd8bbb8de64cd851 against Definition 9.14, Theorem 9.15, Lemma 9.16, \
    and their proof in the 2007-01-08 web draft: \
    https://github.com/cslib-community/cslib-frontier/pull/25488#pullrequestreview-6581262019."
  scope := "One polynomial-time trial on a quantifier-free Boolean formula with n distinct \
    variables. For n > 0, the fixed-length fair-bit seed's prefix selects a row count modulo n, \
    giving each choice probability at least 2/(3n); the independent suffix has uniform affine \
    coefficients and offsets. \
    The output is a CNF, obtained by parsimonious compilation of the resulting verifier, rather \
    than an arbitrary Boolean formula. Unsatisfiable inputs always yield zero solutions; \
    satisfiable inputs yield odd parity with probability at least 1/(8 max(1,n)). With no \
    variables, every seed preserves the source count. Repetition and the RP consequence are \
    not part of this theorem."
