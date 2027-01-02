/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.BestPrograms

/-! # Best programs modulo a computable bound for measured families -/

register_result "blum-best-programs" where
  title := "Measured families have best programs modulo one computable bound"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Proposition VII.2.15",
      locator := "printed pp. 36–37 (author PDF pp. 47–48)" }
  ]
  theorems := [Cslib.BlumComplexity.BlumMeasure.exists_best_program_of_measured]
  scope := "For an arbitrary Blum measure on the fixed numbering Nat.Partrec.Code and a \
    Primcodable-indexed family of partial functions with one computable graph predicate, \
    there is one total computable g. For each member, a single program b computes it exactly \
    and has cost at most g(x,k) for every sufficiently large defined input x when a competitor \
    for that same partial function costs k. The competitor is quantified after b and may \
    determine the cutoff. The source takes a computable enumeration of program indices; \
    here the graph test supplies programs on valid encoded indices by search and compilation. \
    Author PDF: https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47 \
    (SHA-256 e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588)."
