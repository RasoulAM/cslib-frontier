/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.Honesty

/-! # Computable graphs of honest partial functions -/

register_result "blum-honest-graph" where
  title := "Every honest partial function has a computable graph"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.14(c) (with Definition VII.2.13)",
      locator := "printed p. 36 (author PDF p. 47); definition printed p. 35 (author PDF p. 46)" }
  ]
  theorems := [Cslib.BlumComplexity.BlumMeasure.computablePred_graph_of_isHonest]
  scope := "For any Blum measure on Mathlib's fixed acceptable numbering Nat.Partrec.Code, \
    a partial function honest for a total computable g has a computable graph. The proof uses \
    exact optional answers for the finite prefix and checks the witness at cost g x z for \
    each proposed output z at or above the cutoff. The hint refers to Exercise VII.2.10(b) \
    (printed p. 34, author PDF p. 45); here the code tested and the code evaluated are the \
    same honesty witness. The result gives neither a graph decider uniform in indices of \
    honest functions nor a decision procedure for their domains. \
    Author PDF: https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47 \
    (SHA-256 e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588)."
