/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.Honesty

/-! # Uniform honesty for measured families of partial functions -/

register_result "blum-measured-family-honesty" where
  title := "One computable honesty bound for every member of a measured family"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.14(a) (with Definitions VII.2.9 and VII.2.13)",
      locator := "printed p. 36 (author PDF p. 47); definitions printed pp. 33-35 \
        (author PDF pp. 44-46)" }
  ]
  theorems := [Cslib.BlumComplexity.BlumMeasure.exists_isHonest_of_measured]
  scope := "For any Blum measure on Nat.Partrec.Code and any code family with a uniformly \
    computable graph, one total computable g bounds a program for each member on defined inputs \
    at or above a cutoff that may depend on the member's index, preserving divergence exactly. \
    The graph decider recovers the source's computable index map by unbounded search and uniform \
    compilation, without bounding the costs of the original codes. The proof enumerates code \
    indices by natural numbers and uses a finite sum instead of the hint's maximum. \
    Author PDF: https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47 \
    (SHA-256 e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588)."
