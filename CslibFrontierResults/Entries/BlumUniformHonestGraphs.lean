/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.Honesty

/-! # Uniform graph decidability under an everywhere Blum cost bound -/

register_result "blum-uniform-honest-graphs" where
  title := "An everywhere cost bound gives a uniformly computable graph for the supplied codes"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.14(d) (with Definition VII.2.9)",
      locator := "printed p. 36 (author PDF p. 47); definition printed p. 33 (author PDF p. 44)" }
  ]
  theorems := [Cslib.BlumComplexity.BlumMeasure.computablePred_graph_of_cost_le]
  scope := "For any Blum measure on Mathlib's fixed acceptable numbering Nat.Partrec.Code, \
    if the supplied computable presentation h obeys the total computable bound g x z \
    whenever h e returns z at x, its graph predicate is computable uniformly in e, x, and z. \
    There are no exceptional inputs and no replacement presentation. The hint, Exercise \
    VII.2.10(b) (printed p. 34, author PDF p. 45), permits testing a possibly different code \
    with the same domain. The proof of (d) tests and runs the supplied code h e. \
    Author PDF: https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47 \
    (SHA-256 e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588)."
