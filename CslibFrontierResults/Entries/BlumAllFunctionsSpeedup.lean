/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.AllFunctionsSpeedup

/-! # A Blum measure with speedup for every program -/

register_result "blum-all-functions-speedup" where
  title := "A Blum measure with uniform strict speedup for every program"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.17(d)",
      locator := "printed pp. 45–46 (author PDF pp. 56–57)" }
  ]
  theorems := [Cslib.BlumComplexity.exists_uniform_speedup_measure]
  scope := "Given a total computable comparison g(x,m), the theorem chooses a Blum measure \
    on the fixed numbering Nat.Partrec.Code, whereas the source changes the numbering. One \
    computable transformation p preserves exact partial evaluation, including divergence. \
    For each code c there is a cutoff, possibly depending on c, above which g(x,b) < a \
    whenever p(c) has cost b and c has cost a at x. This implies the source's no-best-program \
    conclusion up to g for total computable functions, for which both costs exist on every \
    input. No such consequence is claimed for arbitrary partial functions, nor is speedup \
    claimed for a measure fixed in advance."
