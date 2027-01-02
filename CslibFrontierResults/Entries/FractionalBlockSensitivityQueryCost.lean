/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.Randomized.FractionalBlockSensitivity

/-! # Fractional block sensitivity and expected query cost -/

register_result "fractional-block-sensitivity-expected-query-cost" where
  title := "Fractional block sensitivity lower bounds the expected query cost at each input"
  topic := "query complexity"
  original := true
  sources := []
  theorems := [
    Cslib.RandomizedDecisionTree.Computes.scaled_fractionalBlockSensitivityAt_le_expectedCost
  ]
  scope := "A direct argument for a total Boolean function f and a finitely supported distribution \
    over deterministic decision trees whose error is at most ε on every input. For every x, \
    (1 − 2ε) fbs_x(f) is at most the expected query count on x, including repeats. \
    Kulkarni–Tal (CJTCS 2016, Article 8, §1, pp. 2–3) describe the measure and its link to \
    randomized certificate complexity, not this exact inputwise bound."
