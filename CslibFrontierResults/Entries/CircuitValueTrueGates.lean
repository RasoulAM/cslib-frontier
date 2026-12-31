/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.TrueGates

/-!
# Collected results: counting true gates in Boolean circuits

Greenlaw, Hoover and Ruzzo (1995, A.1.11, pp. 125–126) credit the circuit enlargement
idea to Serna. The results here concern a different error guarantee.
-/

register_result "circuit-value-true-gates" where
  title := "True gates: the sharp logspace error threshold and P-completeness of strict majority"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.CircuitValue.exists_trueGateEstimate_iff,
    Cslib.Complexity.CircuitValue.logSpaceHard_of_trueGateGap,
    Cslib.Complexity.StrictGateMajority.logSpaceComplete
  ]
  scope := "On encCircuitValue instances, let t count the true gates among all g internal gates, \
    including constants and unused gates but not inputs. For fixed natural numbers a and b, a \
    deterministic logspace machine can return a binary natural z with b·|z − t| ≤ a·g on every \
    instance iff b ≤ 2a or P = L for every instance encoding. For b > 0, g = 0 forces z = 0; \
    for b = 0 the bound is vacuous. For each fixed integer k ≥ 3, every language that, for \
    g > 0, accepts t/g ≥ 1 − 1/k and rejects t/g ≤ 1/k is P-hard. Intermediate fractions and \
    zero-gate circuits are unrestricted. Strict gate majority (2t > g) is P-complete and \
    rejects ties, including g = 0. Both hardness results use deterministic logspace many-one \
    reductions. Greenlaw, Hoover and Ruzzo A.1.11 is background only: it asks for a one-sided \
    estimate relative to t with accuracy supplied as input, not fixed two-sided error relative \
    to g."
