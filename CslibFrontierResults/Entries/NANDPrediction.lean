/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.NANDPrediction

/-!
# Collected results: prediction in synchronous NAND networks

The reduction uses monotone circuit value. Each pair of ticks restores the input bits
and computes one more level of gates, without computing the depth in the reduction.
-/

register_result "nand-prediction" where
  title := "P-completeness of predicting one bit of a synchronous NAND network"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [Cslib.Complexity.NANDPrediction.logSpaceComplete]
  scope := "The initial bits, wiring, unary tick count and binary output position are supplied \
    together. At every tick the same list of NAND nodes reads the preceding row. Each node \
    takes two binary addresses; repeated addresses, self-loops and cycles are allowed. \
    Require one node per bit, in-range addresses throughout and a valid output, even at \
    time zero. Reject violations and non-NAND nodes. The selected bit must be true after \
    exactly the given number of ticks. Completeness uses deterministic logspace many-one \
    reductions. The wiring is arbitrary, not restricted to a lattice."
