/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.RegisterReduceRand.Structured
public import CslibFrontier.Computability.WordRAM.RegisterReduceRand.Flat

/-!
# Randomized lifting for the word-RAM three-register reduction

Umbrella module re-exporting the companion randomized correctness layer for
`CslibFrontier.Computability.WordRAM.RegisterReduce`.

## Module layout

* `CslibFrontier.Computability.WordRAM.RegisterReduceRand.Structured`: finite structured runs
  (`compileCode_execRandBounded`) and compositional distributional lifting
  (`compileCode_execCodeDistBounded`, `compileCode_execCodeDist_succ_width`).
* `CslibFrontier.Computability.WordRAM.RegisterReduceRand.Flat`: per-instruction flat-program
  fault-freeness, supremum halting-event probability preservation, almost-sure halting, and
  expected-time dilation (`reduceProgram_faultFree`, `reduceProgram_iSup_halted_eq`,
  `reduceProgram_almostSurelyHalts`, `reduceProgram_expectedTime_le` and corollaries).
-/
