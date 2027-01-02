/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.NOF.Tiling

/-!
# Jukna's number-on-forehead tiling lower bound
-/

register_result "jukna-nof-tiling-lower-bound" where
  title := "The number-on-forehead tiling lower bound"
  topic := "communication complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Lemma 5.9 (number-on-forehead communication lower bound by the tiling number)",
      locator := "Author draft bool-V7.pdf (SHA-256 c8eef12631c393e1), §5.4, printed p. 140 \
        (PDF p. 147); model and cost on printed pp. 138–140 (PDF pp. 145–147)" }
  ]
  theorems := [Cslib.Communication.NOF.tilingNumber_le_two_pow_of_ecomplexityFun_le]
  review := .recorded
  scope := "For arbitrary coordinate and output types, bounds the minimum size of a finite \
    partition into monochromatic cylinder intersections by two to the power of any feasible \
    deterministic NOF bit budget. On the book's nonempty finite input product with at least \
    two players, the tiling number is positive and the optimal cost is finite, so this is \
    equivalent to the rounded-up logarithmic lower bound. The ViewProtocol truncation theorem \
    identifies feasible structural-depth budgets with feasible worst-case bit budgets on actual \
    inputs, not the two costs on a fixed tree. Empty input spaces and functions with no finite \
    protocol are outside the literal logarithmic formulation. The author draft was inspected; \
    published pagination was not."
