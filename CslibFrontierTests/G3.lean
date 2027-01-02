/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (ordinary-import client for G₃)

import CslibFrontier.Computability.Complexity.Problems.G3.Clock

/-! An ordinary-import client of the concrete position checks and finite winning stages. -/

set_option linter.privateModule false

namespace CslibFrontierTests.G3

open Cslib.Complexity Cslib.Logic.PL

private def opening : G3Instance where
  secondToMove := false
  firstBits := [false, false]
  secondBits := [false]
  firstLoses := [List.replicate 12 (1, false)]
  secondLoses := [[(2, true)], [(2, false)]]

/-- A term with twelve literal occurrences is allowed. I's second flip is legal and leaves II
with no legal reply. -/
example : opening ∈ Cslib.Complexity.G3 := by
  refine mem_G3.mpr ⟨by decide, G3Instance.forcesWin_iff.mpr ⟨1, ?_⟩⟩
  apply G3Instance.winsWithin_succ_iff.mpr
  refine Or.inr ?_
  change ∃ i, opening.Legal i ∧ G3Instance.WinsWithin 0 (opening.flip i)
  refine ⟨1, by decide, G3Instance.winsWithin_zero_iff.mpr ⟨by decide, ?_⟩⟩
  intro j hj
  have hj' : j < 1 := hj.1
  have hzero : j = 0 := by omega
  subst j
  exact (by decide : ¬ (opening.flip 1).Legal 0) hj

/-- A guard adds four occurrences, so an eight-occurrence check still gives a valid game. -/
example :
    (G3WriteBlock.initialPosition
      ([List.replicate 8 (Sum.inl 0, true)] : CNF (Fin 1 ⊕ Fin 1)) (fun _ => false)).Valid := by
  apply G3WriteBlock.initialPosition_valid
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  decide

end CslibFrontierTests.G3
