/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SetCover.NPComplete
import CslibFrontier.Computability.Complexity.Problems.SetPacking
import CslibFrontier.Init

/-!
# Set Packing and Set Covering concrete witnesses

Concrete checks of the packing test `SetPacking.isPacking`, a Set Packing yes-instance, the
reduction `IndependentSet.toSetPacking`, a yes-instance of Karp's `SET COVERING` (`SetCovering`),
and both branches of the reduction `HittingSet.toSetCovering`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Problems.SetSystems

open Cslib.Complexity

/-- `[1, 2]` and `[4]` are disjoint, while `[1, 2]` and `[2, 3]` share `2`. A position outside the
list is rejected rather than read as an empty set. -/
example : SetPacking.isPacking [[1, 2], [2, 3], [4]] [0, 2] = true ∧
    SetPacking.isPacking [[1, 2], [2, 3], [4]] [0, 1] = false ∧
    SetPacking.isPacking [] [0] = false ∧ SetPacking.isPacking [[1]] [0, 3] = false := by
  decide

/-- Two copies of the empty set occupy two positions and are disjoint. -/
example : SetPacking.isPacking [[], []] [0, 1] = true := by decide

/-- The sets at positions `0` and `2` of `[[1, 2], [2, 3], [4]]` form a packing of size `2`. -/
example : (⟨[[1, 2], [2, 3], [4]], 2⟩ : SetPackingInstance) ∈ SetPacking :=
  ⟨{0, 2}, by decide, by decide, by decide⟩

/-- On the path `0 - 1 - 2`, vertex `v` gets the positions of the edges at `v`: the end vertices
`0` and `2` get the disjoint sets `[0]` and `[1]`, matching the independent set `{0, 2}`. -/
example : (IndependentSet.toSetPacking ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 2⟩).sets =
    [[0], [0, 1], [1]] := by
  rfl

/-- A vertex declared twice gets one set, so an isolated vertex contributes one empty set, not
two disjoint ones. -/
example : (IndependentSet.toSetPacking ⟨⟨[0, 0], []⟩, 2⟩).sets = [[]] := by
  rfl

/-- In Karp's `SET COVERING`, the members `[1, 2]` and `[2, 3]` of `[[1, 2], [2, 3], [3]]` cover
its union `{1, 2, 3}`, so `k = 2` is enough. -/
example : (⟨[[1, 2], [2, 3], [3]], 2⟩ : SetCoveringInstance) ∈ SetCovering :=
  ⟨{0, 1}, by unfold SetSystem.IsCover; decide, by decide⟩

/-- Every listed subset meets the ground list `[1, 2]`, so the reduction returns the family of the
incidence dual: ground element `v` gives the positions of the subsets containing `v`. -/
example : HittingSet.toSetCovering ⟨⟨[1, 2], [[1], [1, 2]]⟩, 1⟩ = ⟨[[0, 1], [1]], 1⟩ := by
  rfl

/-- The subset `[2]` meets no ground element, so no hitting set exists, and the reduction returns
the family `[[0]]` with budget `0`, which has no cover. -/
example : HittingSet.toSetCovering ⟨⟨[1], [[1], [2]]⟩, 1⟩ = ⟨[[0]], 0⟩ := by
  rfl

end CslibFrontierTests.Computability.Complexity.Problems.SetSystems
