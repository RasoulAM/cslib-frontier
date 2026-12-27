/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SparseChecker

/-!
# Tests of the inputs of the checker for sparse networks

The words of a small network, and what the theorem on the program says about it.
-/

set_option linter.privateModule false

namespace Cslib.Algorithms.WordRAM.TemporalNetworks.SparseTests

open Cslib.WordRAM Cslib.Algorithms.TemporalNetworks

/-- A link from `0` to `1` with durations from `2` to `4`, where `0` must come `z` before `1`. -/
def early (z : ℤ) : SparseInstance where
  n := 2
  m := 1
  reqs := [(1, 0, -z)]
  act := fun _ => 0
  tgt := fun _ => 1
  lower := fun _ => 2
  upper := fun _ => 4
  wellFormed :=
    { lower_pos := fun _ => by simp
      lower_le_upper := fun _ => by simp
      tgt_injective := fun _ _ _ => Subsingleton.elim _ _ }
  act_ne_tgt := fun _ _ => by simp

-- Two time-points, one link and one requirement; then the requirement, and then the link.
example : (early 1).encode = [2, 1, 1, 1, 0, 3, 0, 1, 4, 8] := by decide +kernel

/-- One program answers for all requirements between the two time-points. -/
example : ∃ r C : ℕ, ∃ prog : Program .standard r, ∀ z w, Fits w (early z).wordBound →
    prog.Answers w (early z).encode ((early z).net.IsDynamicallyControllable .instantaneous)
      (C * 11) := by
  obtain ⟨r, C, prog, -, -, h⟩ := exists_sparse_checker
  exact ⟨r, C, prog, fun z w hw => h (early z) w hw ((early z).inputFits_encode hw)⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks.SparseTests
