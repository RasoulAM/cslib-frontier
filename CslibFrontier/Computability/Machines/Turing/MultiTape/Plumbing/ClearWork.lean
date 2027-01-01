/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

import Mathlib.Algebra.BigOperators.Fin

/-!
# Workspace of the tape eraser

## Main results

* `Turing.MultiTapeTM.transformsInSpace_clearWork` counts cells in the eraser's interval.
* `Turing.MultiTapeTM.transformsInSpace_clearWork_tapeEmb` accounts for the unused tapes.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*}

/-- **The machine that clears its work tape** replaces the word on it by the empty word, in at most
`3 * (w.length + 1)` steps and `w.length + 2` cells. -/
public theorem transformsInSpace_clearWork (w : List Symbol) :
    TransformsInSpace (clearWork Symbol) (fun _ ws => ws 0 = w)
      (fun _ _ ws' emitted => ws' = (fun _ => []) ∧ emitted = [])
      (3 * (w.length + 1)) (w.length + 2) := by
  apply (transformsTapes_clearWork w).inSpace
  rw [Fin.sum_univ_one]
  simp
  omega

/-- **The machine that clears a work tape**, placed on tape `i` of a `k`-tape machine, replaces the
word on that tape by the empty word and leaves every other tape unchanged, in at most
`3 * (w.length + 1)` steps and `w.length + 1 + k` cells. -/
public theorem transformsInSpace_clearWork_tapeEmb (i : Fin k) (w : List Symbol) :
    TransformsInSpace ((clearWork Symbol).extendTapes (tapeEmb i)) (fun _ ws => ws i = w)
      (fun _ ws ws' emitted => ws' = Function.update ws i [] ∧ emitted = [])
      (3 * (w.length + 1)) (w.length + 1 + k) :=
  ((transformsInSpace_clearWork (Symbol := Symbol) w).tapeEmb i).imp (fun _ _ h => h)
    (fun _ ws ws' _ _ ⟨v, ⟨hv, he⟩, hws'⟩ => ⟨by rw [hws', hv], he⟩) le_rfl
    (by have := i.pos; lia)

end Turing.MultiTapeTM
