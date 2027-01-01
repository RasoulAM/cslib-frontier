/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Plumbing/ExtendTapes.lean`)
-- vendored: `runFrom_embed` was introduced in CSLib at d1ce5d4eeefa13d9964d2b090d4363513bf6fee4.
-- This proof uses the current step homomorphism API.

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Runs from embedded tape configurations

`Turing.MultiTapeTM.runFrom_embed` states that embedding a configuration commutes with running
the machine on the selected tapes. The remaining tapes and heads stay fixed.
-/

public section

namespace Turing.MultiTapeTM

/-- Starting from an embedded configuration, running on the selected tapes for `t` steps gives
the embedding of the original run with the same extra tapes and heads. -/
theorem runFrom_embed {k k' : ℕ} {Symbol State : Type*} {input : List Symbol}
    (tm : MultiTapeTM k Symbol State) (e : Fin k ↪ Fin k') (c : Cfg k Symbol State input)
    (tapes : Fin k' → ℤ → Option Symbol) (heads : Fin k' → ℤ) (t : ℕ) :
    (tm.extendTapes e).runFrom (embed e c tapes heads) t =
      embed e (tm.runFrom c t) tapes heads := by
  simpa only [embedHom_apply] using runFrom_map (embedHom tm e tapes heads) c t

end Turing.MultiTapeTM
