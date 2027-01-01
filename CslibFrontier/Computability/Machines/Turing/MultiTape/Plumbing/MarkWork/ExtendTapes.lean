/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Plumbing/MarkWork.lean`)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# Marking immediately left of a selected work-tape head

`Turing.MultiTapeTM.runFrom_markWork_tapeEmb` describes the halted two-step run of
`markWork` on a selected tape as an update of one cell in the starting configuration.
-/

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

/-- After two steps from its initial state on tape `i`, the marker is halted with `write` in the
cell immediately left of that tape's initial head. All head positions, the output, and the
contents of every other cell are preserved. -/
public theorem runFrom_markWork_tapeEmb {k : ℕ} (write : Option Symbol) (i : Fin k)
    (cfg : Cfg k Symbol MarkWorkState input)
    (hcfg : cfg.state = some (markWork Symbol write).q₀) :
    ((markWork Symbol write).extendTapes (tapeEmb i)).runFrom cfg 2 =
      { cfg with
        state := none
        workTapes := Function.update cfg.workTapes i
          (Function.update (cfg.workTapes i) (cfg.workTapePos i - 1) write) } := by
  simp only [runFrom_tapeEmb, oneTapeCfg, hcfg, runFrom_markWork, embed_tapeEmb,
    Function.update_eq_self]

end Turing.MultiTapeTM
