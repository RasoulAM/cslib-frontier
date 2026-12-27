/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification

/-!
# Additional processors for a structured program

Programs with different processor counts may need to run in sequence
in the same processor pool. Extend every stage with idle lanes. Branches
and loops still choose their paths by reading shared words.

## Main results

* `Program.run_widen` preserves a successful execution including all
  three resource counters.
* `Program.FramedSpec.widen` transports its framed specification.
-/

public section

namespace Cslib.PRAM

namespace Program

variable {P Q M w : ℕ} {rule : WriteRule} {prog : Program P} {mem : Memory M w}

/-- Run a program on a larger pool. Only the original processors are active. -/
def widen (le : P ≤ Q) : Program P → Program Q
  | .skip => .skip
  | .stage s => .stage (.prefix Q s.lane)
  | .seq a b => .seq (widen le a) (widen le b)
  | .branch c a b => .branch c (widen le a) (widen le b)
  | .whileWithin fuel c body => .whileWithin fuel c (widen le body)

theorem run_widen {res : Result M w} (le : P ≤ Q) (h : prog.run rule mem = some res) :
    (prog.widen le).run rule mem = some res := by
  apply run_induction h (fun p m r => (p.widen le).run rule m = some r)
  · exact fun m => run_skip rule m
  · intro s m r ran
    rwa [widen, run_stage, Stage.run_prefix le]
  · exact fun _ _ _ _ _ => run_seq
  · intro c a b m test r eval branch
    rw [widen]
    apply run_branch eval
    simpa only [apply_ite (widen le)] using! branch
  · exact fun _ _ _ _ _ => run_while_stop
  · exact fun _ _ _ _ _ _ _ => run_while_step

theorem FramedSpec.widen {writes : Set (Fin M)} {limit : Usage} {post : Memory M w → Prop}
    (h : prog.FramedSpec rule mem writes limit post) (le : P ≤ Q) :
    (prog.widen le).FramedSpec rule mem writes limit post := by
  obtain ⟨out, run, ok⟩ := h
  exact ⟨out, run_widen le run, ok⟩

end Program

end Cslib.PRAM
