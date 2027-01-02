/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Configuration`, `Deterministic` and `TapeLemmas`)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Facts about runs of multi-tape machines

Facts about work-tape updates, the distance a work head can travel, and the connection between
run paths and deterministic runs. The initial configuration is described in terms of words.

## Main results

* `Turing.Action.apply_workTapes_eq_ite`.
* `Turing.MultiTapeTM.abs_workTapePos_runFrom_le`: after `t` steps a work head is within `t` cells
  of the origin.
* `Turing.MultiTapeTM.initCfg_eq_wordsCfg`: the initial configuration has blank work tapes.
* `Turing.MultiTapeTM.runFrom_eq_of_runPath`: a path to a halted configuration, read as a run.
* `Turing.MultiTapeTM.runsInSpace_iff`: the shared space bound, read on the run of a deterministic
  machine.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.runFrom_of_le`: a machine that computes within time
  `t` has halted with its output after any number of steps from `t` on.
-/

public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-! ### Work tapes -/

/-- The contents of a work tape after applying an action: the written symbol under the head, if
the action writes one, and the old contents elsewhere. -/
theorem Action.apply_workTapes_eq_ite (a : Action k Symbol State) {input : List Symbol}
    (cfg : Cfg k Symbol State input) (i : Fin k) (z : ℤ) :
    (a.apply cfg).workTapes i z =
      if z = cfg.workTapePos i then ((a.workTapes i).1).getD (cfg.workTapes i z)
      else cfg.workTapes i z := by
  simp only [Action.apply_workTapes]
  rcases (a.workTapes i).1 with _ | s <;> split_ifs with hz <;> simp [hz]

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State}

/-- The final configuration is included: in `duration` steps a head is within `duration`
cells of its starting position. This holds for negative tape positions and halted prefixes. -/
theorem workTapePos_runFrom_abs_sub_le (tm : MultiTapeTM k Symbol State) {input : List Symbol}
    (cfg : Cfg k Symbol State input)
    (duration : ℕ) (tape : Fin k) :
    |(tm.runFrom cfg duration).workTapePos tape - cfg.workTapePos tape| ≤ (duration : ℤ) := by
  induction duration with
  | zero => simp [runFrom]
  | succ duration ih =>
    rw [runFrom_succ]
    have hs := abs_le.mp (MultiTapeNTM.Step.workTapePos_le
      (step_iff.mpr rfl : tm.Step (tm.runFrom cfg duration) _) tape)
    have hi := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> push_cast <;> omega

/-- After `t` steps from the initial configuration, a work head is within `t` cells of the
origin. -/
theorem abs_workTapePos_runFrom_le (x : List Symbol) (t : ℕ) (i : Fin k) :
    |(tm.runFrom (tm.initCfg x) t).workTapePos i| ≤ t := by
  simpa only [MultiTapeNTM.initCfg, Cfg.init, sub_zero] using
    tm.workTapePos_runFrom_abs_sub_le (tm.initCfg x) t i

/-- The initial configuration is the configuration with the input and blank work tapes. -/
theorem initCfg_eq_wordsCfg (input : List Symbol) :
    tm.initCfg input = wordsCfg input (some tm.q₀) (fun _ => []) [] :=
  Cfg.init_eq_wordsCfg _ _

/-- A path of a deterministic machine to a halted configuration gives the run from its head at
any later step. -/
theorem runFrom_eq_of_runPath {input : List Symbol} {p : tm.RunPath input} (hp : p.last.Halted)
    {t : ℕ} (ht : p.time ≤ t) : tm.runFrom p.head t = p.last := by
  rw [runPath_last_eq_runFrom] at hp ⊢
  exact runFrom_eq_of_halt tm _ ht hp

/-- A deterministic machine satisfying the shared space bound `s` uses at most `s` cells in every
prefix of its run. -/
theorem space_le_of_runsInSpace {input : List Symbol} {s : ℕ} (h : tm.RunsInSpace input s)
    (t : ℕ) : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s :=
  h (MultiTapeNTM.ComputationPath.ofDeterministic tm input t)

/-- A deterministic machine satisfies the shared space bound `s` exactly when every prefix of its
run uses at most `s` cells. -/
theorem runsInSpace_iff {input : List Symbol} {s : ℕ} :
    tm.RunsInSpace input s ↔
      ∀ t, (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s := by
  refine ⟨space_le_of_runsInSpace, fun h p => ?_⟩
  rw [p.eq_ofDeterministic]
  exact h _

/-- A machine that computes `out` within time `t` has halted with output `out` after any number of
steps from `t` on. -/
theorem ComputesInTimeAndSpace.runFrom_of_le {x out : List Symbol} {t s J : ℕ}
    (h : tm.ComputesInTimeAndSpace x out t s) (hJ : t ≤ J) :
    (tm.runFrom (tm.initCfg x) J).Halted ∧ (tm.runFrom (tm.initCfg x) J).output = out := by
  obtain ⟨⟨u, hu, hout⟩, htime, -⟩ := h
  have hhalt := MultiTapeTM.runsInTime_iff_halted.mp htime
  rw [MultiTapeTM.runFrom_eq_of_halt tm _ hJ hhalt]
  refine ⟨hhalt, ?_⟩
  rcases le_total u t with hut | htu
  · exact (congrArg Cfg.output (MultiTapeTM.runFrom_eq_of_halt tm _ hut hu)).trans hout
  · exact (congrArg Cfg.output (MultiTapeTM.runFrom_eq_of_halt tm _ htu hhalt)).symm.trans hout

end MultiTapeTM

/-- The path of the first `t` steps from `cfg` ends where the run does. -/
@[simp]
theorem MultiTapeNTM.RunPath.last_ofDeterministic (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (t : ℕ) :
    (RunPath.ofDeterministic tm cfg t).last = tm.runFrom cfg t :=
  rfl

end Turing
