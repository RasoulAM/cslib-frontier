/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.StateTransition
import Mathlib.Data.List.MinMax

/-!
# Counter machines

A counter machine (Minsky machine, register program) [Minsky1967] has finitely many registers
holding natural numbers and a program of numbered instructions. An increment instruction adds one
to a register and moves to a given instruction; a decrement instruction subtracts one from a
nonzero register and moves to one instruction, or moves to another instruction when the register
is zero. The machine halts when its program counter names no instruction.

A run on input `n` starts at instruction `0` with `n` in register `0` and all other registers
zero (`CounterMachine.init`). `CounterMachine.Halts M n` says that this run halts.

## Main definitions

* `Cslib.Machines.CounterMachine.Instr`, `Cslib.Machines.CounterMachine`: instructions and
  programs.
* `Cslib.Machines.CounterMachine.Cfg`, `Cslib.Machines.CounterMachine.step`: configurations and
  the step function, in the form of Mathlib's `StateTransition`.
* `Cslib.Machines.CounterMachine.init`, `Cslib.Machines.CounterMachine.Halts`: the run on an input
  and its halting.
* `Cslib.Machines.CounterMachine.maxRegister`: a bound on the registers the program names
  (`Cslib.Machines.CounterMachine.reg_lt_maxRegister`).

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines

namespace CounterMachine

/-- An instruction of a counter machine. Targets are instruction numbers; a target that names no
instruction halts the machine. -/
inductive Instr
  /-- Add one to register `r`, then go to instruction `next`. -/
  | inc (r next : ℕ)
  /-- If register `r` is nonzero, subtract one from it and go to `next`; otherwise go to
  `onZero`. -/
  | dec (r next onZero : ℕ)
  deriving DecidableEq

/-- The register an instruction acts on. -/
@[expose] def Instr.reg : Instr → ℕ
  | .inc r _ | .dec r _ _ => r

end CounterMachine

/-- A counter machine: its program, a list of instructions numbered from `0`. -/
structure CounterMachine where
  /-- The instructions, numbered by their positions. -/
  prog : List CounterMachine.Instr
  deriving DecidableEq

namespace CounterMachine

/-- A configuration: the number of the current instruction and the register contents. -/
structure Cfg where
  /-- The program counter. -/
  pc : ℕ
  /-- The contents of the registers. -/
  regs : ℕ → ℕ

variable (M : CounterMachine)

/-- One step of the machine, or `none` when the program counter names no instruction. -/
@[expose] def step (c : Cfg) : Option Cfg :=
  match M.prog[c.pc]? with
  | none => none
  | some (.inc r next) => some ⟨next, Function.update c.regs r (c.regs r + 1)⟩
  | some (.dec r next onZero) =>
    if c.regs r = 0 then some ⟨onZero, c.regs⟩
    else some ⟨next, Function.update c.regs r (c.regs r - 1)⟩

/-- The initial configuration on input `n`: instruction `0`, `n` in register `0`, other registers
zero. -/
@[expose] def init (n : ℕ) : Cfg := ⟨0, Function.update (fun _ => 0) 0 n⟩

/-- The run of `M` on input `n` halts. -/
@[expose] def Halts (n : ℕ) : Prop := (StateTransition.eval M.step (init n)).Dom

/-- The run of `M` on input `n` halts exactly when it has a final configuration. -/
theorem halts_iff {n : ℕ} : M.Halts n ↔ ∃ c, c ∈ StateTransition.eval M.step (init n) :=
  Part.dom_iff_mem

/-- One more than the largest register named by the program; registers from `maxRegister` on are
never touched. -/
@[expose] def maxRegister : ℕ := (M.prog.map fun i => i.reg + 1).foldr max 0

/-- Every instruction of the program acts on a register below `maxRegister`. -/
theorem reg_lt_maxRegister {M : CounterMachine} {i : Instr} (h : i ∈ M.prog) :
    i.reg < M.maxRegister :=
  List.le_max_of_le' 0 (List.mem_map_of_mem (f := fun i => i.reg + 1) h) le_rfl

theorem step_eq_none_iff (c : Cfg) : M.step c = none ↔ M.prog.length ≤ c.pc := by
  unfold step
  rcases h : M.prog[c.pc]? with _ | ⟨_ | _⟩
  · simpa using List.getElem?_eq_none_iff.mp h
  · simp [List.getElem?_eq_some_iff.mp h |>.1]
  · have := (List.getElem?_eq_some_iff.mp h).1
    rw [iff_false_intro (Nat.not_le.mpr this)]
    split <;> (try split) <;> simp_all

end CounterMachine

end Cslib.Machines
