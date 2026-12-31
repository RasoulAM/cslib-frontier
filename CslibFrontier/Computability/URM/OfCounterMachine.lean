/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Basic
public import Cslib.Computability.URM.Execution
public import Mathlib.Computability.RE
import CslibFrontier.Computability.Machines.CounterMachine.Universal
import CslibFrontier.Computability.Machines.Memory.URM

/-!
# Unlimited register machines simulate counter machines

An unlimited register machine (`Cslib.URM`) [ShepherdsonSturgis1963] [Cutland1980] simulates
every counter machine (`Cslib.Machines.CounterMachine`) [Minsky1967]. A URM can increment a
register but cannot decrement one; it can only test two registers for equality. The simulation
therefore represents counter register `r` by the difference of the URM registers `2 * r` and
`2 * r + 1`, the first never below the second:

* `inc r next` becomes `S (2 * r)` followed by an unconditional jump `J 0 0 (3 * next)`, padded
  by a second copy of the jump to three instructions;
* `dec r next onZero` becomes `J (2 * r) (2 * r + 1) (3 * onZero)`, which jumps when the
  difference is zero, followed by `S (2 * r + 1)` and `J 0 0 (3 * next)`.

Counter instruction `pc` thus sits at URM address `3 * pc`, and both machines halt when the
program counter is past the program. The input `n` of the counter machine in register `0` is the
URM input `[n]`: register `0` holds `n` and register `1` holds `0`.

Together with the universality of counter machines, every recursively enumerable set of natural
numbers is the halting set of a URM program. The converse, and more generally the equivalence of
URM-computability with partial recursiveness, is treated separately (upstream cslib pull request
leanprover/cslib#1402); this file does not depend on it.

## Main definitions

* `Cslib.URM.ofCounterMachine`: the URM program simulating a counter machine.

## Main results

* `Cslib.URM.halts_ofCounterMachine_iff`: the program halts on `[n]` exactly when the counter
  machine halts on `n`.
* `Cslib.URM.exists_halts_iff_of_rePred`: every recursively enumerable predicate on `ℕ` is the
  halting set of some URM program on the inputs `[n]`.

## References

* [J. C. Shepherdson and H. E. Sturgis, *Computability of Recursive Functions*]
  [ShepherdsonSturgis1963]
* [N. J. Cutland, *Computability: An Introduction to Recursive Function Theory*][Cutland1980]
* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.URM

open Cslib.Machines StateTransition Function Relation

/-- The three URM instructions simulating one counter-machine instruction. -/
private def block : CounterMachine.Instr → List Instr
  | .inc r next => [.S (2 * r), .J 0 0 (3 * next), .J 0 0 (3 * next)]
  | .dec r next onZero => [.J (2 * r) (2 * r + 1) (3 * onZero), .S (2 * r + 1), .J 0 0 (3 * next)]

/-- The URM program simulating a counter machine: counter register `r` is the difference of the
URM registers `2 * r` and `2 * r + 1`, and counter instruction `pc` starts at address `3 * pc`. -/
def ofCounterMachine (M : CounterMachine) : Program := M.prog.flatMap block

private theorem length_block (i : CounterMachine.Instr) : (block i).length = 3 := by
  cases i <;> rfl

private theorem getElem?_flatMap_block (l : List CounterMachine.Instr) (pc : ℕ) {j : ℕ}
    (hj : j < 3) : (l.flatMap block)[3 * pc + j]? = l[pc]?.bind fun i => (block i)[j]? := by
  induction l generalizing pc with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons]
    rcases pc with _ | pc
    · rw [List.getElem?_append_left (by rw [length_block]; omega)]
      simp
    · rw [List.getElem?_append_right (by rw [length_block]; omega), length_block,
        show 3 * (pc + 1) + j - 3 = 3 * pc + j by omega, ih]
      simp

private theorem length_ofCounterMachine (M : CounterMachine) :
    (ofCounterMachine M).length = 3 * M.prog.length := by
  simp [ofCounterMachine, List.length_flatMap, length_block, List.map_const', mul_comm]

variable {p : Program}

private theorem step_S {pc n : ℕ} (h : p[pc]? = some (.S n)) (regs : Regs) :
    (toMemoryComputer p).step (pc, regs) = some (pc + 1, update regs n (regs n + 1)) := by
  simp [MemoryMachine.step, toMemoryComputer, MemoryModule.prod, MemoryModule.register,
    registerBank, h, Regs.write, Regs.read]

private theorem step_J {pc m n q : ℕ} (h : p[pc]? = some (.J m n q)) (regs : Regs) :
    (toMemoryComputer p).step (pc, regs) = some (if regs m = regs n then q else pc + 1, regs) := by
  by_cases hmn : regs m = regs n <;>
    simp [MemoryMachine.step, toMemoryComputer, MemoryModule.prod, MemoryModule.register,
      registerBank, h, Regs.read, hmn]

private theorem step_none {pc : ℕ} (h : p[pc]? = none) (regs : Regs) :
    (toMemoryComputer p).step (pc, regs) = none := by
  simp [MemoryMachine.step, toMemoryComputer, MemoryModule.prod, MemoryModule.register, h]

/-- The URM state `u` represents the counter-machine configuration `c`. -/
private def Rel (c : CounterMachine.Cfg) (u : ℕ × Regs) : Prop :=
  u.1 = 3 * c.pc ∧ ∀ r, u.2 (2 * r + 1) ≤ u.2 (2 * r) ∧ c.regs r = u.2 (2 * r) - u.2 (2 * r + 1)

private theorem respects (M : CounterMachine) :
    Respects M.step (toMemoryComputer (ofCounterMachine M)).step Rel := by
  rintro c ⟨pc, regs⟩ ⟨hpc, hregs⟩
  dsimp only at hpc hregs
  subst hpc
  have hget (j : ℕ) (hj : j < 3) : (ofCounterMachine M)[3 * c.pc + j]? =
      M.prog[c.pc]?.bind fun i => (block i)[j]? := getElem?_flatMap_block M.prog c.pc hj
  rcases h : M.prog[c.pc]? with _ | ins
  · have hc : M.step c = none := (M.step_eq_none_iff c).mpr (List.getElem?_eq_none_iff.mp h)
    rw [hc]
    refine step_none (List.getElem?_eq_none_iff.mpr ?_) regs
    rw [length_ofCounterMachine]
    have := List.getElem?_eq_none_iff.mp h
    omega
  · rcases ins with ⟨r, next⟩ | ⟨r, next, onZero⟩
    · have hc : M.step c = some ⟨next, update c.regs r (c.regs r + 1)⟩ := by
        simp [CounterMachine.step, h]
      have h0 := hget 0 (by omega)
      have h1 := hget 1 (by omega)
      simp only [h, Option.bind_some, block, List.getElem?_cons_zero,
        List.getElem?_cons_succ, add_zero] at h0 h1
      rw [hc]
      refine ⟨(3 * next, update regs (2 * r) (regs (2 * r) + 1)), ⟨rfl, fun r' => ?_⟩,
        TransGen.head (Option.mem_def.mpr (step_S h0 regs))
        (TransGen.single (Option.mem_def.mpr ((step_J h1 _).trans (by simp))))⟩
      have := hregs r'
      simp only [update_apply]
      split_ifs <;> subst_vars <;> omega
    · have h0 := hget 0 (by omega)
      have h1 := hget 1 (by omega)
      have h2 := hget 2 (by omega)
      simp only [h, Option.bind_some, block, List.getElem?_cons_zero,
        List.getElem?_cons_succ, add_zero] at h0 h1 h2
      have hr := hregs r
      by_cases hz : c.regs r = 0
      · have hc : M.step c = some ⟨onZero, c.regs⟩ := by simp [CounterMachine.step, h, hz]
        rw [hc]
        refine ⟨(3 * onZero, regs), ⟨rfl, hregs⟩, TransGen.single (Option.mem_def.mpr ?_)⟩
        rw [step_J h0]
        simp [show regs (2 * r) = regs (2 * r + 1) by omega]
      · have hc : M.step c = some ⟨next, update c.regs r (c.regs r - 1)⟩ := by
          simp [CounterMachine.step, h, hz]
        rw [hc]
        refine ⟨(3 * next, update regs (2 * r + 1) (regs (2 * r + 1) + 1)), ⟨rfl, fun r' => ?_⟩,
          TransGen.head (Option.mem_def.mpr ?_)
          (TransGen.head (Option.mem_def.mpr (step_S h1 regs))
            (TransGen.single (Option.mem_def.mpr ((step_J h2 _).trans (by simp)))))⟩
        · have := hregs r'
          simp only [update_apply]
          split_ifs <;> subst_vars <;> omega
        · rw [step_J h0]
          simp [show regs (2 * r) ≠ regs (2 * r + 1) by omega]

/-- **URMs simulate counter machines.** The URM program of a counter machine halts on the input
`[n]` exactly when the counter machine halts on `n`. -/
theorem halts_ofCounterMachine_iff (M : CounterMachine) (n : ℕ) :
    Halts (ofCounterMachine M) [n] ↔ M.Halts n := by
  change (eval (ofCounterMachine M) [n]).Dom ↔ _
  rw [← eval_toMemoryComputer]
  refine tr_eval_dom (respects M) ⟨rfl, fun r => ?_⟩
  rcases r with _ | r
  · simp [toMemoryComputer, CounterMachine.init, Regs.ofInputs]
  · simp [toMemoryComputer, CounterMachine.init, Regs.ofInputs, show 2 * (r + 1) = 2 * r + 2 by
      omega]

/-- **URMs recognize every r.e. set.** Every recursively enumerable predicate on `ℕ` is the
halting set of some URM program on the inputs `[n]`. -/
theorem exists_halts_iff_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ p : Program, ∀ n, P n ↔ Halts p [n] :=
  let ⟨M, hM⟩ := CounterMachine.rePred_iff_exists.mp hP
  ⟨ofCounterMachine M, fun n => (hM n).trans (halts_ofCounterMachine_iff M n).symm⟩

end Cslib.URM
