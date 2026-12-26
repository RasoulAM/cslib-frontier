/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.DataStructure.Memory.Frame

/-!
# Initialized flat programs that stay below the allocation frontier

`Realizes.exists_standard_basis_init_program_state_from_words` turns a certificate `Realizes` into
one flat program that starts from the input words. Here the certificate is `RealizesBounded`, and
the run also satisfies `WordSize.RunsBounded`: the program reads and writes only cells below the
frontier at the end. So the final frontier bounds the space of the whole run, the input included.

## Main results

* `Realization.RealizesBounded.exists_standard_basis_init_program_state_from_words`

## References

This is original infrastructure over the existing realization certificates and flat programs.
-/

public section

namespace Cslib.WordRAM.Realization.RealizesBounded

open Cslib.DataStructure Cslib.WordRAM.WordSize

variable {k l : ℕ} {δ α : Type} {p : δ → Memory.Prog α}
  {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
  {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}

/-- The version of `Realizes.exists_standard_basis_init_program_state_from_words` for
`RealizesBounded`. Every address in the run is below the final frontier. -/
theorem exists_standard_basis_init_program_state_from_words
    (h : RealizesBounded .exact p input output safe work) (i : Fin l) :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ frontier : Fin r, ∃ out : Fin l → Fin r,
      ∀ w d words, (∀ j : Fin k, words.getD j.val 0 = input d j) →
        k ≤ words.length → Fits w (words.length + 1) → InputFits w words →
        safe w d (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (p d)) →
        ∃ y n, RunsBounded w
            ((Memory.spec w).clientState (Memory.State.init words) (p d)).frontier prog
            (State.init words) ⟨pc, y⟩ n ∧
          step w prog ⟨pc, y⟩ =
            .halt (output ((Memory.spec w).clientResult (Memory.State.init words) (p d)) i) ∧
          memoryState frontier y = (Memory.spec w).clientState (Memory.State.init words) (p d) ∧
          (∀ j, y.regs (out j) =
            output ((Memory.spec w).clientResult (Memory.State.init words) (p d)) j) ∧
          n + 1 ≤ C * (memoryCost (p d) (Memory.State.init words) +
            work d (Memory.State.init words) + 1) + 1 := by
  obtain ⟨r, C, frontier, out, pre, body, hnw, he⟩ := Realizes.With.exists_initCode h
  let code := (Code.seq pre body).mapSimulates .exactStandard
  refine ⟨r, C + (2 * k + 5), code.size, code.program (out i), Code.not_readsWidth_program
    (fun h => hnw (Code.readsWidth_of_mapSimulates .exactStandard h)) _, frontier, out,
    fun w d words hlayout hk hw hin hsafe hv => ?_⟩
  obtain ⟨x, y, ex, ey, hmem, hout⟩ := he w d words hlayout hk hw hin hsafe hv
  have hfr : y.regs frontier =
      ((Memory.spec w).clientState (Memory.State.init words) (p d)).frontier :=
    congrArg Memory.State.frontier hmem
  have hle : words.length + 1 ≤ y.regs frontier :=
    hfr ▸ Memory.frontier_le_clientState (Memory.State.init words) (p d)
  obtain ⟨steps, hsteps, erun⟩ := (ex.mono_bound hle).seq ey
  have hr := (erun.mapSimulates .exactStandard).runsBounded (pc := 0)
    (p := code.program (out i)) (Program.Contains.self _).append_left
  refine ⟨y, steps, ?_, ?_, hmem, hout, ?_⟩
  · rw [← hfr]
    simpa only [Nat.zero_add, State.init] using hr
  · rw [← hout i]
    exact step_halt (by simp [Code.program])
  · rw [Nat.add_mul, Nat.mul_add (2 * k + 5), Nat.mul_one]
    omega

end Cslib.WordRAM.Realization.RealizesBounded
