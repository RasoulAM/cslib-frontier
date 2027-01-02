/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.Promise
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Clock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontierTests.PromisePP

/-! A fixed-clock native counting simulation on a genuinely partial promise.

One native machine uses a fair coin on the empty word; a second machine loops there, so it needs
promise-only clocking before it can supply a total-halting witness. Both answer the promised
singleton words without error. The deterministic completion retains the caller's explicit
quadratic clock.
-/

namespace CslibFrontierTests.PromiseCountingSimulation

open Cslib Cslib.Complexity Cslib.Complexity.CountingSimulation Turing Turing.MultiTapeTM
  CslibFrontierTests.PromiseProbabilistic

/-- Read the first input symbol, or a fair coin when there is no symbol, and halt. -/
private def partialMachine : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ symbol _ _ coin := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some (symbol.getD coin), state := none }
    Empty.elim Empty.elim

private theorem partialMachine_halts (input : List Bool) :
    ∀ final ∈ (ProbComp.eval
      (partialMachine.runClosedConfigFrom 1 (partialMachine.initialConfig input))).support,
      final.tapes.state = none := by
  intro final hfinal
  rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins, PMF.mem_support_map_iff] at hfinal
  obtain ⟨coins, hcoins, rfl⟩ := hfinal
  obtain ⟨coin, rfl⟩ := List.length_eq_one_iff.mp
    (BitString.mem_support_uniformList_iff.mp hcoins)
  cases input <;> cases coin <;> rfl

private theorem partialMachine_singleton (b : Bool) :
    ProbComp.eval (partialMachine.runClosed 1 [b]) [b] = 1 := by
  rw [MultiTapePTM.eval_runClosed_eq_map_coins, BitString.uniformList_map_apply]
  have hcard : (Finset.univ.filter fun r : Fin 1 → Bool =>
      partialMachine.runClosedCoins (List.ofFn r) [b] = [b]).card = 2 := by
    cases b <;> decide
  rw [hcard]
  norm_num [ENNReal.div_self]

/-- Unlike a padded polynomial chosen by the simulation, this clock is fixed by the client. -/
private def clock (n : ℕ) : ℕ := (n + 1) ^ 2 + 1

private theorem clock_pos (n : ℕ) : 1 ≤ clock n := by
  unfold clock
  omega

private theorem partialMachine_halts_clock (input : List Bool) :
    ∀ final ∈ (ProbComp.eval
      (partialMachine.runClosedConfigFrom (clock input.length)
        (partialMachine.initialConfig input))).support, final.tapes.state = none := by
  rw [MultiTapePTM.eval_runClosedConfigFrom_eq_of_halted partialMachine _
    (clock_pos input.length) (partialMachine_halts input)]
  exact partialMachine_halts input

/-- Output the first bit and halt when there is a bit; otherwise stay in the initial state. -/
private def partialLoopMachine : MultiTapeTM 0 Bool Unit :=
  .ofTr () fun _ symbol _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := symbol,
      state := if symbol.isSome then none else some () }

private theorem partialLoopMachine_step (b : Option Bool) :
    partialLoopMachine.step (partialLoopMachine.initCfg b.toList) =
      { partialLoopMachine.initCfg b.toList with
        state := if b.isSome then none else some (), output := b.toList } := by
  rw [step_of_state (cfg := partialLoopMachine.initCfg b.toList) (q := ()) rfl,
    partialLoopMachine, tr_ofTr]
  apply Cfg.ext_zero_tapes
  · cases b <;> rfl
  · simp only [Action.apply_inputPos, moveInputPos_zero]
  · cases b <;> rfl

/-- The unclocked machine never halts at the empty word, no matter how much fuel it gets. -/
example :
    let M : MultiTapePTM 0 Bool Unit := MultiTapePTM.ofDeterministic partialLoopMachine
    ([] : List Bool) ∉ partialSingletonBit.promise ∧
      ∀ fuel, ∃ final ∈ (ProbComp.eval
        (M.runClosedConfigFrom fuel (M.initialConfig []))).support, final.tapes.state ≠ none := by
  refine ⟨by simp [partialSingletonBit, PromiseProblem.promise], fun fuel => ?_⟩
  have hrun : partialLoopMachine.runFrom (partialLoopMachine.initCfg []) fuel =
      partialLoopMachine.initCfg [] := by
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      rw [runFrom_succ, ih]
      have hs := partialLoopMachine_step none
      simp only [Option.toList_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs
      exact hs.trans (Cfg.ext_zero_tapes rfl rfl rfl)
  rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.support_pure]
  refine ⟨_, rfl, ?_⟩
  change (partialLoopMachine.runFrom (partialLoopMachine.initCfg []) fuel).state ≠ none
  rw [hrun]
  exact Option.some_ne_none _

/-- The divergent machine gives a total-halting witness at the zero time scale, which does not
dominate input length. The additive constant allows one step of the original machine. -/
private theorem partialSingletonBit_mem_PromiseBPTIME :
    partialSingletonBit ∈ PromiseBPTIME encBits (fun _ => 0) := by
  let M : MultiTapePTM 0 Bool Unit := MultiTapePTM.ofDeterministic partialLoopMachine
  have hrun (b : Bool) : partialLoopMachine.runFrom (partialLoopMachine.initCfg [b]) 1 =
      { partialLoopMachine.initCfg [b] with state := none, output := [b] } := by
    simpa only [runFrom_one, Option.toList_some, Option.isSome_some, ↓reduceIte] using
      partialLoopMachine_step (some b)
  have hhalt (b : Bool) :
      ∀ final ∈ (ProbComp.eval (M.runClosedConfigFrom 1 (M.initialConfig [b]))).support,
        final.tapes.state = none :=
    MultiTapePTM.ofDeterministic_halted partialLoopMachine (by
      change (partialLoopMachine.runFrom (partialLoopMachine.initCfg [b]) 1).state = none
      rw [hrun])
  have hprob (b : Bool) : 2 / 3 ≤ ProbComp.eval (M.runClosed 1 [b]) [b] := by
    rw [MultiTapePTM.eval_runClosed_ofDeterministic, hrun]
    change 2 / 3 ≤ (PMF.pure [b]) [b]
    rw [PMF.pure_apply_self]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  refine mem_PromiseBPTIME_of_promise_halts (time := fun _ => 1) (c₁ := 0) (c₂ := 1)
    (machine := M) (timeConstructible_const 0) (fun _ _ => le_rfl) ?_
  intro a ha
  simp only [encBits_apply]
  refine ⟨?_, ?_, ?_⟩
  · change a = [true] ∨ a = [false] at ha
    rcases ha with rfl | rfl
    · exact hhalt true
    · exact hhalt false
  · intro hy
    obtain rfl : a = [true] := hy
    exact hprob true
  · intro hn
    obtain rfl : a = [false] := hn
    exact hprob false

/-- The native machine's unpromised empty input is an exact tie at the declared clock. -/
example : ([] : List Bool) ∉ partialSingletonBit.promise ∧
    ProbComp.eval (partialMachine.runClosed (clock 0) []) [true] = 1 / 2 := by
  constructor
  · simp [partialSingletonBit, PromiseProblem.promise]
  · rw [MultiTapePTM.eval_runClosed_eq_of_halted partialMachine _
      (clock_pos _) (partialMachine_halts _),
      MultiTapePTM.eval_runClosed_apply_eq_acceptCount,
      show partialMachine.acceptCount [] 1 = 1 by decide]
    norm_num

/-- A concrete partial promise gets one total deterministic machine at the client's fixed clock,
with both resource bounds and no assumed contraction algorithm. -/
example : ∃ (L : Set (List Bool)) (C d : ℕ), [true] ∈ L ∧ [false] ∉ L ∧
    DecidableInTimeAndSpace L encBits
      (fun a => 2 ^ (C * ((a.length + 1) ^ 2 + 1) /
        Nat.sqrt (Nat.log 2 ((a.length + 1) ^ 2 + 1))))
      (fun a => ((a.length + 1) ^ 2 + 1) ^ d) := by
  have hT : TimeConstructible clock := timeConstructible_succ_sq.succ
  have hbound (n : ℕ) : max n 2 ≤ clock n := by
    have h := Nat.le_self_pow (by omega : 2 ≠ 0) (n + 1)
    have hpos : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold clock
    omega
  obtain ⟨L, C, d, hyes, hno, h⟩ :=
    exists_completion_of_mem_PromiseBPTIME hT hbound
      (PromiseBPTIME_mono (fun n => Nat.zero_le (clock n)) partialSingletonBit_mem_PromiseBPTIME)
  refine ⟨L, C, d, hyes rfl, ?_, h⟩
  exact Set.disjoint_right.mp hno rfl

universe u

/-- Down embedding from the higher-universe lifted bitstring carrier `ULift.{u} (List Bool)`. -/
private def encULiftBits : ULift.{u} (List Bool) ↪ List Bool :=
  ⟨ULift.down, fun _ _ h => ULift.ext h⟩

/-- Genuinely partial promise problem on the higher-universe carrier `ULift.{u} (List Bool)`,
with `ULift.up []` outside the promise. -/
private def liftedPartialSingletonBit : PromiseProblem (ULift.{u} (List Bool)) where
  yes := {ULift.up [true]}
  no := {ULift.up [false]}
  disjoint := by simp

/-- The native machine `partialMachine` solves `liftedPartialSingletonBit` with bounded error in
time `clock (encULiftBits a).length` on the higher-universe carrier `ULift.{u} (List Bool)`. -/
private theorem partialMachine_solves_liftedPartialSingletonBit :
    partialMachine.SolvesPromiseWithBoundedErrorInTime encULiftBits.{u}
      liftedPartialSingletonBit.{u} (fun a => clock (encULiftBits a).length) := by
  intro a
  refine ⟨partialMachine_halts_clock a.down, ?_, ?_⟩
  · intro hyes
    obtain rfl : a = ULift.up [true] := hyes
    change 2 / 3 ≤ ProbComp.eval (partialMachine.runClosed (clock [true].length) [true]) [true]
    rw [MultiTapePTM.eval_runClosed_eq_of_halted partialMachine _
      (clock_pos _) (partialMachine_halts _), partialMachine_singleton]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  · intro hno
    obtain rfl : a = ULift.up [false] := hno
    change 2 / 3 ≤ ProbComp.eval (partialMachine.runClosed (clock [false].length) [false]) [false]
    rw [MultiTapePTM.eval_runClosed_eq_of_halted partialMachine _
      (clock_pos _) (partialMachine_halts _), partialMachine_singleton]
    exact ENNReal.div_le_of_le_mul (by norm_num)

/-- Positive higher-universe client: `liftedPartialSingletonBit` belongs to the canonical
`PromiseBPTIME encULiftBits clock` class and admits a same-clock `PPTIME` completion separating
`ULift.up [true]` from `ULift.up [false]`, while `ULift.up []` remains an off-promise tie. -/
example :
    liftedPartialSingletonBit.{u} ∈ PromiseBPTIME encULiftBits.{u} clock ∧
      (ULift.up [] : ULift.{u} (List Bool)) ∉ liftedPartialSingletonBit.{u}.promise ∧
      (∃ L ∈ PPTIME encULiftBits.{u} clock,
        ULift.up [true] ∈ L ∧ ULift.up [false] ∉ L) := by
  have hmem : liftedPartialSingletonBit.{u} ∈ PromiseBPTIME encULiftBits.{u} clock := by
    refine ⟨1, 0, 0, Unit, inferInstance, partialMachine, ?_⟩
    simpa only [Nat.one_mul, Nat.add_zero] using
      partialMachine_solves_liftedPartialSingletonBit.{u}
  obtain ⟨L, hL, hyes, hno⟩ := PromiseBPTIME_subset_promiseClass_PPTIME hmem
  refine ⟨hmem, by simp [liftedPartialSingletonBit, PromiseProblem.promise],
    ⟨L, hL, hyes rfl, Set.disjoint_right.mp hno rfl⟩⟩

end CslibFrontierTests.PromiseCountingSimulation
