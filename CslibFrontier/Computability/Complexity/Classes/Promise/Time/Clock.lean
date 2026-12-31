/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Promise.Time
import CslibFrontier.Computability.Complexity.Classes.Constructible.UnaryClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock.Closed
import CslibFrontier.Foundations.Data.Nat.Doubling

/-!
# Clocking native promise-time solvers

A native fair-coin multitape solver need not halt outside the promise. If its running time on
promised inputs is bounded by a time-constructible clock up to affine rescaling, it gives a
total-halting `Cslib.Complexity.PromiseBPTIME` witness at the same time scale. Conversely, any
total-halting witness meets the promise-only contract by restriction.

The clock producer leaves the original input tape in place. The controller consumes its unary
budget while simulating the source, then halts. This retains the entire output distribution on
the promise, with no input copy, lower bound on the clock, or test of promise membership.

This is an internal native-model construction, not a translation from the machine or time
conventions of He, ECCC TR25-004 Revision 1, Definition 1 (p. 3).

## Main definitions

* `Turing.MultiTapePTM.SolvesWithBoundedErrorOnPromiseInTime`: the native solver contract with
  no halting requirement off the promise.

## Main results

* `Cslib.Complexity.mem_PromiseBPTIME_of_promise_halts`: clock a native promise-only solver.
* `Cslib.Complexity.mem_PromiseBPTIME_iff_exists_solves_on_promise`: characterize membership at
  time-constructible bounds by the existence of a promise-only solver.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Complexity

/-- All branches halt by `time` on promised inputs, with at least `2/3` probability of the
correct singleton verdict. No run property is required outside the promise. -/
@[expose] def SolvesWithBoundedErrorOnPromiseInTime {α : Type*} {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (enc : α ↪ List Bool) (Q : PromiseProblem α)
    (time : α → ℕ) : Prop :=
  ∀ a ∈ Q.promise, (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom (time a) (machine.initialConfig (enc a)))).support,
      final.tapes.state = none) ∧
    (a ∈ Q.yes → 2 / 3 ≤ ProbComp.eval (machine.runClosed (time a) (enc a)) [true]) ∧
    (a ∈ Q.no → 2 / 3 ≤ ProbComp.eval (machine.runClosed (time a) (enc a)) [false])

/-- Restrict an all-input solver's guarantees to the promise, without changing the machine
or clock. -/
theorem SolvesPromiseWithBoundedErrorInTime.onPromise {α : Type*} {k : ℕ} {State : Type}
    {machine : MultiTapePTM k Bool State} {enc : α ↪ List Bool} {Q : PromiseProblem α}
    {time : α → ℕ} (h : machine.SolvesPromiseWithBoundedErrorInTime enc Q time) :
    machine.SolvesWithBoundedErrorOnPromiseInTime enc Q time :=
  fun a _ => h a

end Turing.MultiTapePTM

namespace Cslib.Complexity

open Turing Turing.MultiTapePTM

/-- A time-constructible `t` suffices to turn any finite native promise solver whose promised
running time is at most `c₁ * t n + c₂` into a total-halting witness for `PromiseBPTIME enc t`.
The compiler retains the entire output distribution on each promised input. -/
theorem mem_PromiseBPTIME_of_promise_halts {α : Type*} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {t : ℕ → ℕ} {time : α → ℕ} {c₁ c₂ k : ℕ}
    {State : Type} [Finite State] {machine : MultiTapePTM k Bool State}
    (ht : TimeConstructible t)
    (hbound : ∀ a ∈ Q.promise, time a ≤ c₁ * t (enc a).length + c₂)
    (hsolve : machine.SolvesWithBoundedErrorOnPromiseInTime enc Q time) :
    Q ∈ PromiseBPTIME enc t := by
  let c := c₁ + c₂
  obtain ⟨r, P, _, prepare, C, hprepare⟩ := ht.exists_prepare_unaryClock c
  refine ⟨C + 4 * c, C + 2 * c + 1, k + r + 1, P ⊕ MultiTapeMachine.Clock.Control State,
    inferInstance, PolynomialClock.compile machine prepare, fun a => ?_⟩
  let n := (enc a).length
  let budget := c * 2 ^ Nat.size (t n)
  have hcost : C * t n + C + (2 * budget + 1) ≤
      (C + 4 * c) * t n + (C + 2 * c + 1) := by
    have h := Nat.mul_le_mul_left c (Nat.two_pow_size_le (t n))
    dsimp only [budget]
    nlinarith
  have hrun := PolynomialClock.eval_runClosed_compile machine prepare (enc a)
    (hprepare (enc a)) hcost
  have hbudget : c₁ * t n + c₂ ≤ budget := by
    have h := Nat.mul_le_mul_left c (Nat.succ_le_of_lt (Nat.lt_size_self (t n)))
    dsimp only [budget, c] at h ⊢
    nlinarith
  have heval (ha : a ∈ Q.promise) :
      ProbComp.eval ((PolynomialClock.compile machine prepare).runClosed
        ((C + 4 * c) * t n + (C + 2 * c + 1)) (enc a)) =
        ProbComp.eval (machine.runClosed (time a) (enc a)) :=
    hrun.1.trans (machine.eval_runClosed_eq_of_halted _ ((hbound a ha).trans hbudget)
      (hsolve a ha).1)
  refine ⟨hrun.2, ?_, ?_⟩
  · intro ha
    rw [heval (Or.inl ha)]
    exact (hsolve a (Or.inl ha)).2.1 ha
  · intro ha
    rw [heval (Or.inr ha)]
    exact (hsolve a (Or.inr ha)).2.2 ha

/-- At a time-constructible scale `t`, `PromiseBPTIME` membership is equivalent to the existence of
a solver with an affine `t` bound on promised inputs alone. Clocking that solver may change both
the machine and its affine constants. -/
theorem mem_PromiseBPTIME_iff_exists_solves_on_promise {α : Type*} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {t : ℕ → ℕ} (ht : TimeConstructible t) :
    Q ∈ PromiseBPTIME enc t ↔
      ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
        (machine : MultiTapePTM k Bool State) (time : α → ℕ),
        (∀ a ∈ Q.promise, time a ≤ c₁ * t (enc a).length + c₂) ∧
          machine.SolvesWithBoundedErrorOnPromiseInTime enc Q time := by
  constructor
  · rintro ⟨c₁, c₂, k, State, hf, machine, h⟩
    exact ⟨c₁, c₂, k, State, hf, machine, _, fun _ _ => le_rfl, h.onPromise⟩
  · rintro ⟨c₁, c₂, k, State, hf, machine, time, hbound, hsolve⟩
    exact mem_PromiseBPTIME_of_promise_halts ht hbound hsolve

end Cslib.Complexity
