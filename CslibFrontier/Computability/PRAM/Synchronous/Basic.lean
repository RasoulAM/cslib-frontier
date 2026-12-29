/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString

/-!
# One-read synchronous CREW PRAMs

In one step each processor reads one old cell, updates its persistent private
state and optionally writes one cell. Concurrent reads are allowed. Writes to
the same cell must be exclusive, even if the values agree. This is the clock
of [Dietzfelbinger, Kutyłowski and Reischuk][DietzfelbingerKutylowskiReischuk1994],
Definition 2.12.
A `PRAM.Stage` can instead evaluate several reads per lane and charges their
execution. A `UniformBoolCREWFamily` has static addresses for a guard and two
operands and no private state.

## Main definitions

* `Machine` gives the program and symbol conventions. Addresses start at zero,
  so a missing target replaces the paper's no-write address. The output cell
  initially holds the first input bit when there is one.
* `Trace.Legal` checks the step equations on one input. A deterministic
  `Execution` satisfies them on every input through a common horizon.
* `Computes` measures time alone. Processor count, word size and local
  computation are unrestricted. The program may depend on the input length.

## Main results

`Trace.Legal.agree` shows that any two legal histories agree up to their common
horizon. Using histories avoids selecting a winner for an illegal write or
enumerating a potentially infinite processor set.
-/

public section

namespace Cslib.PRAM.Synchronous

/-- A program for processors `I` with states `Q` and memory alphabet `W`.
The lower bound allows the input and blank symbols to coincide. -/
structure Machine (I Q W : Type*) where
  /-- Initial state, independent of the input. -/
  init : I → Q
  /-- Address to read, chosen before observing the word. -/
  read : I → Q → ℕ
  /-- New private state after the read. -/
  update : I → Q → W → Q
  /-- Write address chosen from the new state, or no write. -/
  target : I → Q → Option ℕ
  /-- Symbol written when there is a target. -/
  emit : I → Q → W
  /-- Representation of each input bit. -/
  input : Bool → W
  /-- Initial symbol outside the input. -/
  blank : W
  /-- Decode the first word at the end of the computation. -/
  out : W → Bool

/-- Private state of a processor that keeps its own step counter. -/
structure Clocked (Q : Type*) where
  /-- Number of completed steps. -/
  time : ℕ
  /-- Local data at that time. -/
  value : Q

variable {I Q W : Type*} {m : Machine I Q W} {n T : ℕ}

/-- Input bits occupy the first `n` cells. All other words are blank. -/
@[expose] def Machine.load (m : Machine I Q W) (j : ℕ) (x : BitString n) : W :=
  if hj : j < n then m.input (x ⟨j, hj⟩) else m.blank

/-- A candidate history on the input cube. Values past the horizon are ignored. -/
structure Trace (I Q W : Type*) (n : ℕ) where
  /-- State of each processor after a given number of steps. -/
  state : ℕ → I → BitString n → Q
  /-- Contents of each cell after a given number of steps. -/
  cell : ℕ → ℕ → BitString n → W

/-- The run equations up to step `T` on input `x`. -/
structure Trace.Legal (u : Trace I Q W n) (m : Machine I Q W) (T : ℕ) (x : BitString n) :
    Prop where
  /-- Each processor starts in its prescribed state. -/
  start : ∀ i, u.state 0 i x = m.init i
  /-- Only the initial memory depends on the input. -/
  load : ∀ j, u.cell 0 j x = m.load j x
  /-- Every processor reads the same snapshot. -/
  read : ∀ t, t < T → ∀ i, u.state (t + 1) i x =
    m.update i (u.state t i x) (u.cell t (m.read i (u.state t i x)) x)
  /-- At most one processor targets each cell. -/
  exclusive : ∀ t, t < T → ∀ i k j,
    m.target i (u.state (t + 1) i x) = some j →
    m.target k (u.state (t + 1) k x) = some j → i = k
  /-- A write publishes the symbol determined by the new state. -/
  write : ∀ t, t < T → ∀ i j,
    m.target i (u.state (t + 1) i x) = some j →
    u.cell (t + 1) j x = m.emit i (u.state (t + 1) i x)
  /-- A cell with no writer retains its old symbol. -/
  keep : ∀ t, t < T → ∀ j,
    (∀ i, m.target i (u.state (t + 1) i x) ≠ some j) → u.cell (t + 1) j x = u.cell t j x

/-- The program and input determine all observed states and cells. -/
theorem Trace.Legal.agree {u v : Trace I Q W n} {x : BitString n} {t U : ℕ}
    (hu : u.Legal m T x) (hv : v.Legal m U x) (ht : t ≤ T) (ht' : t ≤ U) :
    (∀ i, u.state t i x = v.state t i x) ∧ ∀ j, u.cell t j x = v.cell t j x := by
  induction t with
  | zero =>
    exact ⟨fun i => (hu.start i).trans (hv.start i).symm,
      fun j => (hu.load j).trans (hv.load j).symm⟩
  | succ t ih =>
    obtain ⟨hs, hc⟩ := ih (Nat.le_of_succ_le ht) (Nat.le_of_succ_le ht')
    have step (i) : u.state (t + 1) i x = v.state (t + 1) i x := by
      rw [hu.read t ht, hv.read t ht', hs, hc]
    refine ⟨step, fun j => ?_⟩
    by_cases h : ∃ i, m.target i (v.state (t + 1) i x) = some j
    · obtain ⟨i, hi⟩ := h
      rw [hu.write t ht i j (by rwa [step]), hv.write t ht' i j hi, step]
    · have miss := not_exists.mp h
      rw [hu.keep t ht j (fun i => by rw [step]; exact miss i), hv.keep t ht' j miss, hc]

/-- A deterministic execution is legal on every input. -/
structure Execution (m : Machine I Q W) (n T : ℕ) extends Trace I Q W n where
  /-- The same program and horizon work for every input. -/
  legal : ∀ x, toTrace.Legal m T x

/-- The first word after the last step determines the result. -/
@[expose] def Execution.output (e : Execution m n T) : BooleanFunction n :=
  fun x => m.out (e.cell T 0 x)

/-- Some legal deterministic program computes `f` in `T` steps. -/
@[expose] def Computes (T : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ (I Q W : Type) (m : Machine I Q W) (e : Execution m n T), e.output = f

-- Two writers are illegal even when both write the very same bit.
private example :
    let both : Machine Bool Unit Bool :=
      ⟨fun _ => (), fun _ _ => 0, fun _ _ _ => (), fun _ _ => some 0,
        fun _ _ => true, id, false, id⟩
    IsEmpty (Execution both 1 1) := by
  intro both
  constructor
  intro e
  exact Bool.false_ne_true ((e.legal fun _ => false).exclusive 0 (by decide)
    false true 0 rfl rfl)

end Cslib.PRAM.Synchronous
