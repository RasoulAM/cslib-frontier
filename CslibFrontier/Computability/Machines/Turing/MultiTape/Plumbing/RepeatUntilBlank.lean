/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `ConfinedRun.confined` is stated with the cells visited by a run path since cslib #1122

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Confined runs

The addition of Christian Reitwiessner's branch `crei/tidy-universal` to
`Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank`: a run between two
configurations that keeps every head within a window, which loops built like
`Turing.MultiTapeTM.repeatUntilBlank` accumulate round by round. The branch also reproves
the original `Turing.MultiTapeTM.transformsTapes_repeatUntilBlank` through confined runs.
That proof stays on the branch.

A short excursion stays within the distance its heads can travel. Successive excursions
within one interval compose without increasing the radius.

## Main definitions

* `Turing.MultiTapeTM.ConfinedRun`: a run of a given length, with every head within `[-r, r]`.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- Let `P n` be a loop invariant after `n` rounds, on the words on the tapes and the word emitted
so far. If each round `n < rounds` takes `P n` to `P (n + 1)` and leaves tape `i` non-empty, and
the round after that takes `P rounds` to `R` and empties tape `i`, then `repeatUntilBlank i tm`
takes `P 0` to `R`.

Each of the `rounds + 1` rounds takes at most `t + 1` steps. No head leaves `[-s, s]`, since every
round starts with all heads at cell `0` and uses at most `s` cells. -/
public theorem transformsInSpace_repeatUntilBlank (i : Fin k) {tm : MultiTapeTM k Symbol State}
    {P : ℕ → (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {R : (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop} {rounds t s : ℕ}
    (hround : ∀ n < rounds, ∀ emitted, TransformsInSpace tm (fun input ws => P n input ws emitted)
      (fun input _ ws' e => P (n + 1) input ws' (emitted ++ e) ∧ ws' i ≠ []) t s)
    (hstop : ∀ emitted, TransformsInSpace tm (fun input ws => P rounds input ws emitted)
      (fun input _ ws' e => R input ws' (emitted ++ e) ∧ ws' i = []) t s) :
    TransformsInSpace (repeatUntilBlank i tm) (fun input ws => P 0 input ws [])
      (fun input _ ws' emitted => R input ws' emitted)
      ((rounds + 1) * (t + 1)) (2 * k * s + k) := by
  refine (transformsTapes_repeatUntilBlank i (P := P) (R := R)
    (fun n hn e => (hround n hn e).withinWindow)
    (fun e => (hstop e).withinWindow)).inSpace ?_
  rw [Finset.sum_const_nat (fun _ _ => card_window s), Finset.card_univ, Fintype.card_fin,
    Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 2]

/-- `M` runs from `start` to `finish` in `steps` steps, with every head within `[-r, r]`. -/
public structure ConfinedRun (M : MultiTapeTM k Symbol State)
    (start finish : Cfg k Symbol State input) (steps r : ℕ) : Prop where
  reaches : M.runFrom start steps = finish
  confined : ∀ l,
    (MultiTapeNTM.RunPath.ofDeterministic M start steps).visitedByTapeHead l ⊆
      Finset.Icc (-(r : ℤ)) (r : ℤ)

-- upstream: candidate
variable {tm : MultiTapeTM k Symbol State} {start mid finish : Cfg k Symbol State input} {a b r : ℕ}

/-- A run fits in a common interval if its duration fits in the margin from every initial head. -/
public theorem ConfinedRun.of_time (h : tm.runFrom start a = finish)
    (hmargin : ∀ i, |start.workTapePos i| + a ≤ (r : ℤ)) :
    ConfinedRun tm start finish a r := by
  refine ⟨h, fun i => tm.visitedByTapeHead_subset start fun m hm => ?_⟩
  have hd := abs_le.mp (tm.workTapePos_runFrom_abs_sub_le start m i)
  have hstart := hmargin i
  have := abs_le.mp (le_refl |start.workTapePos i|)
  rw [Finset.mem_Icc]
  omega

/-- Concatenating runs in the same interval takes the union of their visited cells. -/
public theorem ConfinedRun.trans (h₁ : ConfinedRun tm start mid a r)
    (h₂ : ConfinedRun tm mid finish b r) : ConfinedRun tm start finish (a + b) r := by
  refine ⟨by rw [runFrom_add, h₁.reaches, h₂.reaches], fun i => ?_⟩
  rw [visitedByTapeHead_add, h₁.reaches]
  exact Finset.union_subset (h₁.confined i) (h₂.confined i)

end Turing.MultiTapeTM
