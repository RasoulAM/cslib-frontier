/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic

/-!
# Self-stabilization of synchronous deterministic systems

In a synchronous deterministic system all processes move at once, so an execution is the iteration
of one function `next` on configurations. For such a system self-stabilization is often stated
without a set of legitimate states: from every configuration the outputs are correct from some round
on. This file shows that this is `SelfStabilizing` with a natural set of legitimate states, the
configurations from which all present and later outputs are correct.

## Main definitions

* `Cslib.Distributed.SelfStabilization.syncLTS`: the transition system of a function.
* `Cslib.Distributed.SelfStabilization.alwaysIn`: the states whose whole future lies in a given set.

## Main results

* `Cslib.Distributed.SelfStabilization.selfStabilizing_syncLTS_iff`: `syncLTS next` is
  self-stabilizing with respect to `alwaysIn next Good` if and only if every execution is in `Good`
  from some round on.

## References

* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

variable {State : Type*}

/-- The transition system with exactly one transition from every state `s`, to `next s`. -/
@[expose] def syncLTS (next : State → State) : LTS State Unit where
  Tr s _ s' := s' = next s

/-- The states from which the iteration of `next` never leaves `Good`. -/
@[expose] def alwaysIn (next : State → State) (Good : Set State) : Set State :=
  {s | ∀ t, next^[t] s ∈ Good}

/-- A synchronous deterministic system is self-stabilizing with respect to the states whose whole
future is in `Good` if and only if every execution is in `Good` from some round on. -/
theorem selfStabilizing_syncLTS_iff {next : State → State} {Good : Set State} :
    SelfStabilizing (syncLTS next) (alwaysIn next Good) ↔
      ∀ s, ∃ T, ∀ t ≥ T, next^[t] s ∈ Good := by
  constructor
  · intro h s
    obtain ⟨T, hT⟩ := h.eventually_legitimate (ss := ⟨fun t => next^[t] s⟩) (μs := ⟨fun _ => ()⟩)
      fun t => Function.iterate_succ_apply' next t s
    exact ⟨T, fun t ht => hT t ht 0⟩
  · intro h
    have hacc : ∀ T s, next^[T] s ∈ alwaysIn next Good →
        Acc (CorruptedStep (syncLTS next) (alwaysIn next Good)) s := by
      intro T
      induction T with
      | zero => exact fun s hs => Acc.intro s fun _ hstep => (hstep.1 hs).elim
      | succ T ih =>
        refine fun s hs => Acc.intro s fun s' hstep => ?_
        obtain ⟨_, _, rfl⟩ := hstep
        exact ih _ (Function.iterate_succ_apply next T s ▸ hs)
    refine ⟨fun s hs _ s' htr t => ?_, fun s hs => hs () (next s) rfl, ⟨fun s => ?_⟩⟩
    · obtain rfl : s' = next s := htr
      exact Function.iterate_succ_apply next t s ▸ hs (t + 1)
    · obtain ⟨T, hT⟩ := h s
      refine hacc T s fun t => ?_
      rw [← Function.iterate_add_apply]
      exact hT (t + T) (Nat.le_add_left T t)

end Cslib.Distributed.SelfStabilization
