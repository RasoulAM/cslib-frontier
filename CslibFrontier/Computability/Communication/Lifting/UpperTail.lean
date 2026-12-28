/-
Copyright (c) 2026 Karn Seth, Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing inputs with small conditional upper tails

Fix a finite family of pins, each a predicate on the inputs in `Y`, and a score `f`. An input `y`
has a small tail at a pin `t` it satisfies when `M * #{z ∈ Y | pin t z ∧ f y ≤ f z} < N`. Removing
every input with a small tail at some pin costs at most `Fintype.card T * N` after scaling by `M`,
by a union bound: for each pin, all removed inputs lie in the tail of the least-scoring one. Every
remaining input then keeps `N ≤ M * #{z ∈ Y | pin t z ∧ f y ≤ f z}` at each pin it satisfies. The
product form needs no division, so it also covers `M = 0` and thresholds `N / M` that are not
integers.

The bottom-up DAG lifting proofs use this on Bob's side, with pins prescribing table entries.

## Main definitions

* `Cslib.Communication.Lifting.smallTails`: the inputs with a small tail at some pin.

## Main results

* `Cslib.Communication.Lifting.card_smallTails_le`: the union bound over the pins.
* `Cslib.Communication.Lifting.le_mul_card_tail`: a large tail at every satisfied pin outside
  `smallTails`.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

variable {T β : Type*} [Fintype T] [DecidableEq β] (Y : Finset β) (pin : T → β → Prop)
  [∀ t, DecidablePred (pin t)] (f : β → ℤ) (M N : ℕ)

/-- The inputs `y ∈ Y` that satisfy some pin `t` with
`M * #{z ∈ Y | pin t z ∧ f y ≤ f z} < N`. -/
def smallTails : Finset β :=
  univ.biUnion fun t => {y ∈ Y | pin t y ∧ M * #{z ∈ Y | pin t z ∧ f y ≤ f z} < N}

theorem smallTails_subset : smallTails Y pin f M N ⊆ Y := fun _ hy => by
  obtain ⟨_, -, h⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp h).1

/-- The union bound: for each pin, the removed inputs lie in the tail of the least-scoring one, so
`M` times their number is below `N`. -/
theorem card_smallTails_le : M * #(smallTails Y pin f M N) ≤ Fintype.card T * N := by
  calc M * #(smallTails Y pin f M N)
      ≤ ∑ t, M * #{y ∈ Y | pin t y ∧ M * #{z ∈ Y | pin t z ∧ f y ≤ f z} < N} := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _t : T, N := sum_le_sum fun t _ => by
        set B := {y ∈ Y | pin t y ∧ M * #{z ∈ Y | pin t z ∧ f y ≤ f z} < N}
        rcases B.eq_empty_or_nonempty with h | h
        · simp [h]
        obtain ⟨y, hy, least⟩ := exists_min_image B f h
        have sub : B ⊆ {z ∈ Y | pin t z ∧ f y ≤ f z} := fun z hz =>
          mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1, least z hz⟩
        exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (mem_filter.mp hy).2.2.le
    _ = Fintype.card T * N := by simp

/-- Outside `smallTails`, every pin `t` satisfied by `y` has
`N ≤ M * #{z ∈ Y | pin t z ∧ f y ≤ f z}`. -/
theorem le_mul_card_tail {y : β} (hy : y ∈ Y) (good : y ∉ smallTails Y pin f M N) {t : T}
    (ht : pin t y) : N ≤ M * #{z ∈ Y | pin t z ∧ f y ≤ f z} :=
  not_lt.mp fun lt => good (mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨hy, ht, lt⟩⟩)

end Cslib.Communication.Lifting
