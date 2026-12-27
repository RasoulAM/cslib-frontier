/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Periodic ω-sequences

Defines the infinite periodic repetition `Cslib.ωSequence.cycle` of a nonempty finite list,
together with its indexing lemma `get_cycle`, membership lemma `cycle_mem`, and unbounded
recurrence `exists_ge_cycle_eq`. Combined with `++ω`, `u ++ω ωSequence.cycle v hv` represents an
ultimately periodic (lasso) sequence.

## Main definitions

* `Cslib.ωSequence.cycle`: infinite periodic repetition `v^ω` of a nonempty finite list `v`.

## Main results

* `Cslib.ωSequence.exists_ge_cycle_eq`: every position of `v` recurs at arbitrarily large indices
  of `cycle v hv`.
-/

public section

namespace Cslib.ωSequence

/-- Infinite periodic repetition `v^ω` of a nonempty finite word `v`. -/
@[expose] def cycle {α : Type*} (v : List α) (hv : v ≠ []) : ωSequence α :=
  ⟨fun i => v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv))⟩

/-- Indexing into `ωSequence.cycle v hv` reduces modulo `v.length`. -/
@[simp, scoped grind =] theorem get_cycle {α : Type*} (v : List α) (hv : v ≠ []) (i : ℕ) :
    cycle v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv)) := rfl

/-- Every element occurring in `cycle v hv` belongs to `v`. -/
theorem cycle_mem {α : Type*} (v : List α) (hv : v ≠ []) (i : ℕ) :
    cycle v hv i ∈ v :=
  List.getElem_mem _

/-- Every position `i < v.length` recurs in `cycle v hv` at or after any index `k`. -/
theorem exists_ge_cycle_eq {α : Type*} (v : List α) (hv : v ≠ [])
    {i : ℕ} (hi : i < v.length) (k : ℕ) :
    ∃ j, k ≤ j ∧ cycle v hv j = v[i] := by
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  refine ⟨k * v.length + i, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right k hpos
    omega
  · simp only [get_cycle, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]

end Cslib.ωSequence
