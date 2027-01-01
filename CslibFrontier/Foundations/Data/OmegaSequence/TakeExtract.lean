/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Membership in finite segments of ω-sequences

Characterizes the elements of the prefix `s.take n` and of the segment `s.extract m n` of an
ω-sequence `s` by their positions.

## Main results

* `Cslib.ωSequence.mem_take_iff`: `x ∈ s.take n` iff `x = s i` for some `i < n`.
* `Cslib.ωSequence.mem_extract_iff`: `x ∈ s.extract m n` iff `x = s i` for some `m ≤ i < n`.
-/

public section

namespace Cslib.ωSequence

variable {α : Type*}

/-- The elements of `s.take n` are the values of `s` below `n`. -/
theorem mem_take_iff {s : ωSequence α} {n : ℕ} {x : α} : x ∈ s.take n ↔ ∃ i < n, s i = x := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    have hin : i < n := by simpa [length_take] using (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨i, hin, Option.some_injective _ ((getElem?_take hin).symm.trans hi)⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨i, getElem?_take hi⟩

/-- The elements of `s.extract m n` are the values of `s` from `m` to below `n`. -/
theorem mem_extract_iff {s : ωSequence α} {m n : ℕ} {x : α} :
    x ∈ s.extract m n ↔ ∃ i, m ≤ i ∧ i < n ∧ s i = x := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    rw [length_extract] at hk
    exact ⟨m + k, by omega, by omega, (get_extract hk).symm⟩
  · rintro ⟨i, h₁, h₂, rfl⟩
    have := get_extract (xs := s) (m := m) (n := n) (k := i - m) (by omega)
    rw [Nat.add_sub_cancel' h₁] at this
    exact this ▸ List.getElem_mem _

/-- Segments commute with letterwise maps. -/
theorem map_extract {β : Type*} (f : α → β) (xs : ωSequence α) (m n : ℕ) :
    (xs.extract m n).map f = (xs.map f).extract m n := by
  refine List.ext_getElem (by simp) fun t h₁ _ => ?_
  simp only [List.getElem_map, List.length_map, length_extract] at h₁ ⊢
  rw [get_extract h₁, get_extract h₁, get_map]

end Cslib.ωSequence
