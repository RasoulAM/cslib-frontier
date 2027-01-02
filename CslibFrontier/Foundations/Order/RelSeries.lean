/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib.Order.RelSeries)

public import CslibFrontier.Init
public import Mathlib.Order.RelSeries

/-!
# Membership in mapped and joined relation series

## Main results

* `Cslib.ForMathlib.RelSeries.exists_of_mem_map` recovers a preimage on the original series.
* `Cslib.ForMathlib.RelSeries.mem_or_mem_of_mem_smash` locates a member on one of the two parts.
-/

public section

namespace Cslib.ForMathlib.RelSeries

variable {α β : Type*} {r : SetRel α α} {s : SetRel β β}

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom s} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- A member of two joined series lies on one of them. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [RelSeries.smash]

end Cslib.ForMathlib.RelSeries
