/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Erasing adjacent duplicates (`List.eraseReps`)

Core `List.eraseReps` removes consecutive equal elements of a list in a single linear pass.
This module proves that `List.eraseReps` preserves membership under a lawful `BEq` instance
(`Cslib.ForMathlib.List.mem_eraseReps`) and turns any non-decreasing list over a linear order
into a strictly increasing list (`Cslib.ForMathlib.List.pairwise_lt_eraseReps`).

## Main results

* `Cslib.ForMathlib.List.mem_eraseReps`: `x ∈ l.eraseReps ↔ x ∈ l`.
* `Cslib.ForMathlib.List.pairwise_lt_eraseReps`:
  `l.Pairwise (· ≤ ·) → l.eraseReps.Pairwise (· < ·)`.
-/

public section

namespace Cslib.ForMathlib.List

variable {α : Type*}

private theorem eraseRepsLoop_nil [BEq α] (a : α) (acc : List α) :
    List.eraseRepsBy.loop (· == ·) a [] acc = (a :: acc).reverse := rfl

private theorem eraseRepsLoop_cons (r : α → α → Bool) (a a' : α) (as acc : List α) :
    List.eraseRepsBy.loop r a (a' :: as) acc =
      match r a a' with
      | true => List.eraseRepsBy.loop r a as acc
      | false => List.eraseRepsBy.loop r a' as (a :: acc) := rfl

/-- Membership invariant for the worker `List.eraseRepsBy.loop (· == ·)` with `acc` holding the
elements kept so far in reverse order and `a` the last element seen. -/
private theorem mem_eraseRepsLoop [BEq α] [LawfulBEq α] {x a : α} {as acc : List α} :
    x ∈ List.eraseRepsBy.loop (· == ·) a as acc ↔ x ∈ acc ∨ x = a ∨ x ∈ as := by
  induction as generalizing a acc with
  | nil =>
    rw [eraseRepsLoop_nil, List.mem_reverse, List.mem_cons]
    simp only [List.not_mem_nil, or_false]
    exact or_comm
  | cons a' as ih =>
    rw [eraseRepsLoop_cons]
    cases h : (a == a')
    · dsimp only
      rw [ih, List.mem_cons, List.mem_cons, or_assoc, or_left_comm (a := x = a)]
    · dsimp only
      have heq : a = a' := beq_iff_eq.1 h
      subst heq
      rw [ih, List.mem_cons, or_self_left]

/-- Strict-order invariant for the worker `List.eraseRepsBy.loop (· == ·)` with `acc` decreasing
below `a` and `a :: as` non-decreasing. -/
private theorem pairwise_lt_eraseRepsLoop [LinearOrder α] [BEq α] [LawfulBEq α]
    {a : α} {as acc : List α}
    (hacc : (a :: acc).Pairwise (· > ·)) (has : (a :: as).Pairwise (· ≤ ·)) :
    (List.eraseRepsBy.loop (· == ·) a as acc).Pairwise (· < ·) := by
  induction as generalizing a acc with
  | nil => rwa [eraseRepsLoop_nil, List.pairwise_reverse]
  | cons a' as ih =>
    rw [eraseRepsLoop_cons]
    obtain ⟨hle, has'⟩ := List.pairwise_cons.1 has
    cases h : (a == a')
    · dsimp only
      have hne : a ≠ a' := beq_eq_false_iff_ne.1 h
      have hlt : a < a' := lt_of_le_of_ne (hle a' List.mem_cons_self) hne
      refine ih (List.pairwise_cons.2 ⟨fun b hb => ?_, hacc⟩) has'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hlt
      · exact ((List.pairwise_cons.1 hacc).1 b hb).trans hlt
    · dsimp only
      have heq : a = a' := beq_iff_eq.1 h
      subst heq
      exact ih hacc (List.pairwise_cons.2
        ⟨fun b hb => hle b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.1 has').2⟩)

/-- Erasing adjacent duplicates preserves list membership. -/
@[simp]
theorem mem_eraseReps [BEq α] [LawfulBEq α] {x : α} {l : List α} :
    x ∈ l.eraseReps ↔ x ∈ l := by
  cases l with
  | nil => rfl
  | cons a as =>
    change x ∈ List.eraseRepsBy.loop (· == ·) a as [] ↔ x ∈ a :: as
    rw [mem_eraseRepsLoop, List.mem_cons]
    simp only [List.not_mem_nil, false_or]

/-- Erasing adjacent duplicates from a non-decreasing list yields a strictly increasing list. -/
theorem pairwise_lt_eraseReps [LinearOrder α] [BEq α] [LawfulBEq α] {l : List α}
    (h : l.Pairwise (· ≤ ·)) : l.eraseReps.Pairwise (· < ·) := by
  cases l with
  | nil => exact List.Pairwise.nil
  | cons a as => exact pairwise_lt_eraseRepsLoop (List.pairwise_singleton _ a) h

end Cslib.ForMathlib.List
