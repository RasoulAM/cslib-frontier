/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Basic

/-!
# List fold invariants and selection

## Main results

* `List.foldl_take_invariant`: an index-dependent invariant holds after every prefix of a fold.
* `List.foldl_keep_fst`, `List.foldl_fixedContext`: folding a step that keeps the first component
  of a pair preserves that component and lifts through an accumulator map.
* `List.foldr_ite_eq_of_mem`: a chain of equality tests selects the branch of a contained tag,
  regardless of duplicates or fallback. Used by finite-control certificates.
* `List.foldl_or_eq`, `List.foldl_min_add_eq`: folding a disjunction is `List.any`, and folding a
  sum capped at `cap` caps the sum.
* `List.foldl_append_singleton_eq_append_map`: appending mapped elements to an initial prefix.
* `Cslib.ForMathlib.List.apply_take_of_append_singleton`: step-appending list maps commute with
  `List.take` up to the initial offset `(f []).length`.

## References

Adapts the selection identity from Computability/Probabilistic/Finite.lean on the cslib
`crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

/-- Appending one mapped element at each fold step preserves the initial output prefix. -/
theorem List.foldl_append_singleton_eq_append_map {α β : Type*} (f : α → β)
    (xs : List α) (init : List β) :
    xs.foldl (fun acc x => acc ++ [f x]) init = init ++ xs.map f := by
  simp only [List.foldl_append_eq_append, ← List.flatMap_def, ← List.map_eq_flatMap]

/-- An invariant depending on the number of consumed elements holds after every bounded prefix
fold if it holds initially and is preserved by the next list element. Unlike `List.foldlRecOn`,
preservation may depend on the position. This is a semantic rule with no resource assumptions. -/
theorem List.foldl_take_invariant {α β : Type*} (l : List α) (step : β → α → β) (init : β)
    (P : ℕ → β → Prop) (hbase : P 0 init)
    (hstep : ∀ i (hi : i < l.length) state, P i state → P (i + 1) (step state l[i])) :
    ∀ i, i ≤ l.length → P i ((l.take i).foldl step init) := by
  intro i
  induction i with
  | zero => intro _; simpa only [List.take_zero, List.foldl_nil] using hbase
  | succ i ih =>
    intro hi
    have hlt : i < l.length := Nat.lt_of_succ_le hi
    simpa only [List.take_succ_eq_append_getElem hlt, List.foldl_append,
      List.foldl_cons, List.foldl_nil] using hstep i hlt _ (ih (Nat.le_of_lt hlt))

/-- Folding a step that keeps the first component of a pair preserves that component and folds
over the second. -/
theorem List.foldl_keep_fst {ι π α : Type*} (step : π → α → ι → α)
    (par : π) (xs : List ι) (init : α) :
    xs.foldl (fun pa i => (pa.1, step pa.1 pa.2 i)) (par, init) =
      (par, xs.foldl (step par) init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- A left fold whose step keeps a fixed context `c` on every element of `ws`, and acts on the
accumulator through `φ` as `step'` does, is after `φ` the fold of `step'`. -/
theorem List.foldl_fixedContext {γ α β ι : Type*} (step : γ × α → ι → γ × α) (φ : α → β)
    (step' : β → ι → β) (c : γ) {ws : List ι}
    (hstep : ∀ acc, ∀ w ∈ ws, (step (c, acc) w).1 = c ∧ φ (step (c, acc) w).2 = step' (φ acc) w)
    (acc : α) :
    φ (ws.foldl step (c, acc)).2 = ws.foldl step' (φ acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    have hw := hstep acc w List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons,
      show step (c, acc) w = (c, (step (c, acc) w).2) from Prod.ext hw.1 rfl,
      ih (fun a x hx => hstep a x (List.mem_cons_of_mem w hx)), hw.2]

/-- A chain of equality tests selects a contained tag, regardless of duplicates or fallback. -/
theorem List.foldr_ite_eq_of_mem {Tag Value : Type*} [DecidableEq Tag]
    (tags : List Tag) (tag : Tag) (branch : Tag → Value) (fallback : Value) (h : tag ∈ tags) :
    tags.foldr (fun candidate rest => if tag = candidate then branch candidate else rest)
      fallback = branch tag := by
  induction tags with
  | nil => simp at h
  | cons candidate tags ih =>
    by_cases heq : tag = candidate
    · simp [heq]
    · simp only [List.foldr_cons, heq, ↓reduceIte]
      exact ih (List.mem_cons.mp h |>.resolve_left heq)

/-- Folding a disjunction over a list adds whether some element satisfies the test. -/
theorem List.foldl_or_eq {α : Type*} (f : α → Bool) (b : Bool) (l : List α) :
    l.foldl (fun acc x => acc || f x) b = (b || l.any f) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.or_assoc]

/-- Folding a sum capped at `cap` over a list, from a value at most `cap`, caps the whole sum. -/
theorem List.foldl_min_add_eq {α : Type*} (cap : ℕ) (f : α → ℕ) {b : ℕ} (hb : b ≤ cap)
    (l : List α) : l.foldl (fun acc x => min cap (acc + f x)) b = min cap (b + (l.map f).sum) := by
  induction l generalizing b with
  | nil => simpa using (Nat.min_eq_right hb).symm
  | cons x l ih =>
    rw [List.foldl_cons, ih (Nat.min_le_left _ _), List.map_cons, List.sum_cons]
    omega

@[simp] theorem foldl_and_eq_and_all {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun ok x => ok && p x) init = (init && xs.all p)
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_and_eq_and_all, List.all_cons, Bool.and_assoc]

/-- Counting elements with `foldl (fun n _ => n + 1)` adds the list length. -/
theorem List.foldl_add_one {α : Type*} (l : List α) (m : ℕ) :
    l.foldl (fun n _ => n + 1) m = m + l.length := by
  induction l generalizing m with
  | nil => simp
  | cons _ t ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    omega

namespace Cslib.ForMathlib.List

/-- Any list map that appends one element per input element commutes with `List.take` up to the
initial offset `(f []).length`. -/
theorem apply_take_of_append_singleton {α β : Type*} (f : List α → List β)
    (hstep : ∀ xs x, ∃ r, f (xs ++ [x]) = f xs ++ [r]) (xs : List α) (n : ℕ) :
    f (xs.take n) = (f xs).take ((f []).length + n) := by
  have hlen : ∀ ys, (f ys).length = (f []).length + ys.length := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil => simp
    | append_singleton ys y ih =>
      obtain ⟨r, hr⟩ := hstep ys y
      simp [hr, ih, Nat.add_assoc]
  induction xs using List.reverseRecOn with
  | nil => simp [List.take_of_length_le]
  | append_singleton xs x ih =>
    obtain ⟨r, hr⟩ := hstep xs x
    by_cases hle : n ≤ xs.length
    · rw [List.take_append_of_le_length hle, hr,
        List.take_append_of_le_length (by rw [hlen xs]; omega), ih]
    · have hge : (xs ++ [x]).length ≤ n := by
        simp
        omega
      rw [List.take_of_length_le hge, List.take_of_length_le (by rw [hlen (xs ++ [x])]; omega)]

end Cslib.ForMathlib.List
