/-
Copyright (c) 2026 Evelyn Mitchell, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Dedup.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.Dedup
import Std.Data.HashSet.Lemmas

/-!
# Filtering and removing duplicates

`List.dedup` keeps the last copy of each entry. Filtering commutes with it, as lists and not only
as sets: the copies that `dedup` removes are equal to the copy it keeps, so a filter keeps or
removes all of them together. Appending a singleton drops earlier copies of that element and keeps
the new copy at the end, which yields a linear-time hash-set implementation of `List.dedup` on a
reversed list (`dedupRev`).

## Main definitions

* `Cslib.ForMathlib.List.dedupRev`: linear-time hash-set deduplication of a reversed list,
  preserving `List.dedup` last-occurrence order.

## Main results

* `Cslib.ForMathlib.List.dedup_filter`: removing duplicates after filtering is filtering after
  removing duplicates.
* `Cslib.ForMathlib.List.dedup_append_singleton`: removing duplicates after appending `[x]` drops
  earlier copies of `x` and keeps `x` at the end.
* `Cslib.ForMathlib.List.dedupRev_eq`: `dedupRev rev = rev.reverse.dedup`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*}

/-- Removing duplicates after filtering is filtering after removing duplicates. -/
theorem dedup_filter [DecidableEq α] (p : α → Bool) (l : List α) :
    (l.filter p).dedup = l.dedup.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a ∈ l <;> by_cases hp : p a <;>
      simp [dedup_cons_of_mem, dedup_cons_of_notMem, ha, hp, ih]

/-- Removing duplicates after appending `[x]` drops earlier copies of `x` and keeps `x` at the
end. -/
theorem dedup_append_singleton [DecidableEq α] (l : List α) (x : α) :
    (l ++ [x]).dedup = (l.filter (· != x)).dedup ++ [x] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax
      simp [ih]
    · by_cases ha : a ∈ l <;>
        simp [hax, ha, bne_iff_ne.mpr hax, ih]

@[specialize]
private def dedupRevLoop [BEq α] [Hashable α] : List α → Std.HashSet α → List α → List α
  | [], _, out => out
  | x :: rest, seen, out =>
    if seen.contains x then dedupRevLoop rest seen out
    else dedupRevLoop rest (seen.insert x) (x :: out)

/-- Linear-time `Std.HashSet`-backed deduplication of a reversed list `rev`, keeping the first
occurrence in `rev` (equivalently the last occurrence in `rev.reverse`) so that
`dedupRev rev = rev.reverse.dedup`. -/
@[inline]
def dedupRev [BEq α] [Hashable α] : List α → List α
  | [] => []
  | [x] => [x]
  | rev => dedupRevLoop rev (Std.HashSet.emptyWithCapacity 8) []

private theorem dedupRevLoop_eq [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (rev : List α) (seen : Std.HashSet α) (out : List α),
      dedupRevLoop rev seen out =
        (rev.reverse.filter fun y => !seen.contains y).dedup ++ out
  | [], _, out => by simp [dedupRevLoop]
  | x :: rest, seen, out => by
    simp only [dedupRevLoop, List.reverse_cons, List.filter_append, List.filter_cons,
      List.filter_nil]
    cases h : seen.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        dedupRevLoop_eq rest (seen.insert x) (x :: out)]
      rw [dedup_append_singleton, List.append_assoc, List.singleton_append, List.filter_filter]
      congr 2
      refine List.filter_congr fun y _ => ?_
      simp only [Std.HashSet.contains_insert, Bool.not_or]
      by_cases hy : x = y
      · subst hy
        simp
      · simp [beq_eq_false_iff_ne.mpr hy, Ne.symm hy]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.append_nil,
        dedupRevLoop_eq rest seen out]

/-- `dedupRev rev` agrees with `rev.reverse.dedup`. -/
theorem dedupRev_eq [DecidableEq α] [BEq α] [Hashable α] [LawfulBEq α] (rev : List α) :
    dedupRev rev = rev.reverse.dedup := by
  match rev with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    dsimp only [dedupRev]
    rw [dedupRevLoop_eq, List.append_nil]
    have hfilt : (x :: y :: rest).reverse.filter
        (fun a => !(Std.HashSet.emptyWithCapacity 8).contains a) = (x :: y :: rest).reverse := by
      refine List.filter_eq_self.mpr fun a _ => ?_
      simp [Std.HashSet.contains_emptyWithCapacity]
    rw [hfilt]

end Cslib.ForMathlib.List
