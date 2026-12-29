/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Inverted position indices and single-pass index filters on lists

Linear-time list position queries and range-filter helpers:

* `Cslib.ForMathlib.List.posIndex` builds an inverted `Std.HashMap` mapping each value `w` to the
  ascending list of indices `o < xs.length` where `xs[o]? == some w`.
* `Cslib.ForMathlib.List.filterIndicesRev` and `Cslib.ForMathlib.List.filterIndices` collect
  matching (optionally shifted) indices in a single pass without repeated `xs[o]?` list indexing.
* `Cslib.ForMathlib.List.filter_range_decide_lt_and` truncates a guarded filter on `List.range cap`
  to `List.range oc` whenever `oc ≤ cap`.

## Main definitions

* `Cslib.ForMathlib.List.posIndex`: inverted position map `Std.HashMap α (List ℕ)` of a list.
* `Cslib.ForMathlib.List.filterIndicesRev`, `Cslib.ForMathlib.List.filterIndices`: single-pass
  tail-recursive position filters.

## Main results

* `Cslib.ForMathlib.List.posIndex_getD`: lookup in `posIndex xs` equals filtering
  `List.range xs.length` by `xs[o]? == some w`.
* `Cslib.ForMathlib.List.filterIndicesRev_reverse`, `Cslib.ForMathlib.List.filterIndices_eq`,
  `Cslib.ForMathlib.List.filterIndicesRev_map_beq`, `Cslib.ForMathlib.List.filterIndicesRev_beq`,
  `Cslib.ForMathlib.List.filterIndices_beq`: equivalence of single-pass index filters with
  `List.range`-based specifications.
* `Cslib.ForMathlib.List.filter_range_decide_lt_and`: truncating a `decide (o < oc) && p o`
  filter over `List.range cap` to `List.range oc`.
-/

public section

namespace Cslib.ForMathlib.List

@[specialize]
private def posIndexRev {α : Type*} [BEq α] [Hashable α] :
    List α → ℕ → Std.HashMap α (List ℕ) → Std.HashMap α (List ℕ)
  | [], _, m => m
  | x :: rest, k, m =>
    let idx := k - 1
    let cur := m.getD x []
    posIndexRev rest idx (m.insert x (idx :: cur))

/-- Build an inverted position index mapping each element `w` of `xs` to the ascending list of
positions `o < xs.length` where `xs[o]? == some w`. -/
@[inline]
def posIndex {α : Type*} [BEq α] [Hashable α] (xs : List α) : Std.HashMap α (List ℕ) :=
  let rev := xs.reverse
  posIndexRev rev rev.length (Std.HashMap.emptyWithCapacity 8)

private theorem posIndexRev_getD {α : Type*} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] :
    ∀ (rev : List α) (m : Std.HashMap α (List ℕ)) (w : α),
      (posIndexRev rev rev.length m).getD w [] =
        ((List.range rev.length).filter fun o => rev.reverse[o]? == some w) ++ m.getD w []
  | [], m, w => by simp [posIndexRev]
  | x :: rest, m, w => by
    simp only [posIndexRev, List.length_cons, Nat.add_sub_cancel]
    rw [posIndexRev_getD rest (m.insert x (rest.length :: m.getD x [])) w, List.range_succ,
      List.filter_append, List.filter_cons, List.filter_nil, List.reverse_cons]
    have hleft : (List.range rest.length).filter (fun o => (rest.reverse ++ [x])[o]? == some w) =
        (List.range rest.length).filter fun o => rest.reverse[o]? == some w := by
      refine List.filter_congr fun o ho => ?_
      rw [List.getElem?_append_left (by simpa using List.mem_range.mp ho)]
    rw [hleft, show (rest.reverse ++ [x])[rest.length]? = some x by
      rw [← List.length_reverse (as := rest), List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]]
    simp only [Option.some_beq_some, Std.HashMap.getD_insert]
    by_cases hxw : (x == w) = true
    · simp [hxw, Std.HashMap.getD_congr hxw, List.append_assoc]
    · simp [hxw]

/-- Looking up `w` in `posIndex xs` returns all indices `o < xs.length` with `xs[o]? == some w`,
in ascending order. -/
theorem posIndex_getD {α : Type*} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) (w : α) :
    (posIndex xs).getD w [] = (List.range xs.length).filter fun o => xs[o]? == some w := by
  rw [posIndex, posIndexRev_getD, List.length_reverse, List.reverse_reverse,
    Std.HashMap.getD_emptyWithCapacity, List.append_nil]

/-- Accumulate in reverse order the shifted indices `off + idx` of entries in `xs` satisfying `p`,
starting at index `idx` and prepending onto `acc`. -/
@[expose, specialize]
def filterIndicesRev {α : Type*} (p : α → Bool) (off : ℕ) : List α → ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | x :: xs, idx, acc =>
    filterIndicesRev p off xs (idx + 1) (if p x then (off + idx) :: acc else acc)

/-- Reversing `filterIndicesRev p off xs idx acc` appends onto `acc.reverse` the shifted positions
`off + (idx + o)` of elements of `xs` satisfying `p`. -/
theorem filterIndicesRev_reverse {α : Type*} (p : α → Bool) (off : ℕ) :
    ∀ (xs : List α) (idx : ℕ) (acc : List ℕ),
      (filterIndicesRev p off xs idx acc).reverse =
        acc.reverse ++ (((List.range xs.length).filter fun o =>
          (xs[o]?.map p).getD false).map fun o => off + (idx + o))
  | [], _, acc => by simp [filterIndicesRev]
  | x :: xs, idx, acc => by
    simp only [filterIndicesRev, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map,
      Function.comp_def, List.getElem?_cons_succ]
    rw [filterIndicesRev_reverse p off xs (idx + 1)]
    have hmap : (((List.range xs.length).filter fun o => (xs[o]?.map p).getD false).map
        Nat.succ).map (fun o => off + (idx + o)) =
        ((List.range xs.length).filter fun o => (xs[o]?.map p).getD false).map
          fun o => off + (idx + 1 + o) := by
      rw [List.map_map]
      refine List.map_congr_left fun o _ => ?_
      dsimp only [Function.comp_def]
      omega
    cases p x <;>
      simp [List.map_cons, List.reverse_cons, List.append_assoc, hmap]

/-- Single-pass ascending list of indices `o < xs.length` whose element satisfies `p`. -/
@[expose, inline]
def filterIndices {α : Type*} (p : α → Bool) (xs : List α) : List ℕ :=
  (filterIndicesRev p 0 xs 0 []).reverse

/-- `filterIndices p xs` equals filtering `List.range xs.length` by `(xs[o]?.map p).getD false`. -/
theorem filterIndices_eq {α : Type*} (p : α → Bool) (xs : List α) :
    filterIndices p xs = (List.range xs.length).filter fun o => (xs[o]?.map p).getD false := by
  rw [filterIndices, filterIndicesRev_reverse]
  simp

/-- Shifted reverse-accumulated indices where `f x == w`. -/
theorem filterIndicesRev_map_beq {α β : Type*} [BEq β] (f : α → β) (w : β) (off : ℕ)
    (xs : List α) (idx : ℕ) (acc : List ℕ) :
    (filterIndicesRev (fun x => f x == w) off xs idx acc).reverse =
      acc.reverse ++ (((List.range xs.length).filter fun o =>
        xs[o]?.map f == some w).map fun o => off + (idx + o)) := by
  rw [filterIndicesRev_reverse]
  congr 2
  refine List.filter_congr fun o _ => ?_
  cases xs[o]? <;> rfl

/-- Shifted reverse-accumulated indices where `x == w`. -/
theorem filterIndicesRev_beq {α : Type*} [BEq α] (w : α) (off : ℕ) (xs : List α) (idx : ℕ)
    (acc : List ℕ) :
    (filterIndicesRev (· == w) off xs idx acc).reverse =
      acc.reverse ++ (((List.range xs.length).filter fun o =>
        xs[o]? == some w).map fun o => off + (idx + o)) := by
  simpa only [Option.map_id, id_eq] using filterIndicesRev_map_beq id w off xs idx acc

/-- Single-pass indices `o < xs.length` where `xs[o]? == some w`. -/
theorem filterIndices_beq {α : Type*} [BEq α] (w : α) (xs : List α) :
    filterIndices (· == w) xs = (List.range xs.length).filter fun o => xs[o]? == some w := by
  rw [filterIndices_eq]
  refine List.filter_congr fun o _ => ?_
  cases xs[o]? <;> rfl

/-- Filtering `List.range cap` by `decide (o < oc) && p o` when `oc ≤ cap` equals filtering
`List.range oc` by `p`. -/
theorem filter_range_decide_lt_and {oc cap : ℕ} (hoc : oc ≤ cap) (p : ℕ → Bool) :
    (List.range cap).filter (fun o => decide (o < oc) && p o) = (List.range oc).filter p := by
  rw [show cap = oc + (cap - oc) by omega, List.range_add, List.filter_append]
  have hhigh : ((List.range (cap - oc)).map (oc + ·)).filter (fun o =>
      decide (o < oc) && p o) = [] :=
    List.filter_eq_nil_iff.mpr fun o ho => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
      simp
  rw [hhigh, List.append_nil]
  refine List.filter_congr fun o ho => ?_
  rw [decide_eq_true (List.mem_range.mp ho), Bool.true_and]

end Cslib.ForMathlib.List
