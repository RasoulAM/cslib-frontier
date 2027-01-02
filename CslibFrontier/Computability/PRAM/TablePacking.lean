/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.Tables
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Packing named tables in a contiguous block

The first occurrence of each table name reserves the corresponding interval in the
block. Repeated names waste space but do not invalidate the packing.

## Main results

* `packed` realizes a table layout in a block of the sum of the lengths.
* `packed_subset` keeps writes to any of these tables within the block.
* `indexed` tabulates the same layout for repeated lookup during code generation.
-/

public section

namespace Cslib.PRAM.Tables

variable {ι : Type*} (len : ι → ℕ) [DecidableEq ι]

/-- The words before table `a` when the tables are packed in the order of `names`. -/
@[expose] def offset : List ι → ι → ℕ
  | [], _ => 0
  | c :: l, a => if c = a then 0 else len c + offset l a

variable {len}

private theorem offset_add_le {names : List ι} {a : ι} (ha : a ∈ names) :
    offset len names a + len a ≤ (names.map len).sum := by
  induction names with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, offset]
    by_cases hc : c = a
    · rw [ite_eq_left hc, hc]
      omega
    · rw [ite_eq_right hc]
      have := ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hc))
      omega

private theorem offset_disjoint {names : List ι} {a b : ι} (hab : a ≠ b) (ha : a ∈ names)
    (hb : b ∈ names) :
    offset len names a + len a ≤ offset len names b ∨
      offset len names b + len b ≤ offset len names a := by
  induction names with
  | nil => cases ha
  | cons c l ih =>
    rw [offset, offset]
    by_cases hca : c = a
    · rw [ite_eq_left hca, ite_eq_right (hca ▸ hab), hca]
      omega
    · by_cases hcb : c = b
      · rw [ite_eq_right hca, ite_eq_left hcb, hcb]
        omega
      · rw [ite_eq_right hca, ite_eq_right hcb]
        have := ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hca))
          ((List.mem_cons.1 hb).resolve_left (Ne.symm hcb))
        omega

variable {M : ℕ} {names : List ι}

/-- Place all tables consecutively in the order given by `names`. -/
@[expose] def packed (len : ι → ℕ) (all : ∀ a, a ∈ names)
    (space : Block (names.map len).sum M) : Tables len M where
  block a := ⟨space.base + offset len names a, by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (offset_add_le (all a)) _).trans space.bounds⟩
  disjoint := by
    intro a b h
    rcases offset_disjoint (len := len) h (all a) (all b) with hab | hba
    · exact Block.cells_disjoint_of_before (by
        dsimp only
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hab _)
    · exact (Block.cells_disjoint_of_before (by
        dsimp only
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hba _)).symm

/-- Every packed table fits in its allocation. -/
theorem packed_subset (len : ι → ℕ) (all : ∀ a, a ∈ names)
    (space : Block (names.map len).sum M) (a : ι) :
    Set.range ((packed len all space).block a).cell ⊆ Set.range space.cell := by
  refine Block.cells_subset_of_bounds (Nat.le_add_right _ _) ?_
  change space.base + offset len names a + len a ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (offset_add_le (all a)) _

section Index

omit [DecidableEq ι]
variable [BEq ι] [Hashable ι] [LawfulBEq ι]

private def blocks (T : Tables len M) (keys : List ι) :
    Std.DHashMap ι (fun a => Block (len a) M) :=
  keys.foldr (fun a t => t.insert a (T.block a)) ∅

private theorem blocks_hit (T : Tables len M) {keys : List ι} {a : ι} (ha : a ∈ keys) :
    (blocks T keys).get? a = some (T.block a) := by
  induction keys with
  | nil => cases ha
  | cons b l ih =>
    change ((blocks T l).insert b (T.block b)).get? a = _
    by_cases h : b = a
    · subst b
      exact Std.DHashMap.get?_insert_self
    · rw [Std.DHashMap.get?_insert, dite_eq_right (mt eq_of_beq h)]
      exact ih ((List.mem_cons.1 ha).resolve_left (Ne.symm h))

/-- Compute the block addresses once for use by the program generator. -/
def indexed (T : Tables len M) (keys : List ι) (all : ∀ a, a ∈ keys) : Tables len M :=
  let dict := blocks T keys
  have hit (a : ι) : ∃ h : a ∈ dict, dict.get a h = T.block a :=
    Std.DHashMap.get?_eq_some_iff.1 (blocks_hit T (all a))
  { block := fun a => dict.get a (hit a).choose
    disjoint := by
      intro a b h
      rw [(hit a).choose_spec, (hit b).choose_spec]
      exact T.disjoint h }

theorem indexed_block (T : Tables len M) (keys : List ι) (all : ∀ a, a ∈ keys) (a : ι) :
    (T.indexed keys all).block a = T.block a :=
  (Std.DHashMap.get?_eq_some_iff.1 (blocks_hit T (all a))).choose_spec

end Index

end Cslib.PRAM.Tables
