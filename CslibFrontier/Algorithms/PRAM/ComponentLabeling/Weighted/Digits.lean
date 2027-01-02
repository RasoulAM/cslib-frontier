/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.RecordLayout
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Weighted.Reindex
public import CslibFrontier.Algorithms.PRAM.Sort.ColeRecords
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.SortSpace
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Two stable digit passes for full-width weights

The low pass reads each input word directly. The high pass reads through
the first permutation, then composes the two permutations with one
in-place gather. Only the digits are paired with slot numbers.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Weighted

open Ranked (bits base radix)

variable {n m M w P : ℕ} {memory : Memory M w} {T : Layout n m M} {wt : Fin m → ℕ}

/-- Read the low digit using the raw record number. -/
private def lowCode (T : Layout n m M) (i : Fin m) : Expr :=
  .bin .mod ((T.block .weight).atSlot i) (.literal (radix n m))

/-- Read the high digit using the low pass output. -/
private def highCode (T : Layout n m M) (i : Fin m) : Expr :=
  .bin .div (.readIndexed (T.block .weight).base ((T.block .perm).atSlot i))
    (.literal (radix n m))

/-- Save the first permutation. -/
private def lowPass (T : Layout n m M) (w : ℕ) : Program P :=
  (Cole.permutationProgram (scratch T) (lowCode T) (base n m w - 1)).seq
    (.stage ((T.block .perm).write (Cole.sourceCode (scratch T))))

/-- The record sort carries the original slot number as its only payload. -/
private def records (T : Layout n m M) : Cole.RecordLayout m 1 M where
  column _ := T.block .perm
  separate := fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  scratch := scratch T
  scratchDisjoint _ := (T.disjoint (by decide : Column.work ≠ .perm)).mono_left (scratch_subset T)

/-- Order complete words using the same two blocks for both passes. -/
def digits (T : Layout n m M) (w : ℕ) : Program P :=
  (lowPass T w).seq ((records T).program (highCode T) (base n m w - 1))

/-- First pass including its ID output. -/
@[expose] def lowLimit (m M : ℕ) : Usage :=
  (Cole.permutationLimit m M 4 2).thenDo ⟨7, 1 + m * 6, M + m * 3⟩

/-- Complete cost of the permutation. -/
@[expose] def digitLimit (m M : ℕ) := (lowLimit m M).thenDo (Cole.recordLimit m 1 M 7 2)

variable (hw : bits n m ≤ w) (hp : 7 * Cole.bankSize (Nat.clog 2 m) ≤ P) (addr : M ≤ 2 ^ w)
  (weight : (T.block .weight).Has memory wt)

include hw hp addr weight

private theorem low_spec :
    (lowPass T w : Program P).FramedSpec .crew memory (temporary T) (lowLimit m M)
      (fun out => IDs T out (Tuple.sort (low (radix n m) wt))) := by
  let key := low (radix n m) wt
  have lt (i) : key i < radix n m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have bound : radix n m ≤ base n m w :=
    Nat.pow_le_pow_right (by decide) (by unfold bits at hw; omega)
  have le (i) : key i ≤ base n m w - 1 := Nat.le_sub_one_of_lt ((lt i).trans_le bound)
  have eval (i : Fin m) : Evaluates memory (lowCode T i) (key i) 4 2 :=
    (weight.eval addr i).bin (op := .mod) (.literal memory (Ranked.radix_fit hw))
      ((Ranked.radix_fit hw).of_le (lt i).le)
  have writes : Set.range (scratch T).cell ⊆ Set.range (T.block .work).cell := scratch_subset T
  refine ((Cole.permutationProgram_spec (scratch T) memory hp addr
    (Ranked.packing hw) le 4 2 eval).mono writes le_rfl (fun _ done => done)).seq ?_
  intro mem sorted
  have src := (Cole.permutation_reads (scratch := scratch T) addr sorted).1
  have lanes : m ≤ P := by simpa using Cole.fieldLanes (f := 1) hp (by decide)
  exact (T.block .perm).write_spec lanes
    (fun _ => Fin.val_lt_of_le _ addr) src .crew

private theorem high_spec (ids : IDs T memory (Tuple.sort (low (radix n m) wt))) :
    ((records T).program (highCode T) (base n m w - 1) : Program P).FramedSpec .crew memory
      (temporary T) (Cole.recordLimit m 1 M 7 2)
      (fun out => IDs T out (order (radix n m) wt)) := by
  let key := high (radix n m) wt
  let p := Tuple.sort (low (radix n m) wt)
  have lt (i) : key i < base n m w := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < radix n m from Nat.two_pow_pos _)).2
    rw [Ranked.split_width hw, ← weight (p i)]
    exact (memory _).property
  have le (i) : key i ≤ base n m w - 1 := Nat.le_sub_one_of_lt (lt i)
  have eval (i : Fin m) : Evaluates memory (highCode T i) (key i) 7 2 :=
    (weight.indexed (i := p i) addr (Block.Has.eval ids addr i)).bin (op := .div)
      (.literal memory (Ranked.radix_fit hw)) ((lt i).trans_le Ranked.base_le)
  refine ((records T).program_spec memory hp (Cole.fieldLanes hp (by decide)) addr
    (Ranked.packing hw) le 7 2 eval).mono ?_ le_rfl ?_
  · exact Set.union_subset (Set.iUnion_subset fun _ => Set.subset_union_right)
      ((scratch_subset T).trans Set.subset_union_left)
  intro mem done i
  exact (congrArg Subtype.val (done 0 i)).trans (ids (Tuple.sort key i))

/-- For any input words, return the permutation of the original records. -/
theorem digits_spec :
    (digits T w : Program P).FramedSpec .crew memory (temporary T) (digitLimit m M)
      (fun out => IDs T out (order (radix n m) wt)) := by
  refine (low_spec hw hp addr weight).withFrame.seqWithin subset_rfl ?_
  rintro mem ⟨frame, ids⟩
  exact high_spec hw hp addr (weight.keep frame (untouched T (by decide) (by decide))) ids

end Cslib.PRAM.ComponentLabeling.Weighted
