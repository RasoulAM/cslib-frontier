/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Layers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Ordering candidates for the OCT shadow selector

Represent a set by the increasing list of its label positions. The same set can
arise from several predecessors in the upper shadow. Before the pivot scan,
remove repetitions and restore the lexicographic order of the candidates.

## Main results

* `Cslib.Complexity.OCT.Layers.computableInPolyTime_columns` restores the column
  order from any enumeration under a strictly increasing numbering.
* `Cslib.Complexity.OCT.Layers.computableInPolyTime_upShadow` computes the ordered
  upper shadow using the positions missing from each set.
-/

public section

namespace Cslib.Complexity.OCT.Layers

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Read the positions assigned by `v` in increasing label order. -/
@[expose] def tag {U : Type*} [LinearOrder U] (v : U → ℕ) (Y : Finset U) : List ℕ :=
  (Y.sort (· ≤ ·)).map v

/-- A list of framed sets, each a list of framed unary positions in order.
Each frame prefixes every bit by a one and ends with a zero. -/
abbrev encFamily : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

variable {α : Type} {enc : α ↪ List Bool} {U : α → Type*} [∀ x, LinearOrder (U x)]

/-- Sort the numbered sets into the exact column order, dropping repeats.
The numbering may skip positions and need not itself be computed. -/
theorem computableInPolyTime_columns (v : ∀ x, U x → ℕ) (hv : ∀ x, StrictMono (v x))
    (ys : ∀ x, List (Finset (U x)))
    (hlist : ComputableInPolyTime (fun x => (ys x).map (tag (v x))) enc encFamily) :
    ComputableInPolyTime (fun x => (columns (ys x).toFinset).map (tag (v x)))
      enc encFamily := by
  refine (mergeSort_le (dedup hlist) list_lex_le_unary).of_enc_eq fun x => congrArg encFamily ?_
  refine List.SortedLT.eq_of_mem_iff ?_ ?_ ?_
  · apply List.Pairwise.sortedLT
    exact (pairwise_columns _).map (tag (v x)) fun _ _ h =>
      List.map_lt (fun _ _ h' => hv x h') h
  · exact List.sortedLE_mergeSort.sortedLT_of_nodup
      ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _))
  · intro l
    simp only [List.mem_mergeSort, List.mem_dedup, List.mem_map, mem_columns, List.mem_toFinset]

/-- From the unary universe size and the numbered columns, enumerate the upper
shadow in column order. Insert only missing positions, then normalize the family
so that even sets with several predecessors occur just once. -/
theorem computableInPolyTime_upShadow [∀ x, Fintype (U x)] {m : α → ℕ}
    (u : ∀ x, Fin (m x) ≃o U x) (F : ∀ x, Finset (Finset (U x)))
    (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime
      (fun x => (columns (F x)).map (tag fun w => ((u x).symm w).val)) enc encFamily) :
    ComputableInPolyTime
      (fun x => (columns (F x).upShadow).map (tag fun w => ((u x).symm w).val))
      enc encFamily := by
  let v (x : α) (w : U x) := ((u x).symm w).val
  have hv (x : α) : StrictMono (v x) := fun _ _ h => (u x).symm.strictMono h
  let ys (x : α) := (columns (F x)).flatMap fun Y =>
    ((List.ofFn (u x)).filter fun w => decide (w ∉ Y)).map fun w => insert w Y
  have cover (x : α) : (ys x).toFinset = (F x).upShadow := by
    ext Z
    have all (w : U x) : w ∈ List.ofFn (u x) := List.mem_ofFn.mpr ((u x).surjective w)
    simp only [ys, List.mem_toFinset, List.mem_flatMap, mem_columns, List.mem_map, List.mem_filter,
      all, true_and, decide_eq_true_eq, Finset.mem_upShadow_iff]
  simp_rw [← cover]
  apply computableInPolyTime_columns v hv ys
  let extend (x : α) (l : List ℕ) :=
    ((List.range (m x)).filter fun i => decide (i ∉ l)).map fun i =>
      (i :: l).mergeSort (· ≤ ·)
  have hext : ComputableInPolyTime (fun p : α × List ℕ => extend p.1 p.2)
      (encProd enc (encList encUnary)) encFamily := by
    let input := encProd enc (encList encUnary)
    have hl := (fst input encUnary).snd'
    have hi := snd input encUnary
    have ht := filterWithInput (test := fun p i => decide (i ∉ p.2))
      (unary_range' (hm.comp' (fst enc (encList encUnary))))
      (ComputableInPolyTime.decide_not (decide_mem hl hi))
    exact mapWithInput (f := fun p i => (i :: p.2).mergeSort (· ≤ ·))
      ht (mergeSort_le (cons' hi hl) unary_le)
  change ComputableInPolyTime (fun x => (columns (F x)).map (tag (v x))) enc encFamily at hf
  refine (flatMapWithInput (f := extend) hf hext).of_enc_eq fun x => congrArg encFamily ?_
  unfold ys
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro Y _
  have positions : (List.ofFn (u x)).map (v x) = List.range (m x) := by
    rw [List.ofFn_eq_map, List.map_map, ← List.map_coe_finRange_eq_range]
    simp [v, Function.comp_def]
  have missing (w : U x) : decide (v x w ∉ tag (v x) Y) = decide (w ∉ Y) := by
    simp [tag, List.mem_map_of_injective (hv x).injective]
  simp only [extend, ← positions, List.filter_map, List.map_map, Function.comp_def, missing]
  apply List.map_congr_left
  intro w hw
  have h : w ∉ Y := of_decide_eq_true (List.mem_filter.mp hw).2
  have hp : ((insert w Y).sort (· ≤ ·)).Perm (w :: Y.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Multiset.cons_coe, Finset.sort_eq,
      Finset.insert_val_of_notMem h]
  exact List.Perm.eq_of_sortedLE ((hv x).sortedLE_listMap.mpr (insert w Y).sortedLT_sort.sortedLE)
    List.sortedLE_mergeSort ((hp.map (v x)).trans (List.mergeSort_perm _ _).symm)

end Cslib.Complexity.OCT.Layers
