/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn

/-!
# Ordered finite-set enumeration and filtering

## Main results

* `Finset.sort_eq_filter_finRange`: a level set in increasing order is the filtered level list.
* `Finset.ofFn_orderEmbOfFin`: values at its ordered positions form its sorted mapped list.
* `Finset.filter_fin_lt_succ`: filtering `Fin n` by `< k + 1` inserts `⟨k, hk⟩` into the `< k` set.
* `Cslib.ForMathlib.Finset.filter_finRange_lt_succ_of_mem`: extending a filtered `List.finRange n`
  prefix from `k` to `k + 1` appends `⟨k, hk⟩` when `⟨k, hk⟩ ∈ s`.
-/

public section

namespace Finset

/-- Increasing level-set enumeration is ordinary filtering of all levels. -/
theorem sort_eq_filter_finRange {L : ℕ} (s : Finset (Fin L)) :
    s.sort = (List.finRange L).filter fun i => decide (i ∈ s) := by
  apply s.sortedLT_sort.eq_of_mem_iff
    ((List.sortedLT_finRange L).pairwise.filter _ |>.sortedLT)
  intro a
  simp

/-- Applying a function to the ordered finite-set positions agrees with its sorted list. -/
theorem ofFn_orderEmbOfFin {α β : Type*} [LinearOrder α] (s : Finset α)
    {k : ℕ} (h : s.card = k) (f : α → β) :
    List.ofFn (fun i => f (s.orderEmbOfFin h i)) = s.sort.map f := by
  rw [← s.listMap_orderEmbOfFin_finRange h, List.map_map, List.ofFn_eq_map]
  rfl

/-- Filtering `Fin n` by `z.val < k + 1` inserts `⟨k, hk⟩` into the `z.val < k` prefix. -/
theorem filter_fin_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun z : Fin n => z.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun z : Fin n => z.val < k) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

end Finset

namespace Cslib.ForMathlib.Finset

/-- Extending a filtered `List.finRange` prefix from `k` to `k + 1` appends `⟨k, hk⟩` when
`⟨k, hk⟩ ∈ s`. -/
theorem filter_finRange_lt_succ_of_mem {n k : ℕ} {s : Finset (Fin n)}
    (hk : k < n) (hmem : (⟨k, hk⟩ : Fin n) ∈ s) :
    (List.finRange n).filter (fun i => decide (i ∈ s ∧ i.val < k + 1)) =
      (List.finRange n).filter (fun i => decide (i ∈ s ∧ i.val < k)) ++ [⟨k, hk⟩] := by
  apply ((List.sortedLT_finRange n).pairwise.filter _).sortedLT.eq_of_mem_iff
    (List.pairwise_append.mpr ⟨(List.sortedLT_finRange n).pairwise.filter _,
      List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]
        exact (of_decide_eq_true (List.mem_filter.mp ha).2).2⟩).sortedLT
  intro i
  simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_singleton, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  exact ⟨fun ⟨hi, h⟩ => h.imp (And.intro hi) id,
    fun h => h.elim (fun ⟨hi, hlt⟩ => ⟨hi, Or.inl hlt⟩)
      fun he => ⟨(Fin.ext he : i = ⟨k, hk⟩).symm ▸ hmem, Or.inr he⟩⟩

end Cslib.ForMathlib.Finset
