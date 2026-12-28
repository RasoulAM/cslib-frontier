/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Entries
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CircularLists
import CslibFrontier.Foundations.GroupTheory.Perm.CycleWindow
import CslibFrontier.Foundations.GroupTheory.Perm.CycleOrder
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Labelling the trees of a forest by doubling

Given `m` edge records with ends `left j` and `right j`, of which the marked ones form a
forest, the functions below label every vertex so that two vertices get the same label
exactly when the forest joins them. Each function is a minimum found by `R` rounds of
doubling (`Cslib.FunctionalGraph.Doubling.rowMin`, `Cslib.FunctionalGraph.Doubling.window`)
or a fixed number of lookups of the others, for `2 * m ≤ 2 ^ R`. This is the form in which a
synchronous parallel program can compute them in `O(R)` rounds, at the cost of a minimum
over all `2 * m` entries for every entry and every vertex; this file gives the functions
and no program.

Edge `j` has the two entries `2 * j`, at its left end, and `2 * j + 1`, at its right end
(`Cslib.PRAM.ComponentLabeling.vert`, `Cslib.ForMathlib.Nat.pairSwap`).

* `nxt d` is the next entry of a marked edge at the vertex of `d`, in cyclic order: the
  least one above `d` if there is one (`up d`), and the least one otherwise (`wrap d`).
* `ptr d` is `nxt` of the other entry of the edge of `d`. Following `ptr` walks around
  the tree of `d` (its Euler tour), so the cycles of `ptr` are the trees.
* `lead d` is the least entry on the cycle of `d`, found by `R` rounds of doubling.
* `label v` is the vertex of `lead d` for an entry `d` at `v`, and `v` if there is none.

## Main definitions

* `Cslib.PRAM.ComponentLabeling.ForestLabels.nxt`, `Cslib.PRAM.ComponentLabeling.ForestLabels.ptr`,
  `Cslib.PRAM.ComponentLabeling.ForestLabels.lead`: the functions above.
* `Cslib.PRAM.ComponentLabeling.ForestLabels.label`: the label of a vertex.

## Main results

* `Cslib.PRAM.ComponentLabeling.ForestLabels.exists_listing_nxt`: `nxt` is a permutation of
  the entries whose cycles on the entries of marked edges are the vertices.
* `Cslib.PRAM.ComponentLabeling.ForestLabels.label_spec`: the labels are a flat labelling
  of the trees of the forest.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3.3: the walk
  around a tree is their merge of the adjacency lists of its vertices, a technique they
  credit to Tarjan and Vishkin.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ForestLabels

open Multigraph Equiv Equiv.Perm Function
open Cslib.ForMathlib.Nat (pairSwap pairSwap_div_two pairSwap_lt_two_mul pairSwapFin
  pairSwapFin_pairSwapFin pairSwapFin_ne)
open Cslib.FunctionalGraph
open Cslib.ForMathlib.Equiv.Perm
open Cslib.ForMathlib.Equiv.Perm.CycleOrder (IsCyclicSucc sentinel_min)

variable (m R : ℕ) (left right mark : ℕ → ℕ)

/-- The least entry of a marked edge above `d` at the vertex of `d`, or `2 * m`. -/
@[expose] def up (d : ℕ) : ℕ :=
  Doubling.rowMin (2 * m) (fun x =>
    if d < x ∧ (mark (x / 2) ≠ 0 ∧ vert left right x = vert left right d) then x else 2 * m) R

/-- The least entry of a marked edge at the vertex of `d`, or `2 * m`. -/
@[expose] def wrap (d : ℕ) : ℕ :=
  Doubling.rowMin (2 * m) (fun x => if mark (x / 2) ≠ 0 ∧ vert left right x = vert left right d
    then x else 2 * m) R

/-- The cyclic successor among the entries of marked edges at one vertex. -/
@[expose] def nxt (d : ℕ) : ℕ :=
  if mark (d / 2) ≠ 0 then
    (if up m R left right mark d < 2 * m then up m R left right mark d
      else wrap m R left right mark d)
  else d

/-- The successor on the tour of a tree: cross the edge, then go on around the vertex. The
inner test keeps `ptr d` an entry whatever the number of rounds (`ptr_lt`), which a table
of pointers needs before `2 * m ≤ 2 ^ R` is known. -/
@[expose] def ptr (d : ℕ) : ℕ :=
  if mark (d / 2) ≠ 0 then
    (if nxt m R left right mark (pairSwap d) < 2 * m then nxt m R left right mark (pairSwap d)
      else d)
  else d

/-- The least entry on the tour of `d`, by `R` rounds of doubling. -/
@[expose] def lead (d : ℕ) : ℕ :=
  Doubling.window min (ptr m R left right mark) (ptr m R left right mark) R d

/-- The tour leader of the entries of marked edges at `v`, or `2 * m`. -/
@[expose] def row (v : ℕ) : ℕ :=
  Doubling.rowMin (2 * m) (fun x => if mark (x / 2) ≠ 0 ∧ vert left right x = v
    then lead m R left right mark x else 2 * m) R

/-- The label of a vertex: the vertex of its tour leader, or itself. -/
@[expose] def label (v : ℕ) : ℕ :=
  if row m R left right mark v < 2 * m then vert left right (row m R left right mark v) else v

variable {m R left right mark} {n : ℕ} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
  {T : Set (Fin m)}

private theorem isLeast_up (hR : 2 * m ≤ 2 ^ R) {d : ℕ} (hd : d < 2 * m) :
    IsLeast ((fun x => if d < x ∧ (mark (x / 2) ≠ 0 ∧ vert left right x = vert left right d)
      then x else 2 * m) '' Set.Iio (2 * m)) (up m R left right mark d) := by
  exact Doubling.isLeast_rowMin _ (Nat.zero_lt_of_lt hd) hR

private theorem isLeast_wrap (hR : 2 * m ≤ 2 ^ R) {d : ℕ} (hd : d < 2 * m) :
    IsLeast ((fun x => if mark (x / 2) ≠ 0 ∧ vert left right x = vert left right d
      then x else 2 * m) '' Set.Iio (2 * m)) (wrap m R left right mark d) := by
  exact Doubling.isLeast_rowMin _ (Nat.zero_lt_of_lt hd) hR

/-- With enough rounds, the successor at a vertex is an entry. -/
theorem nxt_lt (hR : 2 * m ≤ 2 ^ R) {d : ℕ} (hd : d < 2 * m) :
    nxt m R left right mark d < 2 * m := by
  unfold nxt
  split_ifs with hst hlt
  · exact hlt
  · exact ((sentinel_min (g := fun z => z) (isLeast_wrap hR hd) fun z hz _ => hz).1
      ⟨d, hd, hst, rfl⟩).1
  · exact hd

/-- The successor on the tour is an entry, whatever the number of rounds. -/
theorem ptr_lt {d : ℕ} (hd : d < 2 * m) : ptr m R left right mark d < 2 * m := by
  unfold ptr
  split_ifs with hst hlt
  exacts [hlt, hd, hd]

private theorem isCyclicSucc_nxt (hR : 2 * m ≤ 2 ^ R) :
    IsCyclicSucc (fun d d' : Fin (2 * m) => d = d' ∨ mark (d.val / 2) ≠ 0 ∧
        (mark (d'.val / 2) ≠ 0 ∧ vert left right d' = vert left right d))
      (fun d => (⟨nxt m R left right mark d, nxt_lt hR d.isLt⟩ : Fin (2 * m))) :=
  IsCyclicSucc.of_minima (stored := fun d => mark (d / 2) ≠ 0)
    (q := fun d x => mark (x / 2) ≠ 0 ∧ vert left right x = vert left right d)
    (fun _ hd _ => isLeast_up hR hd) (fun _ hd _ => isLeast_wrap hR hd) fun _ => rfl

-- Marks are per edge, so the two entries of an edge are marked together.
private theorem mark_pairSwap (mark : ℕ → ℕ) (d : ℕ) :
    mark (pairSwap d / 2) ≠ 0 ↔ mark (d / 2) ≠ 0 := by
  rw [pairSwap_div_two]

/-- **Lists per vertex.** The cyclic successor among the entries of marked edges at one
vertex is a permutation, and its cycles on these entries are the vertices. -/
theorem exists_listing_nxt (hR : 2 * m ≤ 2 ^ R) (hleft : ∀ j : Fin m, left j = lv j)
    (hright : ∀ j : Fin m, right j = rv j) :
    ∃ p : Perm (Fin (2 * m)), (∀ d, (p d).val = nxt m R left right mark d) ∧
      IsListing ends ∅ (ptOf lv rv) {d : Fin (2 * m) | mark (d.val / 2) ≠ 0} p := by
  refine (IsListing.exists_of_isCyclicSucc (ends := ends) (G := ∅) (pt := ptOf lv rv)
    (D := {d : Fin (2 * m) | mark (d.val / 2) ≠ 0}) (Set.toFinite _)
    (isCyclicSucc_nxt (left := left) (right := right) (mark := mark) hR) fun d d' => ?_).imp
    fun p hp => ⟨fun d => congrArg Fin.val (congrFun hp.1 d), hp.2⟩
  refine or_congr_right (and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [joins_empty_iff, vert_eq hleft hright, vert_eq hleft hright, Fin.val_inj]
  exact eq_comm

-- The tours: a permutation with the values of `ptr` whose cycles are the trees.
private theorem exists_listing (hR : 2 * m ≤ 2 ^ R) (hends : ∀ j, ends j = s(lv j, rv j))
    (hleft : ∀ j : Fin m, left j = lv j) (hright : ∀ j : Fin m, right j = rv j)
    (hmark : ∀ j : Fin m, mark j ≠ 0 ↔ j ∈ T)
    (forest : IsAcyclic ends T) :
    ∃ f : Perm (Fin (2 * m)), IsListing ends T (ptOf lv rv) {d | edgeOf d ∈ T} f ∧
      ∀ d : Fin (2 * m), (f d).val = ptr m R left right mark d := by
  obtain ⟨p, hp, hlist⟩ := exists_listing_nxt (ends := ends) (mark := mark) hR hleft hright
  have hD : {d : Fin (2 * m) | mark (d.val / 2) ≠ 0} = {d | edgeOf d ∈ T} :=
    Set.ext fun d => hmark (edgeOf d)
  rw [hD] at hlist
  refine ⟨p * cross (fun x => mark (x / 2)) (mark_pairSwap mark), ?_, fun d => ?_⟩
  · have hmul := hlist.mul (θ := cross (fun x => mark (x / 2)) (mark_pairSwap mark)) (T := T)
      (edge := edgeOf) (Set.toFinite _)
      (fun d hd => have hm := flag_ne_zero_of_cross_ne hd
        ⟨(hmark _).1 hm, (hmark _).1 hm, by rw [cross_of_ne hm]; exact ends_edgeOf hends d⟩)
      (fun d d' hd _ hedge => ?_)
      (fun e he => ?_) (by simpa only [Set.empty_union] using isAcyclic_iff.1 forest)
    · rwa [Set.empty_union] at hmul
    · exact (eq_or_eq_mate hedge).imp_right fun h =>
        h.trans (cross_of_ne (flag_ne_zero_of_cross_ne hd)).symm
    · obtain ⟨d, rfl, -⟩ := (exists_entry lv rv e).1
      have hst := (hmark _).2 he
      exact ⟨d, fun heq => pairSwapFin_ne d ((cross_of_ne hst).symm.trans heq), rfl⟩
  · rw [Perm.mul_apply, hp]
    unfold ptr
    by_cases h : mark (d.val / 2) = 0
    · rw [cross_of_eq h]
      unfold nxt
      simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    · rw [cross_of_ne h]
      change nxt m R left right mark (pairSwap d) = _
      simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, nxt_lt hR (pairSwap_lt_two_mul d.isLt)]

-- The two cases of a label.
private theorem label_cases (hR : 2 * m ≤ 2 ^ R) (hleft : ∀ j : Fin m, left j = lv j)
    (hright : ∀ j : Fin m, right j = rv j) (hmark : ∀ j : Fin m, mark j ≠ 0 ↔ j ∈ T)
    {f : Perm (Fin (2 * m))} (hlist : IsListing ends T (ptOf lv rv) {d | edgeOf d ∈ T} f)
    (hf : ∀ d : Fin (2 * m), (f d).val = ptr m R left right mark d) (v : Fin n) :
    (∀ d : Fin (2 * m), edgeOf d ∈ T → ptOf lv rv d = v →
        label m R left right mark v = (ptOf lv rv (CycleWindow.ahead f R d)).val) ∧
      ((∀ d : Fin (2 * m), edgeOf d ∈ T → ptOf lv rv d ≠ v) →
        label m R left right mark v = v) := by
  have hlead (d : Fin (2 * m)) : (CycleWindow.ahead f R d).val = lead m R left right mark d :=
    CycleWindow.val_ahead f hf R d
  rcases Nat.eq_zero_or_pos (2 * m) with hm0 | hpos
  · refine ⟨fun d => absurd d.isLt (by omega), fun _ => ?_⟩
    unfold label
    simp only [hm0, Nat.not_lt_zero, ↓reduceIte]
  have hsent := sentinel_min (p := fun x => mark (x / 2) ≠ 0 ∧ vert left right x = v)
    (g := lead m R left right mark) (m := row m R left right mark v)
    (Doubling.isLeast_rowMin _ hpos hR) fun x hx _ => by
      rw [← hlead ⟨x, hx⟩]
      exact Fin.isLt _
  constructor
  · intro d hd hpt
    obtain ⟨hlt, ⟨x₀, hx₀, ⟨hst₀, hv₀⟩, hm⟩, -⟩ := hsent.1
      ⟨d, d.isLt, (hmark _).2 hd, by rw [vert_eq hleft hright, hpt]⟩
    have hpt₀ : ptOf lv rv ⟨x₀, hx₀⟩ = v :=
      Fin.ext ((vert_eq hleft hright ⟨x₀, hx₀⟩).symm.trans hv₀)
    have hsame : f.SameCycle d ⟨x₀, hx₀⟩ :=
      (hlist.sameCycle_iff hd ((hmark (edgeOf ⟨x₀, hx₀⟩)).1 hst₀)).2 (by rw [hpt, hpt₀])
    have hper : minimalPeriod f d ≤ 2 ^ R :=
      minimalPeriod_le_card.trans (by rw [Fintype.card_fin]; exact hR)
    unfold label
    simp only [hlt, ↓reduceIte]
    rw [hm, ← hlead ⟨x₀, hx₀⟩, vert_eq hleft hright,
      CycleWindow.ahead_eq_of_sameCycle (f.injective.mem_periodicPts d) hper hsame]
  · intro hnone
    have hrow := hsent.2 fun ⟨x, hx, hst, hv⟩ => hnone ⟨x, hx⟩ ((hmark _).1 hst)
      (Fin.ext ((vert_eq hleft hright ⟨x, hx⟩).symm.trans hv))
    unfold label
    simp only [hrow, lt_irrefl, ↓reduceIte]

/-- **Labels of a forest.** If the marked edges form a forest, `label` is a flat labelling
of its trees: labels are their own labels, and two vertices have the same label exactly
when marked edges join them. -/
theorem label_spec (hR : 2 * m ≤ 2 ^ R) (hends : ∀ j, ends j = s(lv j, rv j))
    (hleft : ∀ j : Fin m, left j = lv j) (hright : ∀ j : Fin m, right j = rv j)
    (hmark : ∀ j : Fin m, mark j ≠ 0 ↔ j ∈ T)
    (forest : IsAcyclic ends T) :
    ∃ lab : Fin n → Fin n, (∀ v : Fin n, label m R left right mark v = lab v) ∧
      (∀ v, lab (lab v) = lab v) ∧ ∀ v v', lab v = lab v' ↔ Joins ends T v v' := by
  obtain ⟨f, hlist, hf⟩ := exists_listing hR hends hleft hright hmark forest
  have hcases := label_cases hR hleft hright hmark hlist hf
  have hlt (v : Fin n) : label m R left right mark v < n := by
    by_cases h : ∃ d : Fin (2 * m), edgeOf d ∈ T ∧ ptOf lv rv d = v
    · obtain ⟨d, hd, hpt⟩ := h
      rw [(hcases v).1 d hd hpt]
      exact Fin.isLt _
    · rw [(hcases v).2 fun d hd hpt => h ⟨d, hd, hpt⟩]
      exact v.isLt
  refine ⟨fun v => ⟨label m R left right mark v, hlt v⟩, fun v => rfl, ?_⟩
  refine hlist.label_spec (lead := CycleWindow.ahead f R)
    (label := fun v => ⟨label m R left right mark v, hlt v⟩)
    (fun d _ => CycleWindow.sameCycle_ahead f R d)
    (fun d _ d' hc => CycleWindow.ahead_eq_of_sameCycle (f.injective.mem_periodicPts d)
      (minimalPeriod_le_card.trans (by rw [Fintype.card_fin]; exact hR)) hc)
    (fun e he v hv => ?_) (fun d hd => Fin.ext ((hcases _).1 d hd rfl))
    fun v hv => Fin.ext ((hcases v).2 hv)
  rw [hends, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · obtain ⟨d, rfl, hpt⟩ := (exists_entry lv rv e).1
    exact ⟨d, he, hpt⟩
  · obtain ⟨d, rfl, hpt⟩ := (exists_entry lv rv e).2
    exact ⟨d, he, hpt⟩

end Cslib.PRAM.ComponentLabeling.ForestLabels
