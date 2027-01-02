/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ForestLabels
public import CslibFrontier.Algorithms.PRAM.Sort.ColeSuccessors

/-!
# Circular adjacency lists from a stable sort

Place one slot for every vertex before the slots for edge entries. A marked entry has
its vertex as key. All unmarked entries share a key outside the vertex range. Thus each
vertex slot starts a run followed by just its marked entries, in increasing entry order.
One array of links to the next equal key gives both the next larger entry and the first
entry for wrapping around at the end of a run. An isolated vertex has an empty run after
its own slot.

## Main results

* `nxt_eq_of_links` computes the cyclic successor from the link array.
* `label_eq_of_links` reads a label from the tour leader at the first entry of a run.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ForestLabels

open Cslib.FunctionalGraph
open Cslib.ForMathlib.Equiv.Perm.CycleOrder (sentinel_min succOfMinima)

variable {n m R : ℕ} {left right mark links : ℕ → ℕ}

/-- Key of a vertex slot or an entry slot. The first `n` slots are the vertices. -/
@[expose] def slotKey (n : ℕ) (left right mark : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n then i else if mark ((i - n) / 2) ≠ 0 then vert left right (i - n) else n

/-- The array of links to the next slot with the same key. The end marker is `n + 2 * m`. -/
@[expose] def Links (n m : ℕ) (left right mark links : ℕ → ℕ) : Prop :=
  ∀ i : Fin (n + 2 * m), links i = Cole.nextSlot (fun x => slotKey n left right mark x) i

private theorem Links.after (h : Links n m left right mark links) {i v : ℕ}
    (hi : i < n + 2 * m) (hv : v < n) (hk : slotKey n left right mark i = v) :
    (links i - n < 2 * m → i < n + (links i - n) ∧
      mark ((links i - n) / 2) ≠ 0 ∧ vert left right (links i - n) = v) ∧
    ∀ x < 2 * m, i < n + x → mark (x / 2) ≠ 0 → vert left right x = v → links i - n ≤ x := by
  let key (j : Fin (n + 2 * m)) := slotKey n left right mark j
  have he : links i = Cole.nextSlot key ⟨i, hi⟩ := h ⟨i, hi⟩
  constructor
  · intro hlt
    rcases Cole.nextSlot_cases key ⟨i, hi⟩ with hlast | ⟨j, hj, lt, eq⟩
    · have := he.trans hlast
      omega
    have eq' : slotKey n left right mark (links i) = v := by
      rw [he.trans hj]
      exact eq.trans hk
    have lt' : i < links i := (show i < j.val from lt).trans_eq (he.trans hj).symm
    unfold slotKey at eq'
    split at eq'
    · rw [slotKey, ite_eq_left (by omega : i < n)] at hk
      omega
    split at eq'
    · exact ⟨by omega, ‹_ ≠ 0›, eq'⟩
    · omega
  · intro x hx hix hm heq
    have hy : n + x < n + 2 * m := by omega
    have ha : key ⟨i, hi⟩ = key ⟨n + x, hy⟩ := by
      change slotKey n left right mark i = slotKey n left right mark (n + x)
      rw [hk, slotKey, ite_eq_right (by omega : ¬n + x < n), Nat.add_sub_cancel_left,
        ite_eq_left hm, heq]
    have : links i ≤ n + x := he.trans_le (Cole.nextSlot_le hix ha)
    omega

private theorem Links.rowMin (h : Links n m left right mark links) (hpos : 0 < 2 * m)
    (hR : 2 * m ≤ 2 ^ R) {i v : ℕ} (hi : i < n + 2 * m) (hv : v < n)
    (hk : slotKey n left right mark i = v) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ i < n + x ∧ mark (x / 2) ≠ 0 ∧ vert left right x = v) :
    Doubling.rowMin (2 * m) (fun x => if p x then x else 2 * m) R = links i - n := by
  obtain ⟨hit, least⟩ := h.after hi hv hk
  have hmin := sentinel_min (p := p) (g := id) (Doubling.isLeast_rowMin
    (fun x => if p x then x else 2 * m) hpos hR) (fun x hx _ => hx)
  by_cases hex : ∃ x ∈ Set.Iio (2 * m), p x
  · obtain ⟨_, ⟨x, hx, hpx, he⟩, le⟩ := hmin.1 hex
    obtain ⟨hlt, hm, heq⟩ := (hp x).1 hpx
    have hl := least x hx hlt hm heq
    exact le_antisymm (le _ (hl.trans_lt hx) ((hp _).2 (hit (hl.trans_lt hx)))) (he.symm ▸ hl)
  · have hlo : 2 * m ≤ links i - n := le_of_not_gt fun lt =>
      hex ⟨_, lt, (hp _).2 (hit lt)⟩
    have hhi : links i ≤ n + 2 * m := by
      rw [show links i = _ from h ⟨i, hi⟩]
      rcases Cole.nextSlot_cases (fun x : Fin (n + 2 * m) => slotKey n left right mark x)
        ⟨i, hi⟩ with he | ⟨y, he, -⟩
      exacts [he.le, he.trans_le y.isLt.le]
    exact (hmin.2 hex).trans (by omega)

private theorem Links.first (h : Links n m left right mark links)
    (hpos : 0 < 2 * m) (hR : 2 * m ≤ 2 ^ R) {v : ℕ} (hv : v < n) :
    firstEntry m R left right mark v = links v - n := by
  refine h.rowMin hpos hR (by omega) hv (ite_eq_left hv) _ (fun x => ?_)
  exact (and_iff_right (by omega : v < n + x)).symm

/-- A marked entry takes its next link, wrapping to the vertex's link at the end of
a run. Unmarked entries are fixed. -/
theorem nxt_eq_of_links (h : Links n m left right mark links) (hR : 2 * m ≤ 2 ^ R)
    {d : ℕ} (hd : d < 2 * m) (hv : mark (d / 2) ≠ 0 → vert left right d < n) :
    nxt m R left right mark d =
      if mark (d / 2) ≠ 0 then
        if links (n + d) - n < 2 * m then links (n + d) - n else links (vert left right d) - n
      else d := by
  unfold nxt succOfMinima
  split
  · rename_i hm
    specialize hv hm
    have hpos := Nat.zero_lt_of_lt hd
    have hu : up m R left right mark d = links (n + d) - n := by
      refine h.rowMin hpos hR (by omega) hv ?_ _ (fun x => ?_)
      · rw [slotKey, ite_eq_right (by omega : ¬n + d < n), Nat.add_sub_cancel_left,
          ite_eq_left hm]
      · exact and_congr_left' Nat.add_lt_add_iff_left.symm
    rw [hu, Function.comp_apply, h.first hpos hR hv]
  · rfl

/-- A single link at the vertex finds a marked entry for reading the tour leader. -/
theorem label_eq_of_links (h : Links n m left right mark links) (hR : 2 * m ≤ 2 ^ R)
    {chosen : ℕ → ℕ} (v : Fin n) :
    label m R left right mark chosen v =
      if links v - n < 2 * m then
        vert left right (lead m R left right mark chosen (links v - n))
      else v := by
  unfold label
  rcases Nat.eq_zero_or_pos (2 * m) with he | hp
  · simp only [he, Nat.not_lt_zero, ↓reduceIte]
  rw [h.first hp hR v.isLt]

end Cslib.PRAM.ComponentLabeling.ForestLabels
