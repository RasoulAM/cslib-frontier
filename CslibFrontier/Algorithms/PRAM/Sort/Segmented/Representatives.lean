/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Geometry

/-!
# Right child representatives

The first slot of every nonempty right child writes its address at the
first slot of its parent. The address word of a missing child retains
the sentinel placed there by initialization.
-/

public section

namespace Cslib.PRAM.Segmented.Geometry

open Algorithms.Cole.Segmented

variable {D R w h i : ℕ} {A : Layout D R} {S : Image}

/-- Right child addresses at height `h + 1`. -/
private def send (D R h : ℕ) : Batch (Column R) :=
  ⟨col .right (h + 1), D, fun i =>
    ⟨.ite (val .side h i) (.eq (val .anchor h i) (.lit i)) (.lit 0),
      val .anchor (h + 1) i, .lit i⟩⟩

/-- All nonleaf levels simultaneously. -/
def sendAll (D R : ℕ) : List (Batch (Column R)) :=
  (List.finRange R).map fun h : Fin R => send D R h

private theorem anchors (A : Layout D R) (S : Image) :
    prepared S A R .anchor = A.anchor := by
  funext h
  simp only [prepared]
  exact ite_eq_right (fun e => e.1.not_ge e.2)

private theorem enabled (W : Width D w) (A : Layout D R) (S : Image) (hh : h < R)
    (i : Fin D) :
    ((send D R h).job i).test.Safe (rows D) w (view (prepared S A R)) ∧
    ((send D R h).Active (view (prepared S A R)) i ↔ A.RightSlot h i) := by
  have test := val_eval W (prepared S A R) .side hh.le i.isLt
  have left := val_eval W (prepared S A R) .anchor hh.le i.isLt
  rw [anchors] at left
  have eq := left.eq (.lit (W.index i.isLt)) W.one
  let e := ((send D R h).job i).test
  have E : Computes D R w (prepared S A R) e (if A.side h i then
      if A.anchor h i = i then 1 else 0 else 0) := by
    simp only [prepared] at test
    cases hb : A.side h i
    · rw [hb] at test
      exact test.no rfl (.lit (WordRAM.fits_zero w))
    · rw [hb] at test
      exact test.yes Nat.one_ne_zero eq
  refine ⟨E.1, ?_⟩
  change e.den (view (prepared S A R)) ≠ 0 ↔ _
  rw [E.2, Layout.RightSlot]
  split_ifs <;> simp_all

private theorem index (W : Width D w) (A : Layout D R) (S : Image) (hh : h < R)
    (i : Fin D) :
    Computes D R w (prepared S A R) ((send D R h).job i).index (A.anchor (h + 1) i) :=
  (val_eval W _ .anchor hh i.isLt).congr (by rw [anchors])

private theorem right_eq (A : Layout D R)
    (miss : ∀ j < D, A.RightSlot h j → A.anchor (h + 1) j ≠ i) :
    right A (h + 1) i = D := by
  rw [right]
  split
  · rename_i he
    let n := (A.node (h + 1) i).child true
    have out : D ≤ A.first h n := by
      by_contra! live
      obtain ⟨j, hj, hs, eq⟩ := A.right_exists he.2 live
      exact miss j hj hs eq
    exact A.absent _ _ out _ le_rfl
  · rfl

private theorem effect (W : Width D w) (A : Layout D R) (S : Image) (hh : h < R) :
    Batch.Effect (rows D) w mergeSteps mergeRegs
      (view (prepared S A R)) (send D R h) (right A (h + 1)) := by
  constructor
  · exact fun i _ => (enabled W A S hh i).1
  · intro i _
    have e := index W A S hh i
    have bound := A.anchor_lt i.isLt (h + 1)
    exact ⟨e.1, e.2.symm ▸ bound, W.index i.isLt⟩
  · exact fun _ => ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
      Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · intro i j hi hj eq
    have he := (index W A S hh i).2.symm.trans (eq.trans (index W A S hh j).2)
    exact Fin.ext (((enabled W A S hh i).2.1 hi).unique
      ((enabled W A S hh j).2.1 hj) he)
  · intro i hi
    rw [(index W A S hh i).2, right_anchor A i.isLt]
    have hs := (enabled W A S hh i).2.1 hi
    exact (ite_eq_left hs.1).symm.trans ((A.anchor_step h i).symm.trans hs.2)
  · intro i _ miss
    refine (right_eq A ?_).trans rfl
    intro j hj hs eq
    exact miss ⟨j, hj⟩ ((enabled W A S hh _).2.2 hs) ((index W A S hh _).2.trans eq)

theorem sendAll_spec (W : Width D w) (A : Layout D R) (S : Image) :
    let P := prepared S A R
    Stage D R w P (sendAll D R)
      (image A (fun p => P (.work p)) (fun p => P (.sent p)) (fun b => P (.cut b))
        (P .cross)) := by
  dsimp only
  apply Batch.Step.mono _ (lanes_cover D R (show 1 ≤ 3 by decide)) le_rfl le_rfl
  refine scatter_levels (width := 1) (a := .right) (make := send D R) ?_ ?_
    (fun k => effect W A S k.isLt) ?_ rfl
  · intro k
    simp [send, col, Fin.ext_iff]
  · intro k
    change D ≤ D * 1
    omega
  · intro a ha
    cases a <;> first | rfl | contradiction | exact (anchors A S).symm

end Cslib.PRAM.Segmented.Geometry
