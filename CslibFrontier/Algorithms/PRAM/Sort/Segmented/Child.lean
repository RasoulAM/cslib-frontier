/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Columns

/-!
# Following links in either child

The first slot of the parent is the first slot of its left child. The right
child can be empty, in which case its first key is zero. Every slot in a
block can follow links in either child, including from the virtual pivot.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R h s w i x : ℕ} {A : Layout D R} {S : Image}

/-- Geometry is constant through all the merge stages. -/
structure Fixed (S : Image) (A : Layout D R) : Prop where
  /-- Sortable keys. -/
  key : S .key = fun _ => A.key
  /-- Block representatives. -/
  anchor : S .anchor = A.anchor
  /-- The right child representative, if any. -/
  right : S .right = Segmented.right A
  /-- Side within the parent block. -/
  side : S .side = fun h i => (A.side h i).toNat

theorem fixed_image (A : Layout D R) (U F : Bank) (C : Bool → Matrix)
    (cross : Matrix) :
    Fixed (image A U F C cross) A := ⟨rfl, rfl, rfl, rfl⟩

/-- Branch on the slot's own side. -/
@[expose] def bySide (h i : ℕ) (f : Bool → TableTerm (Column R)) : TableTerm (Column R) :=
  .ite (val .side h i) (f true) (f false)

theorem bySide_eval {f : Bool → TableTerm (Column R)}
    (W : Width D w) (G : Fixed S A) (hh : h ≤ R) (hi : i < D)
    (eval : Computes D R w S (f (A.side h i)) x) :
    Computes D R w S (bySide h i f) x := by
  have e := val_eval W S .side hh hi
  simp only [G.side] at e
  cases hb : A.side h i
  · rw [hb] at eval e
    exact e.no rfl eval
  · rw [hb] at eval e
    exact e.yes Nat.one_ne_zero eval

/-- Head of the chosen sample at height `h` for a slot of the parent. -/
@[expose] def childHead (D h i : ℕ) (b : Bool) : TableTerm (Column R) :=
  let l := val .anchor (h + 1) i
  let r := TableTerm.get (col .right (h + 1)) l
  if b then .ite (.lt r (.lit D)) (.get (col (.sent .head) h) r) (.lit 0)
  else .get (col (.sent .head) h) l

/-- The sample at one of the children of the block containing `i`. -/
@[expose] def child (A : Layout D R) (h s i : ℕ) (b : Bool) : Finset ℕ :=
  A.sent h s ((A.node (h + 1) i).child b)

theorem childHead_eval (W : Width D w) (G : Fixed S A)
    (F : Stores S .sent A fun h => A.sent h s) (hh : h < R) (hi : i < D) (b : Bool) :
    Computes D R w S (childHead D h i b) (next (child A h s i b) 0) := by
  have l := val_eval W S .anchor hh hi
  rw [G.anchor] at l
  have hl := A.anchor_lt hi (h + 1)
  cases b
  · have st := get_eval (.sent .head) hh.le l hl
    have eq : A.node h (A.anchor (h + 1) i) = (A.node (h + 1) i).child false := by
      have eq : A.anchor (h + 1) i = A.first h ((A.node (h + 1) i).child false) := by
        rw [Layout.anchor, Layout.first, Layout.first, Node.start_left]
        rfl
      rw [eq] at hl ⊢
      exact A.node_first hl
    rw [F .head, bank, eq] at st
    exact st
  · have right := get_eval .right hh l hl
    rw [G.right, right_anchor A hi] at right
    let n := (A.node (h + 1) i).child true
    have test := right.lt (.lit W.size)
    by_cases hr : A.first h n < D
    · have st := get_eval (.sent .head) hh.le right hr
      rw [F .head, bank, A.node_first hr] at st
      exact test.yes (by rw [ite_eq_left hr]; decide) st
    · have no : next (child A h s i true) 0 = 0 := by
        by_contra bad
        exact hr (A.first_lt_of_mem ((A.node_fits hi hh).child true)
          (A.sent_all _ _ _ (next_mem bad).1))
      rw [no]
      exact test.no (ite_eq_right hr) (.lit (WordRAM.fits_zero w))

/-- A successor read also valid at the virtual pivot. -/
@[expose] def childNext (D h i : ℕ) (b : Bool) (p : TableTerm (Column R)) :
    TableTerm (Column R) :=
  Probe.start D (col (.sent .link) h) p (childHead D h i b)

variable {p : TableTerm (Column R)} {b : Bool}

theorem child_link (F : Stores S .sent A fun h => A.sent h s) (hh : h < R)
    (hi : i < D) (b : Bool) : Reads D (view S) (col (.sent .link) h : Column R)
      (child A h s i b) (next (child A h s i b)) :=
  F.link ((A.node_fits hi hh).child b) (A.sent_all ..)

theorem childNext_eval (W : Width D w) (G : Fixed S A)
    (F : Stores S .sent A fun h => A.sent h s) (hh : h < R) (hi : i < D)
    (hp : Computes D R w S p x) (hx : x ≠ 0 → x ∈ child A h s i b) :
    Computes D R w S (childNext D h i b p) (next (child A h s i b) x) :=
  Probe.start_eval W (Nat.zero_lt_of_lt hi) (child_link F hh hi b) hp hx
    (childHead_eval W G F hh hi b)

/-- Walk in one of the samples to look for a cut at this key. -/
@[expose] def walkChild (D h i : ℕ) (b : Bool) (k : ℕ) (p : TableTerm (Column R)) :
    TableTerm (Column R) :=
  Probe.advance D (col (.sent .link) h) (val .key h i) k p (childNext D h i b p)

theorem walkChild_eval (W : Width D w) (G : Fixed S A)
    (F : Stores S .sent A fun h => A.sent h s) (hh : h < R) (hi : i < D)
    (hp : Computes D R w S p x) (hx : x ≠ 0 → x ∈ child A h s i b) (k : ℕ) :
    Computes D R w S (walkChild D h i b k p) (walk (next (child A h s i b)) (A.key i) k x) :=
  Probe.advance_eval W (Nat.zero_lt_of_lt hi) (child_link F hh hi b)
    ((val_eval W S .key hh.le hi).congr (by rw [G.key])) hp
    (childNext_eval W G F hh hi hp hx) k

end Cslib.PRAM.Segmented
