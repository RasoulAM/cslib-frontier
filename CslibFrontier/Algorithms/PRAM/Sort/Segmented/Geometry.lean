/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Anchors
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Columns

/-!
# Constructing the geometry of a segmented sort

The key, position and backward link are supplied in three leaf columns.
The working bank can be reused as scratch until the first merge. One
initial barrier copies keys and extracts all position bits. Each doubling
barrier then writes one new level of anchors and doubles the link.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole.Segmented
open WordRAM (Fits)

variable {D R w h k i : ℕ} {A : Layout D R} {S : Image}

/-- Input convention for the sort. These are the only three arrays read before
assignment. Pointers from initial positions need only stay in range. -/
structure Source (S : Image) (A : Layout D R) : Prop where
  /-- Physical keys. -/
  key : ∀ i < D, S .key 0 i = A.key i
  /-- Positions within each logical segment. -/
  pos : ∀ i < D, S (.work .rank) 0 i = A.pos i
  /-- The link used by the doubling pass. -/
  backward : A.Backward (S (.work .link) 0)

namespace Geometry

/-- Bit `h` of the position determines the side at height `h`. -/
private def bit (h i : ℕ) : TableTerm (Column R) :=
  .bin .mod (.bin .div (val (.work .rank) 0 i) (.lit (2 ^ h))) (.lit 2)

/-- Only the leaf anchor is read before the first jump. -/
private def initial (R : ℕ) : List (Column R) :=
  (.anchor, 0) :: ([.key, .side, .right] ×ˢ List.finRange (R + 1))

private def beginTerm (D : ℕ) (a : Column R) (i : ℕ) : TableTerm (Column R) :=
  match a.1 with
  | .key => val .key 0 i
  | .side => bit a.2 i
  | .anchor => .lit i
  | _ => .lit D

/-- Copy keys, extract bits, seed leaf anchors and clear right addresses. -/
def start (D R : ℕ) : List (Batch (Column R)) :=
  Batch.many D (initial R) (beginTerm D)

/-- The scratch snapshot after `k` jumps. Levels past the root are never read. -/
@[expose] def prepared (S : Image) (A : Layout D R) (k : ℕ) : Image
  | .key => fun _ => A.key
  | .anchor => fun h => if k < h ∧ h ≤ R then S .anchor h else A.anchor h
  | .right => fun _ _ => D
  | .side => fun h i => (A.side h i).toNat
  | .work .link => fun h => if h = 0 then (S (.work .link) 0)^[2 ^ k] else S (.work .link) h
  | a => S a

private theorem bit_eval (W : Width D w) (pow : Fits w (2 ^ R)) (H : Source S A)
    (hh : h ≤ R) (hi : i < D) : Computes D R w S (bit h i) (A.side h i).toNat := by
  have e := (val_eval W S (.work .rank) (Nat.zero_le R) hi).congr (H.pos i hi)
  have hp := pow.of_le (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  have hd := pow.of_le ((Nat.div_le_self _ (2 ^ h)).trans (A.bound i hi).le)
  have q := e.bin (op := .div) (.lit hp) hd
  have two := W.four.of_le (show 2 ≤ 4 by decide)
  refine (q.bin (op := .mod) (.lit two) (two.of_le (Nat.mod_lt _ (by decide)).le)).congr ?_
  unfold Layout.side
  change A.pos i / 2 ^ h % 2 = _
  by_cases e : A.pos i / 2 ^ h % 2 = 1 <;> simp [e]
  omega

theorem begin_spec (W : Width D w) (pow : Fits w (2 ^ R)) (H : Source S A) :
    Stage D R w S (start D R) (prepared S A 0) := by
  refine Batch.many_spec ?_ (fun _ _ => rfl) W.size.le ?_ ?_ ?_
  · rw [initial, List.nodup_cons]
    exact ⟨by simp, List.Nodup.product (by simp) (List.nodup_finRange _)⟩
  · simp only [initial, List.length_cons, List.length_product, List.length_finRange,
      List.length_nil, lanes]
    exact Nat.mul_le_mul_right _ (by omega)
  · rintro ⟨a, h⟩ ha
    have hh := Nat.le_of_lt_succ h.isLt
    simp only [initial, List.mem_cons, List.mem_product, List.mem_finRange,
      Prod.mk.injEq, and_true, List.not_mem_nil, or_false, not_or] at ha
    cases a <;> try rfl
    · exact (ha.2.1 rfl).elim
    · have ne : 0 < h.val := Nat.pos_of_ne_zero (fun eq => ha.1 ⟨rfl, Fin.ext eq⟩)
      simp [view, prepared, ne, hh]
    · exact (ha.2.2.2 rfl).elim
    · exact (ha.2.2.1 rfl).elim
    · rename_i p
      cases p <;> try rfl
      by_cases eq : h = 0 <;> simp [view, prepared, eq]
  · rintro ⟨a, h⟩ ha i hi
    have hh := Nat.le_of_lt_succ h.isLt
    simp only [initial, List.mem_cons, List.mem_product, List.mem_finRange,
      Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at ha
    rcases ha with ⟨rfl, rfl⟩ | rfl | rfl | rfl <;>
      refine ⟨?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    · simpa [view, prepared, A.anchor_zero hi, beginTerm] using
        (TableTerm.Computes.lit (len := rows D) (ρ := view (R := R) S) (W.index hi))
    · exact (val_eval W S .key (Nat.zero_le R) hi).congr (H.key i hi)
    · exact bit_eval W pow H hh hi
    · exact .lit W.size

/-- Move back one block exactly at right children. -/
private def move (k i : ℕ) : TableTerm (Column R) :=
  let e := val .anchor k i
  .ite (val .side k i) (.get (col (.work .link) 0) e) e

/-- Double the common backward link. -/
private def twice (i : ℕ) : TableTerm (Column R) :=
  .get (col (.work .link) 0) (val (.work .link) 0 i)

/-- One barrier of the pass. -/
def jump (D R k : ℕ) : List (Batch (Column R)) :=
  [Batch.fill (col .anchor (k + 1)) D (move k), Batch.fill (col (.work .link) 0) D twice]

private theorem move_eval (W : Width D w) (H : Source S A) (hk : k < R) (hi : i < D) :
    Computes D R w (prepared S A k) (move k i) (A.anchor (k + 1) i) := by
  have p := val_eval W (prepared S A k) .anchor hk.le hi
  have t := val_eval W (prepared S A k) .side hk.le hi
  simp only [prepared, lt_self_iff_false, false_and, ↓reduceIte] at p t
  rw [H.backward.anchor_next hi]
  cases hb : A.side k i
  · rw [hb] at t
    exact t.no rfl p
  · rw [hb] at t
    have e := get_eval (.work .link) (Nat.zero_le R) p (A.anchor_lt hi _)
    exact t.yes Nat.one_ne_zero e

private theorem twice_eval (W : Width D w) (H : Source S A) (hi : i < D) (k : ℕ) :
    Computes D R w (prepared S A k) (twice i) (prepared S A (k + 1) (.work .link) 0 i) := by
  have p := val_eval W (prepared S A k) (.work .link) (Nat.zero_le R) hi
  have e := get_eval (.work .link) (Nat.zero_le R) p (H.backward.iterate_lt hi (2 ^ k))
  exact e.congr (by simp only [prepared, ↓reduceIte, pow_succ, Nat.mul_two,
    Function.iterate_add_apply])

private theorem stable (S : Image) (A : Layout D R) (hk : k < R) (a : Column R)
    (ha : a ≠ col .anchor (k + 1)) (hb : a ≠ col (.work .link) 0) :
    view (prepared S A (k + 1)) a = view (prepared S A k) a := by
  obtain ⟨a, h⟩ := a
  have hh : h.val ≤ R := Nat.le_of_lt_succ h.isLt
  cases a <;> try rfl
  · have ne : h.val ≠ k + 1 := fun he =>
      ha (Prod.ext rfl (Fin.ext (he.trans (min_eq_left hk).symm)))
    simp only [view, prepared, hh, and_true]
    split_ifs <;> first | rfl | omega
  · rename_i p
    cases p <;> try rfl
    have ne : h.val ≠ 0 := by
      intro he
      exact hb (Prod.ext rfl (Fin.ext (by simp [col, he])))
    simp only [view, prepared, ne, ↓reduceIte]

theorem jump_spec (W : Width D w) (H : Source S A) (hk : k < R) :
    Stage D R w (prepared S A k) (jump D R k) (prepared S A (k + 1)) := by
  refine Batch.pair (by simp [col]) rfl rfl W.size.le ?_
    (stable S A hk) ?_ ?_
  · unfold lanes
    rw [Nat.add_mul]
    omega
  · intro i hi
    refine ⟨?_, by simp [move, mergeSteps, TableTerm.steps, val],
      by simp [move, mergeRegs, TableTerm.registers, val]⟩
    rw [lookup _ _ hk]
    simpa only [prepared, lt_self_iff_false, false_and, ↓reduceIte] using move_eval W H hk hi
  · intro i hi
    exact ⟨twice_eval W H hi k, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

end Geometry

end Cslib.PRAM.Segmented
