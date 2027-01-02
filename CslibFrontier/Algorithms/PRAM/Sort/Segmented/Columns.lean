/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Blocks
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Probes

/-!
# Columns of the segmented sorter

Each tree height has the same number of physical rows. Columns hold the
geometry of the blocks, linked lists, and temporary results of a merge.
A field can be assigned at every height in one batch stage.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links
open Batch (fill Step Run effect_fill)

/-- The four words describing a sorted list at a row. -/
inductive Part
  /-- First key, copied throughout a block. -/
  | head
  /-- Remaining count, or zero for an inactive row. -/
  | rank
  /-- Previous key. -/
  | back
  /-- Next key. -/
  | link
  deriving DecidableEq

/-- One column per level for each field. -/
inductive Field
  /-- Positive key, independent of height. -/
  | key
  /-- First slot of the block. -/
  | anchor
  /-- First slot of the right child, at the anchor, or `D` if absent. -/
  | right
  /-- One if a right child. -/
  | side
  /-- Working list. -/
  | work (p : Part)
  /-- Sample transmitted to the next level. -/
  | sent (p : Part)
  /-- Each child cut is replaced by its starting point during refresh. -/
  | cut (b : Bool)
  /-- The received pivot cut, overwritten by the new key's cross cut. -/
  | cross
  deriving DecidableEq

/-- All the column names of a sorter of height `R`. -/
abbrev Column (R : ℕ) := Field × Fin (R + 1)

/-- An array indexed by level and physical slot. -/
abbrev Matrix := ℕ → ℕ → ℕ

/-- Contents of all the arrays. -/
abbrev Image := Field → Matrix

/-- The four columns of a family of lists. -/
abbrev Bank := Part → Matrix

/-- The names of all fields in storage order. -/
@[expose] def fields : List Field :=
  [.key, .anchor, .right, .side, .work .head, .work .rank, .work .back, .work .link,
   .sent .head, .sent .rank, .sent .back, .sent .link, .cut false, .cut true, .cross]

theorem nodup_fields : fields.Nodup := by decide

theorem mem_fields (a : Field) : a ∈ fields := by
  cases a <;> first | exact List.mem_of_elem_eq_true rfl
                    | rename_i p; cases p <;> exact List.mem_of_elem_eq_true rfl

variable {D R w h s i : ℕ}

/-- Address a level, truncating unused indices at the root. -/
@[expose] def col (a : Field) (h : ℕ) : Column R :=
  (a, ⟨min h R, Nat.lt_succ_of_le (min_le_right ..)⟩)

/-- View of the allocated columns. -/
@[expose] def view (S : Image) (a : Column R) : ℕ → ℕ := S a.1 a.2

theorem lookup (S : Image) (a : Field) (hh : h ≤ R) :
    view (R := R) S (col a h) = S a h := by
  simp only [view, col, min_eq_left hh]

/-- The right child representative is written once, at the parent anchor. -/
@[expose] def right (A : Layout D R) (h i : ℕ) : ℕ :=
  if 0 < h ∧ A.anchor h i = i then A.first (h - 1) ((A.node h i).child true) else D

theorem right_anchor (A : Layout D R) (hi : i < D) :
    right A (h + 1) (A.anchor (h + 1) i) =
      A.first h ((A.node (h + 1) i).child true) := by
  have eq := A.anchor_self (A.anchor_lt hi (h + 1))
  change A.anchor _ (A.anchor _ i) = _ at eq
  rw [right, ite_eq_left ⟨Nat.succ_pos _, eq⟩, A.node_anchor hi]
  rfl

/-- All four words of the sorted list. The head is independent of the key. -/
@[expose] def part (p : Part) (B : Finset ℕ) (x : ℕ) : ℕ :=
  match p with
  | .head => next B 0
  | .rank => count B x
  | .back => if x ∈ B then prev B x else 0
  | .link => if x ∈ B then next B x else 0

/-- The mathematical contents of a bank. -/
@[expose] def bank (A : Layout D R) (B : ℕ → Node → Finset ℕ) : Bank :=
  fun p h i => part p (B h (A.node h i)) (A.key i)

/-- Working list at a stage. -/
@[expose] def working (A : Layout D R) (s : ℕ) : Bank :=
  bank A fun h => A.work h s

/-- Sample list at a stage. -/
@[expose] def samples (A : Layout D R) (s : ℕ) : Bank :=
  bank A fun h => A.sent h s

/-- Assemble the geometry, both lists and the auxiliary arrays. -/
@[expose] def image (A : Layout D R) (U F : Bank) (cuts : Bool → Matrix)
    (cross : Matrix) : Image
  | .key => fun _ => A.key
  | .anchor => A.anchor
  | .right => right A
  | .side => fun h i => (A.side h i).toNat
  | .work p => U p
  | .sent p => F p
  | .cut b => cuts b
  | .cross => cross

/-- Three columns per height and the leaf anchors, all written in one barrier. -/
@[expose] def lanes (D R : ℕ) : ℕ := (3 * R + 4) * D

/-- A uniform assignment of up to three fields fits the physical lanes. -/
theorem lanes_cover {k : ℕ} (D R : ℕ) (hk : k ≤ 3) : (R + 1) * (D * k) ≤ lanes D R := by
  rw [Nat.mul_comm D, ← Nat.mul_assoc, lanes]
  exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left (R + 1) hk; omega)

/-- The most expensive row computes a starting cut through four predecessors. -/
abbrev mergeSteps : ℕ := 351

/-- Peak local words in a row expression, before computing the store address. -/
abbrev mergeRegs : ℕ := 3

/-- Compiled cost of a trace of simultaneous stores at the merge limits. -/
@[expose] def traceLimit (k L M : ℕ) : Usage :=
  ⟨k * (mergeSteps + 3), k * (1 + L * (mergeSteps + 2)), M + L * (mergeRegs + 1)⟩

/-- A step with common resource limits for all stages of a merge. -/
abbrev Stage (D R w : ℕ) (S : Image) (bs : List (Batch (Column R))) (T : Image)
    (limit : ℕ := lanes D R) :=
  Step (rows D) w limit mergeSteps mergeRegs (view S) bs (view T)

/-- Several such steps. -/
abbrev Trace (D R w : ℕ) (S : Image) (l : List (List (Batch (Column R)))) (T : Image) :=
  Run (rows D) w (lanes D R) mergeSteps mergeRegs (view S) l (view T)

/-- One row of a field assignment. -/
abbrev Computes (D R w : ℕ) (S : Image) (e : TableTerm (Column R)) (x : ℕ) :=
  e.Computes (rows D) w (view S) x

/-- A row computes its specified value within the stage limits. -/
@[expose] def Produces (D R w : ℕ) (S : Image) (e : TableTerm (Column R)) (x : ℕ) : Prop :=
  e.Produces (rows D) w mergeSteps mergeRegs (view S) x

/-- A row cleared to zero needs no hypothesis on the word width. -/
theorem produces_zero {ι : Type*} {len : ι → ℕ} {ρ : ι → ℕ → ℕ} {x : ℕ} (eq : x = 0) :
    TableTerm.Produces len w mergeSteps mergeRegs ρ (.lit 0) x := by
  subst x
  exact ⟨.lit (WordRAM.fits_zero w), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

variable {κ : Type*}

/-- Assign several fields from the same snapshot. -/
@[expose] def parallel (D R : ℕ) (ks : List κ) (a : κ → Field)
    (f : κ → ℕ → ℕ → TableTerm (Column R)) : List (Batch (Column R)) :=
  (ks ×ˢ List.finRange (R + 1)).map fun j => fill (a j.1, j.2) D (f j.1 j.2)

theorem parallel_spec {width : ℕ} {ks : List κ} {a : κ → Field}
    {S T : Image} {f : κ → ℕ → ℕ → TableTerm (Column R)}
    (W : Width D w) (inj : Function.Injective a) (nd : ks.Nodup) (size : ks.length ≤ width)
    (all : ∀ k, k ∈ ks) (frame : ∀ b, (∀ k, b ≠ a k) → T b = S b)
    (eval : ∀ k, ∀ h ≤ R, ∀ i < D, Produces D R w S (f k h i) (T (a k) h i)) :
    Stage D R w S (parallel D R ks a f) T ((R + 1) * (D * width)) := by
  refine Step.family (n := D) ?_ ?_ (fun _ _ => le_rfl) ?_ ?_
  · apply List.Nodup.map _ (nd.product (List.nodup_finRange _))
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    obtain ⟨he, hl⟩ := Prod.mk.inj he
    exact Prod.ext (inj he) hl
  · rw [List.length_product, List.length_finRange, Nat.mul_comm ks.length, Nat.mul_assoc,
      Nat.mul_comm ks.length]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
  · rintro ⟨k, h⟩ _
    exact effect_fill rfl (Nat.le_of_lt W.size)
      (eval k h (Nat.le_of_lt_succ h.isLt))
  · rintro ⟨b, h⟩ hb
    refine congrFun (frame b fun k eq => hb (k, h) ?_ ?_) _
    · exact List.mem_product.2 ⟨all k, List.mem_finRange _⟩
    · rw [eq]; rfl

/-- Assign all rows of one field. -/
def assign (D R : ℕ) (a : Field) (f : ℕ → ℕ → TableTerm (Column R)) : List (Batch (Column R)) :=
  parallel D R [()] (fun _ => a) (fun _ => f)

theorem assign_spec {a : Field} {S T : Image} {f : ℕ → ℕ → TableTerm (Column R)}
    (W : Width D w) (frame : ∀ b, b ≠ a → T b = S b)
    (eval : ∀ h ≤ R, ∀ i < D, Produces D R w S (f h i) (T a h i)) :
    Stage D R w S (assign D R a f) T :=
  (parallel_spec (width := 1) W (fun _ _ _ => rfl) (by decide) (by decide) (by rintro ⟨⟩; decide)
    (fun b ha => frame b (ha ())) (fun _ => eval)).mono (lanes_cover D R (by decide)) le_rfl le_rfl

/-- One scatter per height above zero. The leaf column remains untouched. -/
theorem scatter_levels {width : ℕ} {a : Field} {S T : Image} {make : ℕ → Batch (Column R)}
    (addr : ∀ k : Fin R, (make k).table = (a, k.succ))
    (count : ∀ k : Fin R, (make k).count ≤ D * width)
    (write : ∀ k : Fin R, Batch.Effect (rows D) w mergeSteps mergeRegs
      (view S) (make k) (T a (k + 1)))
    (frame : ∀ b, b ≠ a → T b = S b) (leaf : T a 0 = S a 0) :
    Stage D R w S ((List.finRange R).map fun k : Fin R => make k) T ((R + 1) * (D * width)) := by
  refine Step.family (indices := List.finRange R) (make := fun k => make k)
    (n := D * width) ?_ ?_ (fun i _ => count i) ?_ ?_
  · apply List.Nodup.map _ (List.nodup_finRange R)
    intro j k e
    simp only [addr, Prod.mk.injEq, Fin.succ_inj] at e
    exact e.2
  · rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · intro k _
    rw [addr]
    exact write k
  · rintro ⟨b, k⟩ notin
    by_cases he : b = a
    · subst b
      cases k using Fin.cases with
      | zero => exact leaf
      | succ i => exact (notin i (List.mem_finRange i) (addr i)).elim
    exact congrFun (frame b he) _

/-- Assign all four columns of a linked list. -/
@[expose] def listStage (D R : ℕ) (a : Part → Field)
    (f : Part → ℕ → ℕ → TableTerm (Column R)) : List (Batch (Column R)) :=
  parallel D R [.head, .rank, .back, .link] a f

theorem listStage_spec {a : Part → Field} {S T : Image}
    {f : Part → ℕ → ℕ → TableTerm (Column R)}
    (W : Width D w) (inj : Function.Injective a)
    (frame : ∀ b, (∀ k, b ≠ a k) → T b = S b)
    (eval : ∀ k, ∀ h ≤ R, ∀ i < D, Produces D R w S (f k h i) (T (a k) h i)) :
    Stage D R w S (listStage D R a f) T ((R + 1) * (D * 4)) :=
  parallel_spec (width := 4) W inj (by decide) (by decide)
    (by intro k; cases k <;> decide) frame eval

/-- Assign two columns, one for each child. -/
def both (D R : ℕ) (a : Bool → Field)
    (f : Bool → ℕ → ℕ → TableTerm (Column R)) : List (Batch (Column R)) :=
  parallel D R [false, true] a f

theorem both_spec {a : Bool → Field} {S T : Image}
    {f : Bool → ℕ → ℕ → TableTerm (Column R)}
    (W : Width D w) (inj : Function.Injective a)
    (frame : ∀ b, (∀ k, b ≠ a k) → T b = S b)
    (eval : ∀ k, ∀ h ≤ R, ∀ i < D, Produces D R w S (f k h i) (T (a k) h i)) :
    Stage D R w S (both D R a f) T :=
  (parallel_spec (width := 2) W inj (by decide) (by decide)
    (by intro k; cases k <;> decide) frame eval).mono (lanes_cover D R (by decide)) le_rfl le_rfl

/-- A direct lookup at a literal slot. -/
@[expose] def val (a : Field) (h i : ℕ) : TableTerm (Column R) :=
  .get (col a h) (.lit i)

theorem val_eval (W : Width D w) (S : Image) (a : Field) (hh : h ≤ R) (hi : i < D) :
    Computes D R w S (val a h i) (S a h i) := by
  rw [← lookup S a hh]
  exact (TableTerm.Computes.lit (W.index hi)).get hi

theorem get_eval {S : Image} {e : TableTerm (Column R)} (a : Field)
    (hh : h ≤ R) (he : Computes D R w S e i) (hi : i < D) :
    Computes D R w S (.get (col a h) e) (S a h i) := by
  rw [← lookup S a hh]
  exact he.get hi

/-- Correspondence between a table bank and its mathematical lists. -/
@[expose] def Stores (S : Image) (a : Part → Field) (A : Layout D R)
    (B : ℕ → Node → Finset ℕ) : Prop :=
  ∀ p, S (a p) = bank A B p

namespace Stores

variable {S : Image} {a : Part → Field} {A : Layout D R} {B : ℕ → Node → Finset ℕ}
  {n : Node} (store : Stores S a A B) (hn : n.Fits R h) (sub : B h n ⊆ A.all h n)

include store hn sub

private theorem reads (p : Part) :
    Reads D (view S) (col (a p) h : Column R) (B h n) (part p (B h n)) := by
  intro x hx
  obtain ⟨_, he, eq⟩ := A.key_of_mem hn (sub hx)
  rw [lookup S _ hn.height, store p, bank, he, eq]

theorem link : Reads D (view S) (col (a .link) h : Column R) (B h n) (next (B h n)) := by
  intro x hx
  rw [store.reads hn sub _ x hx, part, ite_eq_left hx]

theorem back : Reads D (view S) (col (a .back) h : Column R) (B h n) (prev (B h n)) := by
  intro x hx
  rw [store.reads hn sub _ x hx, part, ite_eq_left hx]

theorem rank : Reads D (view S) (col (a .rank) h : Column R) (B h n) (remaining (B h n)) := by
  intro x hx
  rw [store.reads hn sub _ x hx, part, count, ite_eq_left hx]

end Stores

variable {A : Layout D R} {S : Image}

/-- Read one of the four fields of a list. -/
theorem Stores.val {a : Part → Field} {B : ℕ → Node → Finset ℕ}
    (store : Stores S a A B) (W : Width D w) (hh : h ≤ R) (hi : i < D) (p : Part) :
    Computes D R w S (val (a p) h i) (part p (B h (A.node h i)) (A.key i)) :=
  (val_eval W S _ hh hi).congr (by
    rw [store p]
    rfl)

theorem Width.count_fit {n : Node} {B : Finset ℕ} (W : Width D w) (hn : n.Fits R h)
    (sub : B ⊆ A.all h n) (x : ℕ) : WordRAM.Fits w (count B x) := by
  apply W.size.of_le
  have card := (Finset.card_le_card sub).trans (A.card_le hn)
  unfold count remaining
  split <;> omega

end Cslib.PRAM.Segmented
