/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Retention
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Columns
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Sort

/-!
# Workspace of a short-list phase

Every phase uses scalar columns with four input fields. A full phase also
allocates one segmented sorter and uses it twice. A reporting leaf has
zero sorter levels, regardless of its number of doubling rounds.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Algorithms.Cole.Segmented FunctionalGraph.Doubling
open WordRAM (Fits)
open PRAM.Segmented (mergeSteps mergeRegs rows lanes)

/-- Scalar columns, each with two entries per edge slot. The incoming flags
use just the first half of their column. -/
inductive Cell
  /-- Stored entries. -/
  | pres
  /-- Input cyclic successors. -/
  | succ
  /-- Stored thresholds. -/
  | thr
  /-- New edge reports. -/
  | inI
  /-- Successors after swapping pointers of full edges. -/
  | ptr
  /-- Minimum in the successor window. -/
  | lead
  /-- The window covers the cycle. -/
  | short
  /-- No flagged entry has a missing mate. -/
  | whole
  /-- Short and whole. -/
  | kept
  /-- Segment name. -/
  | group
  /-- Position within the segment. -/
  | pos
  /-- Opposite leader class. -/
  | bucket
  /-- Redundancy flag. -/
  | drop
  /-- Number of earlier entries in the second sort. -/
  | index
  /-- First physical slot of the second sort. -/
  | first
  /-- Next packed key of the second sort. -/
  | after
  /-- Combined threshold. -/
  | boundary
  /-- Output membership. -/
  | keep
  /-- Output cyclic successors. -/
  | successor
  /-- Output thresholds. -/
  | limit
  /-- Shared pointer workspace for all window folds. -/
  | jump
  deriving DecidableEq

/-- All scalar columns in storage order. -/
private def cells : List Cell :=
  [.pres, .succ, .thr, .inI, .ptr, .lead, .short, .whole, .kept, .group, .pos, .bucket,
    .drop, .index, .first, .after, .boundary, .keep, .successor, .limit, .jump]

/-- A scalar column or a sorter field at one of `K` allocated levels.
The sorter of depth `R` has `R + 1` levels. A reporting leaf has none. -/
abbrev Name (K : ℕ) := Cell ⊕ (PRAM.Segmented.Field × Fin K)

/-- Storage order, omitting the sorter completely on a leaf. -/
def names : (K : ℕ) → List (Name K)
  | 0 => cells.map Sum.inl
  | R + 1 => cells.map Sum.inl ++ (PRAM.Segmented.names R).map Sum.inr

variable {R K m w k l u i : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}

theorem mem_names (c : Name K) : c ∈ names K := by
  cases c with
  | inl b =>
    have hb : b ∈ cells := by cases b <;> exact List.mem_of_elem_eq_true rfl
    cases K with
    | zero => exact List.mem_map_of_mem hb
    | succ => exact List.mem_append_left _ (List.mem_map_of_mem hb)
  | inr b =>
    cases K with
    | zero => exact Fin.elim0 b.2
    | succ => exact List.mem_append_right _ (List.mem_map_of_mem (PRAM.Segmented.mem_names b))

theorem length_names (K : ℕ) : (names K).length = 21 + 15 * K := by
  cases K with
  | zero => rfl
  | succ =>
    rw [names, List.length_append, List.length_map, List.length_map, PRAM.Segmented.length_names]
    rfl

/-- Number of the operation that establishes a column. The last column
is temporary and is never required in a completed snapshot. -/
@[expose] def Cell.level : Cell → ℕ
  | .pres | .succ | .thr | .inI => 0
  | .ptr => 1
  | .lead => 2
  | .short => 3
  | .whole => 4
  | .kept => 5
  | .group => 6
  | .pos => 7
  | .bucket => 8
  | .drop => 9
  | .index | .first | .after => 10
  | .boundary => 11
  | .keep => 12
  | .successor => 13
  | .limit => 14
  | .jump => 15

/-- The column contents in the proof. -/
@[expose] def value (m : ℕ) (a : Input) : Cell → ℕ → ℕ
  | .pres => a.pres
  | .succ => a.succ
  | .thr => a.thr
  | .inI => a.inI
  | .ptr => a.ptr
  | .lead => a.lead
  | .short => a.short
  | .whole => a.whole
  | .kept => a.kept
  | .group => a.group
  | .pos => Segments.position a.R a.ptr a.group
  | .bucket => a.bucket
  | .drop => a.drop m
  | .index => a.index m
  | .first => a.first m
  | .after => Segments.after (2 * m) a.R a.group (a.drop m)
  | .boundary => a.boundary m
  | .keep => a.keep m
  | .successor => a.successor m
  | .limit => a.limit m
  | .jump => fun _ => 0

/-- The contents of a phase workspace. -/
abbrev View (R : ℕ) := Name R → ℕ → ℕ

/-- A term over the phase columns. -/
abbrev Term (R : ℕ) := TableTerm (Name R)

/-- A sequence of barriers in the workspace. -/
abbrev Code (R : ℕ) := List (List (Batch (Name R)))

/-- Incoming flags are indexed by edge, all other columns by entry. -/
@[expose] def Cell.used (c : Cell) (m : ℕ) : ℕ :=
  if c = .inI then m else 2 * m

private theorem used_le (c : Cell) : c.used m ≤ 2 * m := by
  unfold Cell.used
  split <;> omega

/-- Established columns agree on the rows used by the phase. Padding is arbitrary. -/
@[expose] def Good (m : ℕ) (a : Input) (k : ℕ) (ρ : View K) : Prop :=
  ∀ c : Cell, c.level ≤ k → ∀ i < c.used m, ρ (.inl c) i = value m a c i

/-- A phase takes one incoming flag per edge. Only stored entries need a
threshold, so a phase may follow another one that clears unused thresholds. -/
structure Inputs (m : ℕ) (a : Input) (ρ : View K) : Prop where
  /-- Presence flags on all physical entries. -/
  pres : ∀ i < 2 * m, ρ (.inl .pres) i = a.pres i
  /-- Successors, including the slots of absent entries. -/
  succ : ∀ i < 2 * m, ρ (.inl .succ) i = a.succ i
  /-- Thresholds on stored entries. -/
  thr : ∀ i < 2 * m, a.pres i ≠ 0 → ρ (.inl .thr) i = a.thr i
  /-- Incoming reports, indexed by edge. -/
  inI : ∀ e < m, ρ (.inl .inI) e = a.inI e

-- The missing entry has a cleared threshold. Row 1 of the one-edge flag
-- table contains junk. The logical threshold is one even out of range.
example :
    let a : Input := ⟨0, 1, 1, id, (1 - ·), id, fun _ => 1, fun _ => 0⟩
    let ρ : View 0 := fun c i => if c = .inl .pres ∨ c = .inl .thr then 1 - i else i
    Inputs 1 a ρ := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro i _ hi
    change 1 - i ≠ 0 at hi
    obtain rfl : i = 0 := by omega
    rfl
  · intro i hi
    change i = 0
    omega

theorem Inputs.ready {ρ : View K} (h : Inputs m a ρ) (H : Ordered a P) :
    let b := {a with thr := ρ (.inl .thr)}
    Ordered b P ∧ Good m b 0 ρ := by
  refine ⟨⟨H.weights, H.top, H.ptr, H.stored⟩, ?_⟩
  intro c hc
  cases c <;> simp [Cell.level] at hc
  · exact h.pres
  · exact h.succ
  · exact fun _ _ => rfl
  · exact h.inI

/-- Width sufficient for the constants and packed keys of the two sorts. -/
structure Width (m R w : ℕ) : Prop where
  /-- Largest stride of the sorter. -/
  four : Fits w 4
  /-- Number of entries in a doubling window. -/
  pow : Fits w (2 ^ R)
  /-- Every possible packed key is below this exclusive bound. -/
  keys : (2 ^ R + (2 * m + 1)) * (2 * m) ≤ 2 ^ w

-- For four slots and a four-entry window the exclusive key bound is 36.
-- Five bits hold each individual field but fail the packed-key bound.
example : Width 2 2 6 ∧ ¬ Width 2 2 5 :=
  ⟨⟨by decide, by decide, by decide⟩, fun h => (by decide : ¬ 36 ≤ 2 ^ 5) h.keys⟩

/-- On a nonempty table the packed-key bound already covers all sort constants. -/
theorem Width.of_keys (hm : 0 < m) (keys : (2 ^ R + (2 * m + 1)) * (2 * m) ≤ 2 ^ w) :
    Width m R w := by
  have h := (Nat.mul_le_mul_left (2 ^ R + (2 * m + 1)) (show 2 ≤ 2 * m by omega)).trans keys
  have := Nat.two_pow_pos R
  exact ⟨by unfold Fits; omega, by unfold Fits; omega, keys⟩

theorem Width.localSize (W : Width m R w) : PRAM.Segmented.Width (2 * m) w := by
  refine ⟨?_, W.four⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact WordRAM.fits_zero _
  exact (Nat.lt_succ_self (2 * m)).trans_le ((Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_right _ (by omega)).trans W.keys))

theorem Width.key {z : ℕ} (W : Width m R w) (hi : i < 2 * m) (hz : z ≤ 2 * m) :
    Fits w (Segments.encode (2 * m) R z i) :=
  (Segments.encode_lt_bound hi (Nat.lt_succ_of_le hz) R).trans_le W.keys

/-- A pool of four lanes per row suffices for a leaf. An internal phase
uses the lane bound of its sorter. -/
abbrev Runs (m w : ℕ) (ρ : View K) (code : Code K) (σ : View K) :=
  Batch.Run (rows (2 * m)) w (lanes (2 * m) (K - 1)) mergeSteps mergeRegs ρ code σ

/-- The program takes a snapshot through operation `k` to one through `l`. -/
@[expose] def Advances (m w : ℕ) (a : Input) (k l : ℕ) (code : Code K) : Prop :=
  ∀ ρ, Good m a k ρ → ∃ σ, Runs m w ρ code σ ∧ Good m a l σ

theorem Advances.then_run {c d : Code K}
    (h : Advances m w a k l c) (h' : Advances m w a l u d) : Advances m w a k u (c ++ d) := by
  intro ρ pre
  obtain ⟨σ, run, post⟩ := h ρ pre
  obtain ⟨τ, run', done⟩ := h' σ post
  exact ⟨τ, run.append run', done⟩

theorem capacity (D R : ℕ) : D + D + D ≤ lanes D R := by
  rw [lanes, Nat.add_mul]
  omega

/-- A direct phase-column read. -/
@[expose] def read (c : Cell) (i : ℕ) : Term R := .get (.inl c) (.lit i)

variable {ρ : View K}

/-- A row term is safe with the specified result. -/
abbrev Eval (m w : ℕ) (ρ : View R) (e : Term R) (x : ℕ) :=
  e.Computes (rows (2 * m)) w ρ x

theorem Good.get {e : Term K} (G : Good m a k ρ) (c : Cell)
    (idx : Eval m w ρ e i) (hi : i < c.used m) (ready : c.level ≤ k) :
    Eval m w ρ (.get (.inl c) e) (value m a c i) :=
  (idx.get (a := Sum.inl c) (hi.trans_le (used_le c))).congr (G c ready i hi)

theorem Good.read_eval (G : Good m a k ρ) (W : PRAM.Segmented.Width (2 * m) w)
    (c : Cell) (hi : i < c.used m) (ready : c.level ≤ k) :
    Eval m w ρ (read c i) (value m a c i) :=
  G.get c (.lit (W.index (hi.trans_le (used_le c)))) hi ready

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
