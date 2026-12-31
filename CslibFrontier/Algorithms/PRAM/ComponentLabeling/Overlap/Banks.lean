/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Dyadic
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace

/-!
# Space and processors for the shared schedule

Each width has one phase workspace. Three initial arrays are read-only,
and one array holds the journal. The groups are the publisher and the
non-root levels, in order of increasing width. All arrays have two rows
per edge. The second half of the journal is zero padding.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open Algorithms.ChongHanLam.Dyadic
open ListPhase
open WordRAM (Fits)

variable {m H w j : ℕ}

/-- Number of doubling rounds allowed at a level. -/
@[expose] def budget (j : Fin H) : ℕ := window (H - (j.val + 1)) (2 ^ j.val)

/-- Only allocate the levels needed to cover the physical entries. -/
@[expose] def rounds (m : ℕ) (j : Fin H) : ℕ := min (budget j) (Nat.clog 2 (2 * m))

/-- The reporting leaf has no sorter. A phase of depth `R` only allocates
the `R + 1` levels of the sorter it calls. -/
@[expose] def levels (m : ℕ) (j : Fin H) : ℕ := if j.val = 0 then 0 else rounds m j + 1

/-- The three list arrays. Report-only leaves use just the stored flag. -/
inductive Field
  /-- Stored flag. -/
  | pres
  /-- Cyclic successor. -/
  | succ
  /-- Threshold. -/
  | thr
  deriving DecidableEq

/-- The complete shared layout. -/
inductive Bank (m H : ℕ)
  /-- Static root lists. -/
  | root (f : Field)
  /-- Latest report on every edge. -/
  | journal
  /-- One workspace per non-root level. -/
  | pool (j : Fin H) (a : Machine.Name (levels m j))
  deriving DecidableEq

/-- Table view of the whole schedule. -/
abbrev View (m H : ℕ) := Bank m H → ℕ → ℕ

/-- Publisher or phase level. -/
abbrev Group (H : ℕ) := Option (Fin H)

/-- Only the owner may write. -/
@[expose] def owner : Bank m H → Group H
  | .pool j _ => some j
  | _ => none

theorem pool_inj (j : Fin H) : Function.Injective (Bank.pool (m := m) j) := by
  intro a b eq
  simpa using eq

/-- List of all banks in memory order. -/
def names (m H : ℕ) : List (Bank m H) :=
  [.root .pres, .root .succ, .root .thr, .journal] ++
    (List.finRange H).flatMap fun (j : Fin H) => (Machine.names (levels m j)).map (Bank.pool j)

/-- Groups scheduled on each barrier. -/
def groups (H : ℕ) : List (Group H) := none :: (List.finRange H).map some

theorem groups_nodup (H : ℕ) : (groups H).Nodup := by
  rw [groups, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange H).map (fun _ _ h => Option.some.inj h)⟩

theorem mem_groups (g : Group H) : g ∈ groups H := by
  cases g <;> simp [groups]

theorem mem_names (a : Bank m H) : a ∈ names m H := by
  cases a with
  | root f => cases f <;> simp [names]
  | journal => simp [names]
  | pool j a =>
    exact List.mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_finRange _, List.mem_map_of_mem (Machine.mem_names a)⟩)

/-- A level pays for the smaller of its window and the physical depth.
The two extra units also cover the scalar columns. -/
@[expose] def units (m j : ℕ) : ℕ :=
  min (8 * 2 ^ j) (max 4 (Nat.clog 2 (2 * m)) + 2)

/-- Size factor common to storage and processors. The first unit covers
the initial arrays, the journal and the transfers. -/
@[expose] def volume (m H : ℕ) := 1 + ((List.finRange H).map (fun j => units m j.val)).sum

private theorem volume_succ (m H : ℕ) : volume m (H + 1) = volume m H + units m H := by
  simp [volume, List.finRange_succ_last, Function.comp_def, Nat.add_assoc]

private theorem volume_geom (m H : ℕ) : volume m H + 7 ≤ 8 * 2 ^ H := by
  induction H with
  | zero => exact le_rfl
  | succ H ih =>
    rw [volume_succ, Nat.pow_succ, units]
    omega

/-- Clip the three largest widths at the physical depth and sum the
geometric progression below them. -/
theorem volume_le {L : ℕ} (pos : 0 < L) (size : 2 ^ H ≤ max 1 (2 * (L - 1)))
    (depth : Nat.clog 2 (2 * m) ≤ L + 1) : volume m H ≤ 5 * L := by
  have base : volume m 0 = 1 := rfl
  match H with
  | 0 => omega
  | 1 => rw [volume_succ, units]; omega
  | 2 => rw [volume_succ, volume_succ, units, units]; omega
  | k + 3 =>
    rw [volume_succ, volume_succ, volume_succ, units, units, units]
    have := volume_geom m k
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at size
    omega

private theorem rounds_le (m : ℕ) (j : Fin H) :
    max 4 (rounds m j) + 2 ≤ units m j := by
  have := Nat.two_pow_pos j.val
  rw [rounds, budget, window, units]
  split <;> omega

theorem length_names (m H : ℕ) : (names m H).length ≤ 16 * volume m H := by
  rw [names, List.length_append, List.length_flatMap, volume]
  have le : ∀ j ∈ List.finRange H,
      ((Machine.names (levels m j)).map (Bank.pool j)).length ≤ 16 * units m j.val := by
    intro j _
    rw [List.length_map, Machine.length_names, levels]
    have := rounds_le m j
    split <;> omega
  have bound := List.sum_le_sum le
  rw [List.sum_map_mul_left] at bound
  change 4 + _ ≤ _
  omega

/-- A leaf needs just the four-column load. Other phases reserve sorter capacity. -/
@[expose] def charge (m : ℕ) : Group H → ℕ
  | none => 2 * m
  | some j => if j.val = 0 then 4 * (2 * m) else Segmented.lanes (2 * m) (rounds m j)

/-- Reserve the larger of the initial transfer and the simultaneous groups. -/
@[expose] def lanes (m H : ℕ) : ℕ :=
  max (4 * (2 * m)) (((groups H).map (charge m)).sum)

theorem charge_load (m : ℕ) (j : Fin H) : 4 * (2 * m) ≤ charge m (some j) := by
  rw [charge]
  split
  · exact le_rfl
  exact Nat.mul_le_mul_right _ (show 4 ≤ 3 * rounds m j + 4 by omega)

theorem groups_charge (m H : ℕ) : ((groups H).map (charge m)).sum ≤ lanes m H :=
  le_max_right ..

theorem lanes_le (m H : ℕ) : lanes m H ≤ max 2 (volume m H) * (2 * m * 3) := by
  have le : ∀ j ∈ List.finRange H, (charge m ∘ some) j ≤ units m j.val * (2 * m * 3) := by
    intro j _
    have := rounds_le m j
    rw [Function.comp_apply, charge, Nat.mul_comm (2 * m), ← Nat.mul_assoc (units m j)]
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · rw [Segmented.lanes]
      exact Nat.mul_le_mul_right _ (by omega)
  have bound := List.sum_le_sum le
  rw [List.sum_map_mul_right] at bound
  rw [lanes, groups, List.map_cons, List.sum_cons, List.map_map, charge]
  apply max_le
  · exact (show 4 * (2 * m) ≤ 2 * (2 * m * 3) by omega).trans
      (Nat.mul_le_mul_right _ (le_max_left ..))
  · apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right ..))
    rw [volume, Nat.add_mul, Nat.one_mul]
    omega

/-- Sufficient word bounds at all levels. -/
structure Width (m H w : ℕ) : Prop where
  /-- All slot indices fit. -/
  slots : 2 * m ≤ 2 ^ w
  /-- Report numbers are stored only when there is a slot. -/
  last : 0 < m → Fits w (2 ^ H)
  /-- A nontrivial schedule uses the sentinel for leaf comparisons. -/
  leaf : 0 < H → Fits w (4 * m)
  /-- Only the internal levels use packed keys. -/
  phase (j : Fin H) (internal : j.val ≠ 0) :
    (2 ^ rounds m j + (2 * m + 1)) * (2 * m) ≤ 2 ^ w

-- No lane reads or writes a word in an empty schedule.
example (H : ℕ) : Width 0 H 0 := by
  refine ⟨by decide, by simp, fun _ => by decide, fun j _ => ?_⟩
  simp

-- Without any phases the four slot indices fit in two bits. A leaf
-- needs the sentinel 8, but no space for a sorter's packed keys.
example : Width 2 0 2 ∧ Width 2 1 4 ∧ ¬ Width 2 1 3 := by
  refine ⟨⟨by decide, fun _ => by decide, ?_, ?_⟩,
    ⟨by decide, fun _ => by decide, fun _ => by decide, ?_⟩,
    fun h => Nat.lt_irrefl 8 (h.leaf (by decide))⟩
  · omega
  · intro j
    omega
  · intro j hj
    omega

-- All packed keys fit in four bits here. The last report needs a fifth
-- bit, but even the 15-bit cap of the second child need not fit.
example : Width 1 4 5 ∧ ¬ Width 1 4 4 := by
  refine ⟨⟨by decide, fun _ => by decide, fun _ => by decide, ?_⟩,
    fun h => Nat.lt_irrefl 16 (h.last (by decide))⟩
  intro j _
  have : rounds 1 j ≤ 1 := (min_le_right ..).trans (by decide)
  exact Nat.mul_le_mul_right 2 (Nat.add_le_add_right
    (Nat.pow_le_pow_right Nat.one_lt_two.le this) 3) |>.trans (by decide)

theorem Width.index (W : Width m H w) {i : ℕ} (hi : i < 2 * m) : Fits w i :=
  lt_of_lt_of_le hi W.slots

end Cslib.PRAM.ComponentLabeling.Overlap
