/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Core
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Dimensions of the ranked graph machine

Put `S = n + m + 2`, `L = ⌈log₂ S⌉`. No phase needs more than `L + 1`
doubling rounds because there are at most `2 * m` entries. The schedule,
its addresses and the segmented keys fit in `8 + L + ⌈log₂ L⌉` bits or
`3L` bits, whichever is larger. The latter also accounts for packing an
endpoint pair with a slot in the multigraph sort.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open Algorithms.ChongHanLam.Dyadic
open WordRAM (Fits)

variable {n m P M w j q : ℕ}

/-- Logarithmic parameter including inputs of size zero or one. -/
@[expose] def logSize (n m : ℕ) := Nat.clog 2 (n + m + 2)

/-- A sufficient word width, allowing the caller to use wider words. -/
@[expose] def bits (n m : ℕ) :=
  max (8 + logSize n m + Nat.clog 2 (logSize n m)) (3 * logSize n m)

/-- The larger of the two processor requirements. -/
@[expose] def workers (n m : ℕ) :=
  max (7 * Cole.bankSize (depth n m)) (Overlap.lanes m (height n m))

theorem log_pos (n m : ℕ) : 0 < logSize n m :=
  Nat.clog_pos Nat.one_lt_two (by omega)

theorem bits_le (n m : ℕ) : bits n m ≤ 9 * logSize n m := by
  have := log_pos n m
  unfold bits
  generalize logSize n m = l at *
  cases l with
  | zero => omega
  | succ k =>
    have : Nat.clog 2 (k + 1) ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    omega

theorem size_le (n m : ℕ) : n + m + 2 ≤ 2 ^ logSize n m :=
  Nat.le_pow_clog Nat.one_lt_two _

theorem reports_le (n m : ℕ) : 2 ^ height n m ≤ max 1 (2 * (logSize n m - 1)) := by
  have h := size_le n m
  rw [← Nat.sub_add_cancel (show 1 ≤ logSize n m from log_pos n m), Nat.pow_succ] at h
  exact (height_bounds n m).2.trans (max_le_max le_rfl
    (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (by omega))))

theorem depth_le (n m : ℕ) : depth n m ≤ logSize n m + 1 := by
  have := size_le n m
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  omega

/-- Fixed arrays and padding both fit a small fraction of the overall budget. -/
theorem padded_le (n m : ℕ) :
    3 * (n + m) + 2 ≤ (n + m + 2) * logSize n m ∧
      Cole.padded (n + 2 * m) ≤ (n + m + 2) * logSize n m := by
  have fixed : 3 * (n + m) + 2 ≤ (n + m + 2) * logSize n m := by
    by_cases large : 3 ≤ logSize n m
    · have := Nat.mul_le_mul_left (n + m + 2) large
      omega
    have small := (size_le n m).trans (Nat.pow_le_pow_right (by decide)
      (show logSize n m ≤ 2 by omega))
    by_cases two : 2 ≤ logSize n m
    · have := Nat.mul_le_mul_left (n + m + 2) two
      omega
    have := (size_le n m).trans (Nat.pow_le_pow_right (by decide)
      (show logSize n m ≤ 1 by omega))
    have := Nat.le_mul_of_pos_right (n + m + 2) (log_pos n m)
    omega
  refine ⟨fixed, ?_⟩
  unfold Cole.padded
  by_cases large : 4 ≤ logSize n m
  · have := Nat.two_pow_clog_two_le (n + 2 * m)
    have := Nat.mul_le_mul_left (n + m + 2) large
    omega
  have size := (size_le n m).trans (Nat.pow_le_pow_right (by decide)
    (show logSize n m ≤ 3 by omega))
  have small (k : ℕ) (h : n + 2 * m ≤ 2 ^ k) :
      2 ^ Nat.clog 2 (n + 2 * m) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)
  by_cases h : n + m ≤ 1
  · exact (small 1 (by omega)).trans (by omega)
  by_cases h' : n + m ≤ 4
  · exact (small 3 (by omega)).trans (by omega)
  exact (small 4 (by omega)).trans (by omega)

theorem volume_le (n m : ℕ) : Overlap.volume m (height n m) ≤ 5 * logSize n m :=
  Overlap.volume_le (log_pos n m) (reports_le n m)
    ((Nat.clog_mono_right _ (Nat.le_add_left _ _)).trans (depth_le n m))

theorem sort_workers (n m : ℕ) : 14 * Cole.padded (n + 2 * m) ≤ workers n m := by
  apply le_trans _ (le_max_left _ _)
  rw [Cole.bankSize_eq]
  change 14 * 2 ^ depth n m ≤ _
  omega

theorem enough (hp : workers n m ≤ P) : 1 ≤ P ∧ n ≤ P ∧ m ≤ P := by
  have le := (sort_workers n m).trans hp
  have h : n + 2 * m ≤ Cole.padded (n + 2 * m) := Nat.le_pow_clog Nat.one_lt_two _
  have pos : 0 < Cole.padded (n + 2 * m) := Nat.two_pow_pos _
  omega

theorem workers_le (n m : ℕ) : workers n m ≤ 30 * (n + m + 2) * logSize n m := by
  rw [workers, max_le_iff, Cole.bankSize_eq]
  constructor
  · have : 2 ^ depth n m ≤ (n + m + 2) * logSize n m := (padded_le n m).2
    rw [Nat.mul_assoc]
    omega
  apply (Overlap.lanes_le ..).trans
  calc
    _ ≤ 5 * logSize n m * (2 * (n + m + 2) * 3) :=
      Nat.mul_le_mul (max_le (by have := log_pos n m; omega) (volume_le n m)) (by omega)
    _ = _ := by ring

/-- Any allocation up to 256 words per unit of `S * L` is addressable. -/
theorem address_le (hw : bits n m ≤ w) (hM : M ≤ 256 * (n + m + 2) * logSize n m) :
    M ≤ 2 ^ w := by
  calc
    M ≤ 256 * 2 ^ logSize n m * 2 ^ Nat.clog 2 (logSize n m) :=
      hM.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (size_le n m))
        (Nat.le_pow_clog Nat.one_lt_two _))
    _ = 2 ^ (8 + logSize n m + Nat.clog 2 (logSize n m)) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold bits at hw; omega)

private theorem product (hw : bits n m ≤ w) {x y : ℕ}
    (hx : x ≤ 4 * 2 ^ logSize n m) (hy : y ≤ 2 * 2 ^ logSize n m) :
    Fits w (x * y) := by
  calc
    _ ≤ 4 * 2 ^ logSize n m * (2 * 2 ^ logSize n m) := Nat.mul_le_mul hx hy
    _ = 2 ^ (3 + logSize n m + logSize n m) := by rw [Nat.pow_add, Nat.pow_add]; ring
    _ < _ := Nat.pow_lt_pow_right Nat.one_lt_two (by unfold bits at hw; omega)

private theorem small (hw : bits n m ≤ w) {x : ℕ} (hx : x ≤ 4 * 2 ^ logSize n m) :
    Fits w x := by
  have := size_le n m
  simpa using product hw hx (show 1 ≤ 2 * 2 ^ logSize n m by omega)

private theorem overlap_width (hw : bits n m ≤ w) : Overlap.Width m (height n m) w := by
  have h := size_le n m
  have hl : logSize n m ≤ 2 ^ logSize n m := Nat.lt_two_pow_self.le
  have total := reports_le n m
  refine ⟨(small hw (show 2 * m ≤ _ by omega)).le, fun _ => small hw (by omega),
    fun _ => small hw (by omega), fun j _ => ?_⟩
  have len : Overlap.rounds m j ≤ logSize n m + 1 :=
    (min_le_right ..).trans ((Nat.clog_mono_right _ (Nat.le_add_left _ _)).trans (depth_le n m))
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) len
  rw [Nat.pow_succ] at power
  have hx : 2 ^ Overlap.rounds m j + (2 * m + 1) ≤ 4 * 2 ^ logSize n m := by omega
  exact (product hw hx (by omega)).le

theorem bounds {S : Finset (Fin m)} (hw : bits n m ≤ w) (hp : workers n m ≤ P)
    (addr : M ≤ 2 ^ w) : Bounds n m (height n m) M P w S := by
  obtain ⟨sort, group⟩ := max_le_iff.1 hp
  have slots : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  refine ⟨addr, sort, ?_, (min_le_min le_rfl slots).trans (height_bounds n m).1,
    overlap_width hw, group⟩
  · have h := size_le n m
    have pad := Nat.pow_le_pow_right (by decide : 0 < 2) (depth_le n m)
    rw [Nat.pow_succ'] at pad
    rw [← Nat.succ_mul]
    exact (product hw (by omega) pad).le

end Cslib.PRAM.ComponentLabeling.Ranked
