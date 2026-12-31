/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Dyadic

/-!
# Reusing a workspace at each width of the schedule

Count barriers from zero. A width-`b` node gets `2 * b` ticks for loading its
inputs and computing a phase. The output persists through the input
snapshot of the next node at that width. This last snapshot is
exactly when the second child needs to read the output.

The journal holds only the latest report through each edge. The report for
a leaf is written at the last barrier before its deadline. Deadlines are
shifted by `4 * 2 ^ H` ticks so the leftmost nodes can run before the
first publication.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open Algorithms.ChongHanLam.Dyadic

variable {H j q t u : ℕ}

/-- With at most `8 * b - 2` rounds, the load and `26 + 35 * R` phase
steps fit in `2 * tick * b` barriers. -/
@[expose] def tick : ℕ := 140

/-- First barrier of the node of width `2 ^ j` and index `q`. -/
@[expose] def launch (H j q : ℕ) : ℕ := tick * (4 * (2 ^ H + q * 2 ^ j + 1 - 2 ^ j))

/-- First barrier using reports through `q`, for positive `q`. -/
@[expose] def stamp (H q : ℕ) : ℕ := tick * (4 * (2 ^ H + q))

/-- Every computing group has width at most half the total. The first
quarter of the shifted calendar is therefore idle. -/
@[expose] def first (H : ℕ) : ℕ := 2 * tick * 2 ^ H

/-- Remaining barriers up to and including the last publication. -/
@[expose] def duration (H : ℕ) : ℕ := 6 * tick * 2 ^ H

theorem first_le_launch (hj : j < H) (q : ℕ) : first H ≤ launch H j q := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ H from hj)
  rw [Nat.pow_succ] at le
  unfold first launch tick
  omega

private theorem stamp_succ (H q : ℕ) : stamp H (q + 1) = stamp H q + 4 * tick := by
  unfold stamp tick
  omega

/-- The open left endpoint excludes the loading barrier. The closed
right endpoint includes the last readable snapshot. -/
@[expose] def Pending (H j q t : ℕ) : Prop :=
  q < 2 ^ (H - j) ∧ launch H j q < t ∧ t ≤ launch H j (q + 1)

/-- A pending computation with no remaining steps. -/
@[expose] def Ready (H j q t : ℕ) : Prop :=
  q < 2 ^ (H - j) ∧ launch H j q + 2 * tick * 2 ^ j ≤ t ∧ t ≤ launch H j (q + 1)

/-- Prefix visible to all groups at a barrier. -/
@[expose] def Current (H q t : ℕ) : Prop :=
  q ≤ 2 ^ H ∧ (q = 0 ∨ stamp H q ≤ t) ∧ t < stamp H (q + 1)

theorem Ready.pending (h : Ready H j q t) : Pending H j q t := by
  have := Nat.two_pow_pos j
  refine ⟨h.1, lt_of_lt_of_le ?_ h.2.1, h.2.2⟩
  unfold tick
  omega

theorem current_first (h : Current H q (first H)) : q = 0 := by
  have := Nat.two_pow_pos H
  unfold Current first stamp tick at h
  omega

theorem current_last (H : ℕ) : Current H (2 ^ H) (first H + duration H) := by
  refine ⟨le_rfl, Or.inr ?_, ?_⟩ <;> unfold first duration stamp tick <;> omega

private theorem target_le (hj : j ≤ H) (hq : q < 2 ^ (H - j)) : target (2 ^ j) q ≤ 2 ^ H := by
  have h := Nat.mul_le_mul_right (2 ^ j) (show q + 1 ≤ 2 ^ (H - j) from hq)
  rwa [Nat.succ_mul, Nat.pow_sub_mul_pow 2 hj] at h

theorem received_le (hj : j ≤ H) (hq : q < 2 ^ (H - j)) : received (2 ^ j) q ≤ 2 ^ H := by
  have h := target_le hj hq
  have := Nat.two_pow_pos j
  unfold target at h
  unfold received
  omega

theorem current_launch (hj : j ≤ H) (hq : q < 2 ^ (H - j)) :
    Current H (received (2 ^ j) q) (launch H j q) := by
  refine ⟨received_le hj hq, ?_⟩
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  unfold launch stamp received tick
  omega

theorem parent_index (hj : j < H) (hq : q < 2 ^ (H - j)) :
    q / 2 < 2 ^ (H - (j + 1)) := by
  rw [show H - j = H - (j + 1) + 1 by omega, Nat.pow_succ] at hq
  omega

/-- Both snapshots fall into the period where the parent is idle. -/
theorem parent_ready (hj : j < H) (hq : q < 2 ^ (H - j)) :
    Ready H (j + 1) (q / 2) (launch H j q) := by
  refine ⟨parent_index hj hq, ?_⟩
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ H from hj)
  rw [Nat.pow_succ'] at le
  simp only [launch, tick, Nat.pow_succ', Nat.succ_mul (q / 2)]
  rcases child_offset (2 ^ j) q with h | h <;> omega

/-- A leaf's output persists through the barrier which publishes it. -/
theorem leaf_ready (hq : q < 2 ^ H) (eq : t + 1 = stamp H (q + 1)) :
    Ready H 0 q t := by
  refine ⟨hq, ?_⟩
  simp only [launch, tick, Nat.pow_zero, Nat.mul_one, stamp] at eq ⊢
  omega

theorem current_leaf (hq : q < 2 ^ H) (eq : t + 1 = stamp H (q + 1)) : Current H q t := by
  rw [stamp_succ, tick] at eq
  rw [Current, stamp_succ, tick]
  omega

/-- The node whose interval could contain this barrier. Check the endpoints
as a barrier may lie before the first or after the last interval. -/
def active (H j t : ℕ) : Option ℕ :=
  let q := (t - launch H j 0) / (4 * tick * 2 ^ j)
  if q < 2 ^ (H - j) ∧ launch H j q < t + 1 ∧ t + 1 ≤ launch H j (q + 1)
  then some q else none

theorem pending_of_active (eq : active H j t = some q) : Pending H j q (t + 1) := by
  dsimp only [active] at eq
  split at eq
  · cases eq
    assumption
  · contradiction

theorem Pending.active_eq (h : Pending H j q (t + 1)) (hj : j ≤ H) : active H j t = some q := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have index : (t - launch H j 0) / (4 * tick * 2 ^ j) = q := by
    simp only [Pending, launch, Nat.succ_mul q, tick] at h
    apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_left_comm] <;>
      simp only [Nat.succ_mul q, launch, Nat.zero_mul, tick] <;> omega
  simp only [active, index, ite_eq_left (show _ ∧ _ ∧ _ from h)]

/-- The one publication, if any, falling on a barrier. -/
def emitting (H t : ℕ) : Option ℕ :=
  let q := (t + 1 - stamp H 1) / (4 * tick)
  if q < 2 ^ H ∧ t + 1 = stamp H (q + 1) then some q else none

theorem emitting_spec (eq : emitting H t = some q) : q < 2 ^ H ∧ t + 1 = stamp H (q + 1) := by
  dsimp only [emitting] at eq
  split at eq
  · cases eq
    assumption
  · contradiction

private theorem emitting_eq (hq : q < 2 ^ H) (eq : t + 1 = stamp H (q + 1)) :
    emitting H t = some q := by
  have index : (t + 1 - stamp H 1) / (4 * tick) = q := by
    unfold stamp tick at eq ⊢
    omega
  simp only [emitting, index, ite_eq_left (And.intro hq eq)]

theorem Current.idle (h : Current H q (t + 1)) (eq : emitting H t = none) : Current H q t := by
  obtain ⟨le, when', next⟩ := h
  refine ⟨le, ?_, Nat.lt_of_succ_lt next⟩
  cases q with
  | zero => exact .inl rfl
  | succ k =>
    have ne : t + 1 ≠ stamp H (k + 1) := fun e => by
      cases eq.symm.trans (emitting_eq le e)
    omega

theorem Current.emitted (h : Current H q (t + 1)) (eq : emitting H t = some u) : q = u + 1 := by
  have he := (emitting_spec eq).2
  unfold Current stamp tick at *
  omega

end Cslib.PRAM.ComponentLabeling.Overlap
