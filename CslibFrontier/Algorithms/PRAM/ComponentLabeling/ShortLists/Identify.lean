/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Operations
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Tests

/-!
# Finding segments and their positions

Swap successor pointers on full edges, find the leaders of short cycles,
and prepare the two columns needed by the first segmented sort. Only the
leader, completeness and position computations require doubling.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Algorithms.Cole.Segmented
open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)

variable {m R K w : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}

/-- Swap pointers only at full edges. -/
private def ptr (i : ℕ) : Term R :=
  let mate := pairSwap i
  let exchange := both (read .pres i) (both (read .pres mate) (read .inI (i / 2)))
  .ite exchange (read .succ mate) (read .succ i)

/-- A leader that leads to itself detects a short list. -/
private def short (i : ℕ) : Term R :=
  .eq (.get (.inl .lead) (read .lead i)) (read .lead i)

/-- Zero at an incoming edge with a missing mate. -/
private def complete (i : ℕ) : Term R :=
  .ite (both (read .inI (i / 2)) (.eq (read .pres (pairSwap i)) (.lit 0))) (.lit 0) (.lit 1)

/-- Which lists to keep. -/
private def kept (i : ℕ) : Term R := flag (both (read .short i) (read .whole i))

/-- Give discarded long cycles singleton segment names. -/
private def group (i : ℕ) : Term R := .ite (read .short i) (read .lead i) (.lit i)

/-- Test for the first slot. -/
private def root (i : ℕ) : Term R := .eq (.lit i) (read .group i)

/-- Stop at the first slot. -/
private def stop (i : ℕ) : Term R := .ite (root i) (.lit i) (read .ptr i)

/-- Unit cost at a nonroot. -/
private def cost (i : ℕ) : Term R := .ite (root i) (.lit 0) (.lit 1)

/-- Group entries by opposite leader. -/
private def bucket (i : ℕ) : Term R :=
  .ite (read .pres (pairSwap i)) (.bin .add (read .lead (pairSwap i)) (.lit 1)) (.lit 0)

/-- Find leaders and classify the lists before deciding which entries to retain. -/
def classify (m R : ℕ) : Code K :=
  assign m .ptr ptr ++
  fold m R .lead TableTerm.min (read .ptr) (read .ptr) ++
  assign m .short short ++
  fold m R .whole TableTerm.min (read .ptr) complete ++
  assign m .kept kept

theorem classify_length (m R : ℕ) : (classify (K := K) m R).length = 5 + 2 * R := by
  simp only [classify, List.length_append, length_assign, length_fold]
  omega

theorem classify_narrow (m R : ℕ) : Narrow m (classify (K := K) m R) := by
  unfold classify
  repeat' first | apply Narrow.append | apply assign_narrow | apply fold_narrow

/-- The part of a phase preceding the first sort. -/
def identify (m R : ℕ) : Code (R + 1) :=
  classify m R ++ assign m .group group ++
  fold m R .pos (.bin .add) stop cost ++
  assign m .bucket bucket

theorem identify_length (m R : ℕ) : (identify m R).length = 8 + 3 * R := by
  simp only [identify, List.length_append, classify_length, length_assign, length_fold]
  omega

variable (W : PRAM.Segmented.Width (2 * m) w) (H : Ordered a P)

include W

private theorem ptr_spec : Advances (K := K) m w a 0 1 (assign m .ptr ptr) := by
  refine assign_spec W (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have hj := pairSwap_lt_two_mul hi
  have ex := Test.and (.nz (G.read_eval W .pres hi (by decide)))
    (Test.and (.nz (G.read_eval W .pres hj (by decide)))
      (.nz (G.read_eval W .inI (show i / 2 < m by omega) (by decide))))
  have iff : (a.pres i ≠ 0 ∧ a.pres (pairSwap i) ≠ 0 ∧ a.inI (i / 2) ≠ 0) ↔ a.full i ≠ 0 :=
    Nat.one_ne_zero.ite_ne_right_iff.symm
  exact ⟨(ex.cong iff).choose (G.read_eval W .succ hj (by decide))
    (G.read_eval W .succ hi (by decide)), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include H in
private theorem lead_spec :
    Advances (K := K) m w a 1 2 (fold m a.R .lead TableTerm.min (read .ptr) (read .ptr)) := by
  refine minimum_spec (v := a.ptr) W (by intro d; cases d <;> decide)
    (by decide) (fun _ => H.ptr_lt) ?_ rfl
  exact fun _ G _ hi => ⟨G.read_row W .ptr hi (by decide), G.read_row W .ptr hi (by decide)⟩

include H in
private theorem short_spec : Advances (K := K) m w a 2 3 (assign m .short short) := by
  refine assign_spec W (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have e := G.read_eval W .lead hi (by decide)
  exact ⟨(G.get .lead e (H.lead_lt hi) (by decide)).eq e W.one,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include H in
private theorem whole_spec :
    Advances (K := K) m w a 3 4 (fold m a.R .whole TableTerm.min (read .ptr) complete) := by
  refine minimum_spec (v := fun i =>
    if a.inI (i / 2) ≠ 0 ∧ a.pres (pairSwap i) = 0 then 0 else 1)
    W (by intro d; cases d <;> decide) (by decide) (fun _ => H.ptr_lt) ?_ rfl
  intro ρ G i hi
  have miss := Test.and (.nz (G.read_eval W .inI (show i / 2 < m by omega) (by decide)))
    (.zero W.one (G.read_eval W .pres (pairSwap_lt_two_mul hi) (by decide)))
  exact ⟨G.read_row W .ptr hi (by decide), miss.choose (.lit (WordRAM.fits_zero w))
    (.lit W.one), Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem kept_spec : Advances (K := K) m w a 4 5 (assign m .kept kept) := by
  refine assign_spec W (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have both := Test.and (.nz (G.read_eval W .short hi (by decide)))
    (.nz (G.read_eval W .whole hi (by decide)))
  exact ⟨Test.word W.one both, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem group_spec : Advances (K := K) m w a 5 6 (assign m .group group) := by
  refine assign_spec W (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have test := Test.nz (G.read_eval W .short hi (by decide))
  exact ⟨test.choose (G.read_eval W .lead hi (by decide)) (.lit (W.index hi)),
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include H in
private theorem pos_spec :
    Advances (K := K) m w a 6 7 (fold m a.R .pos (.bin .add) stop cost) := by
  refine sum_spec (f := Segments.stop a.ptr a.group) (v := Segments.unit a.group) W
    (by intro d; cases d <;> decide) (by decide) ?_ ?_ ?_ rfl
  · intro i hi
    unfold Segments.stop
    split
    · exact hi
    · exact H.ptr_lt hi
  · intro ρ G i hi
    have lit := W.index hi
    have test := Test.eq W.one (.lit lit) (G.read_eval W .group hi (by decide))
    exact ⟨⟨test.choose (.lit lit) (G.read_eval W .ptr hi (by decide)),
      Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
      test.choose (.lit (WordRAM.fits_zero w)) (.lit W.one),
      Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · intro i hi
    -- Every position through this one is attained by a physical slot.
    let pos := Segments.position a.R a.ptr a.group
    have sub : Finset.range (pos i + 1) ⊆ (Finset.range (2 * m)).image pos := by
      intro j hj
      obtain ⟨k, hk, _, eq⟩ := H.segments.earlier hi (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, eq⟩
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_range] at h
    exact W.index h

include H in
private theorem bucket_spec : Advances (K := K) m w a 7 8 (assign m .bucket bucket) := by
  refine assign_spec W (by intro d; cases d <;> decide) ?_
  intro ρ G i hi
  have hj := pairSwap_lt_two_mul hi
  have q := (G.read_eval W .lead hj (by decide)).bin (op := .add)
    (.lit W.one) (W.size.of_le (H.lead_lt hj))
  exact ⟨(Test.nz (G.read_eval W .pres hj (by decide))).choose q (.lit (WordRAM.fits_zero w)),
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include H in
theorem classify_spec : Advances (K := K) m w a 0 5 (classify m a.R) :=
  ptr_spec W |>.then_run (lead_spec W H) |>.then_run (short_spec W H)
    |>.then_run (whole_spec W H) |>.then_run (kept_spec W)

include H in
theorem identify_spec : Advances m w a 0 8 (identify m a.R) :=
  classify_spec W H |>.then_run (group_spec W)
    |>.then_run (pos_spec W H) |>.then_run (bucket_spec W H)

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
