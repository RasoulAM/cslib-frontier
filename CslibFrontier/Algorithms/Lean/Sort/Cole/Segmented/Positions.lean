/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Anchors
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Segment positions from a backward link

A slot knows its segment's first slot and a link leading there. Stop the
link at the first slot and sum a unit cost on all other slots. On a
permutation the pair of first slot and distance uniquely identifies a slot.
All inverse addressing below is confined to the correctness proof.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented

open FunctionalGraph.Doubling

/-- Disjoint segments on a common pointer array. A root need not point to itself. -/
structure Segments (D R : ℕ) (f g : ℕ → ℕ) : Prop where
  /-- Every pointer is valid. -/
  closed : ∀ i < D, f i < D
  /-- No two slots have the same successor. -/
  injective : Set.InjOn f (Set.Iio D)
  /-- Nonroot links preserve the segment name. -/
  same : ∀ i < D, i ≠ g i → g (f i) = g i
  /-- Each slot reaches the root in fewer than the window length steps. -/
  reach : ∀ i < D, ∃ k < 2 ^ R, f^[k] i = g i

-- The root may point away, and the other slot uses the full distance budget.
example : Segments 2 1 (fun i => 1 - i) (fun _ => 0) where
  closed := fun i hi => by omega
  injective := by
    intro i hi j hj eq
    simp only [Set.mem_Iio] at hi hj
    dsimp at eq
    omega
  same := fun _ _ _ => rfl
  reach := by
    intro i hi
    refine ⟨i, hi, ?_⟩
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> rfl

namespace Segments

variable {D R i j k : ℕ} {f g : ℕ → ℕ}

/-- Stop at each root. -/
@[expose] def stop (f g : ℕ → ℕ) (i : ℕ) : ℕ := if i = g i then i else f i

/-- Cost of a single step. -/
@[expose] def unit (g : ℕ → ℕ) (i : ℕ) : ℕ := if i = g i then 0 else 1

/-- Zero-based position. -/
@[expose] def position (R : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ :=
  window (· + ·) (stop f g) (unit g) R

private def cost (f g : ℕ → ℕ) (n i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, unit g ((stop f g)^[t] i)

private theorem cost_root (f : ℕ → ℕ) (hi : i = g i) (n : ℕ) : cost f g n i = 0 := by
  have fixed : stop f g i = i := ite_eq_left hi
  exact Finset.sum_eq_zero fun t _ => by rw [Function.iterate_fixed fixed t, unit, ite_eq_left hi]

private theorem cost_next (f : ℕ → ℕ) (hi : i ≠ g i) (n : ℕ) :
    cost f g (n + 1) i = cost f g n (f i) + 1 := by
  have eq : stop f g i = f i := ite_eq_right hi
  rw [cost, Finset.sum_range_succ', cost]
  simp only [Function.iterate_succ_apply, eq, Function.iterate_zero_apply, unit, hi, ↓reduceIte]

variable (H : Segments D R f g)
include H

private theorem cost_end (hi : i < D) (hit : f^[k] i = g i) {n : ℕ} (hn : k ≤ n) :
    cost f g n i = cost f g k i ∧ cost f g k i ≤ k := by
  induction k generalizing i n with
  | zero =>
    have he : i = g i := hit
    rw [cost_root f he, cost_root f he]
    exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    by_cases root : i = g i
    · rw [cost_root f root, cost_root f root]
      exact ⟨rfl, Nat.zero_le _⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply, ← H.same _ hi root] at hit
      obtain ⟨eq, le⟩ := ih (H.closed _ hi) hit (Nat.le_of_succ_le_succ hn)
      rw [cost_next f root, cost_next f root, eq]
      exact ⟨rfl, Nat.succ_le_succ le⟩

theorem position_lt (hi : i < D) : position R f g i < 2 ^ R := by
  obtain ⟨k, hk, hit⟩ := H.reach _ hi
  obtain ⟨eq, le⟩ := H.cost_end hi hit hk.le
  rw [position, window_add]
  exact lt_of_eq_of_lt eq (le.trans_lt hk)

theorem position_step (hi : i < D) (ne : i ≠ g i) :
    position R f g (f i) + 1 = position R f g i := by
  obtain ⟨k, hk, hit⟩ := H.reach _ hi
  cases k with
  | zero => exact (ne hit).elim
  | succ k =>
    have eq := (H.cost_end hi hit hk.le).1
    rw [Function.iterate_succ_apply, ← H.same _ hi ne] at hit
    have eq' := (H.cost_end (H.closed _ hi) hit (Nat.le_of_succ_le hk.le)).1
    change window _ _ _ _ _ + 1 = window _ _ _ _ _
    rw [window_add, window_add]
    exact (congrArg (· + 1) eq').trans ((cost_next f ne k).symm.trans eq.symm)

omit H in
theorem position_zero : position R f g i = 0 ↔ i = g i := by
  rw [position, window_add]
  by_cases eq : i = g i
  · exact iff_of_true (cost_root f eq _) eq
  refine iff_of_false ?_ eq
  change cost f g (2 ^ R) i ≠ 0
  rw [← Nat.sub_add_cancel (Nat.two_pow_pos R), cost_next f eq]
  exact Nat.succ_ne_zero _

theorem unique (hi : i < D) (hj : j < D) (hg : g i = g j)
    (hp : position R f g i = position R f g j) : i = j := by
  generalize hu : position R f g i = n at *
  induction n generalizing i j with
  | zero =>
    exact (position_zero.1 hu).trans (hg.trans (position_zero.1 hp.symm).symm)
  | succ n ih =>
    have ni : i ≠ g i := mt (position_zero (R := R) (f := f)).2 (by omega)
    have nj : j ≠ g j := mt (position_zero (R := R) (f := f)).2 (by omega)
    have ei := H.position_step hi ni
    have ej := H.position_step hj nj
    apply H.injective hi hj
    apply ih (H.closed _ hi) (H.closed _ hj)
    · rw [H.same _ hi ni, H.same _ hj nj, hg]
    · omega
    · omega

theorem earlier (hi : i < D) (le : j ≤ position R f g i) :
    ∃ a < D, g a = g i ∧ position R f g a = j := by
  induction le using Nat.decreasingInduction with
  | self => exact ⟨i, hi, rfl, rfl⟩
  | of_succ k _ ih =>
    obtain ⟨a, ha, he, hp⟩ := ih
    have ne : a ≠ g a := mt (position_zero (R := R) (f := f)).2 (by omega)
    exact ⟨f a, H.closed _ ha, (H.same _ ha ne).trans he,
      Nat.succ.inj ((H.position_step ha ne).trans hp)⟩

omit H in
open Classical in
/-- Logical inverse for the proof. The machine computes anchors directly. -/
noncomputable def locate (D R : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : ℕ :=
  if h : ∃ i < D, g i = a ∧ position R f g i = b then h.choose else D

theorem locate_self (hi : i < D) :
    locate D R f g (g i) (position R f g i) = i := by
  have h : ∃ j < D, g j = g i ∧ position R f g j = position R f g i := ⟨i, hi, rfl, rfl⟩
  rw [locate, dite_eq_left h]
  exact H.unique h.choose_spec.1 hi h.choose_spec.2.1 h.choose_spec.2.2

omit H in
theorem locate_eq (ha : locate D R f g i j < D) :
    g (locate D R f g i j) = i ∧ position R f g (locate D R f g i j) = j := by
  unfold locate at *
  split at ha
  · rename_i e
    rw [dite_eq_left e]
    exact e.choose_spec.2
  exact (lt_irrefl _ ha).elim

theorem absent (ha : D ≤ locate D R f g i j) (hk : j ≤ k) :
    locate D R f g i k = D := by
  rw [locate]
  split
  · rename_i he
    obtain ⟨a, hl, hg, hp⟩ := he
    obtain ⟨b, hb, hg', hp'⟩ := H.earlier hl (hk.trans hp.ge)
    rw [← hg, ← hg', ← hp', H.locate_self hb] at ha
    exact (ha.not_gt hb).elim
  · rfl

/-- Sort by a payload with ties broken by slot. -/
@[expose] noncomputable def layout (H : Segments D R f g) (v : ℕ → ℕ) : Layout D R where
  group := g
  pos := position R f g
  atPos := locate D R f g
  key := fun i => encode D R (v i) i
  bound := fun _ hi => H.position_lt hi
  lower := fun i hi => by
    have h := Nat.le_mul_of_pos_right (2 ^ R + v i) (Nat.zero_lt_of_lt hi)
    unfold encode
    omega
  decode := fun i hi => encode_mod hi _ _
  locate := fun _ hi => H.locate_self hi
  inverse := fun _ _ hi => locate_eq hi
  absent := fun _ _ he _ hk => H.absent he hk

theorem layout_backward (v : ℕ → ℕ) : (H.layout v).Backward f := by
  refine ⟨H.closed, fun i hi hp => ?_⟩
  have ne := mt (position_zero (R := R) (f := f)).2 (Nat.ne_of_gt hp)
  exact ⟨H.same _ hi ne, H.position_step hi ne⟩

end Segments

end Cslib.Algorithms.Cole.Segmented
