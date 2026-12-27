/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Defs
import CslibFrontier.Foundations.Data.Finset.Rank
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-!
# Rounding the times of a strategy

Finitely many times can be replaced by multiples of `1 / R` so that the same constraints with
integer bounds hold, if `R` is large enough. The rounding keeps the integer part of every time, and
replaces the fractional parts by their ranks.

## Main definitions

* `IsRounding`: a function that rounds the times in a finite set.

## Main results

* `exists_isRounding`: there is one if `R` is at least the number of times.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

variable {K : Type*} [LinearOrder K] [CommRing K] [IsStrictOrderedRing K]

/-- Finitely many values with integer parts can be replaced by integers. -/
private theorem exists_round (S : Finset K) (hS : ∀ v ∈ S, ∃ a : ℤ, (a : K) ≤ v ∧ v < a + 1)
    {R : ℕ} (hR : S.card ≤ R) : ∃ φ : K → ℤ, ∀ v ∈ S, ∀ w ∈ S, ∀ δ : ℤ,
      v ≤ w + δ ↔ φ v ≤ φ w + δ * R := by
  classical
  choose! a ha ha' using hS
  -- the fractional parts
  let C := S.image fun v => v - a v
  have hC : (C.card : ℤ) ≤ R := by exact_mod_cast Finset.card_image_le.trans hR
  refine ⟨fun v => a v * R + C.orderedRank (v - a v), fun v hv w hw δ => ?_⟩
  have hcv : v - a v ∈ C := Finset.mem_image_of_mem _ hv
  have hcw : w - a w ∈ C := Finset.mem_image_of_mem _ hw
  have hlt {c : K} (hc : c ∈ C) : (C.orderedRank c : ℤ) < C.card := by
    exact_mod_cast Finset.mem_range.mp (C.image_orderedRank ▸ Finset.mem_image_of_mem _ hc)
  have h1 := hlt hcv
  have h2 := hlt hcw
  have h5 := ha v hv
  have h6 := ha' v hv
  have h7 := ha w hw
  have h8 := ha' w hw
  rcases lt_trichotomy (a v) (a w + δ) with h | h | h
  · have hk : (a v : K) + 1 ≤ a w + δ := by exact_mod_cast h
    exact iff_of_true (by linarith) (by nlinarith)
  · have hk : (a v : K) = a w + δ := by exact_mod_cast h
    rw [show a v * R + C.orderedRank (v - a v) ≤ a w * R + C.orderedRank (w - a w) + δ * R ↔
      (C.orderedRank (v - a v) : ℤ) ≤ C.orderedRank (w - a w) by
        rw [h]; constructor <;> intro <;> linarith, Nat.cast_le,
      C.orderedRank_strictMonoOn.le_iff_le hcv hcw]
    constructor <;> intro <;> linarith
  · have hk : (a w : K) + δ + 1 ≤ a v := by exact_mod_cast h
    exact iff_of_false (by linarith) (by nlinarith)

/-- Bounded values have integer parts, also if the order is not archimedean. -/
private theorem exists_floor {v : K} (h0 : 0 ≤ v) {H : ℕ} (hH : v ≤ H) :
    ∃ a : ℤ, (a : K) ≤ v ∧ v < a + 1 := by
  induction H with
  | zero => exact ⟨0, by simpa using h0, by simp at hH ⊢; linarith⟩
  | succ H ih =>
    rcases le_total v H with h | h
    · exact ih h
    · rcases hH.lt_or_eq with h' | h'
      · exact ⟨H, by exact_mod_cast h, by exact_mod_cast h'⟩
      · exact ⟨H + 1, by simp [h'], by simp [h']⟩

/-- `f` replaces the values in `S` by natural numbers in units of `1 / R`. -/
structure IsRounding (S : Finset K) (B R : ℕ) (f : K → ℕ) : Prop where
  /-- `0` stays `0`. -/
  zero : f 0 = 0
  /-- The values are at most `B`. -/
  le : ∀ v ∈ S, f v ≤ B * R
  /-- The same constraints with integer bounds hold. -/
  le_iff : ∀ v ∈ S, ∀ w ∈ S, ∀ δ : ℤ, v ≤ w + δ ↔ (f v : ℤ) ≤ f w + δ * R

omit [IsStrictOrderedRing K] in
/-- The order stays the same. -/
theorem IsRounding.lt_iff {S : Finset K} {B R : ℕ} {f : K → ℕ} (h : IsRounding S B R f)
    {v w : K} (hv : v ∈ S) (hw : w ∈ S) : f v < f w ↔ v < w := by
  have := h.le_iff w hw v hv 0
  simp only [Int.cast_zero, add_zero, zero_mul, Nat.cast_le] at this
  rw [← not_le, ← not_le, this]

/-- Finitely many values between `0` and `B` can be rounded in units of `1 / R`, if there are at
most `R` of them, including `0`. -/
theorem exists_isRounding (S : Finset K) {B R : ℕ} (hS : ∀ v ∈ S, 0 ≤ v ∧ v ≤ B)
    (hR : (insert 0 S).card ≤ R) : ∃ f, IsRounding S B R f := by
  have hS' : ∀ v ∈ insert 0 S, 0 ≤ v ∧ v ≤ B := by simpa using hS
  obtain ⟨φ, hφ⟩ := exists_round (insert 0 S)
    (fun v hv => exists_floor (hS' v hv).1 (hS' v hv).2) hR
  have h0 : (0 : K) ∈ insert 0 S := Finset.mem_insert_self _ _
  have hge : ∀ v ∈ insert 0 S, φ 0 ≤ φ v := fun v hv => by
    simpa using (hφ 0 h0 v hv 0).mp (by simpa using (hS' v hv).1)
  refine ⟨fun v => (φ v - φ 0).toNat, by simp, fun v hv => ?_, fun v hv w hw δ => ?_⟩
  · have := (hφ v (Finset.mem_insert_of_mem hv) 0 h0 B).mp (by simpa using (hS v hv).2)
    rw [Int.toNat_le]
    push_cast at this ⊢
    linarith
  · have hv := Finset.mem_insert_of_mem (b := (0 : K)) hv
    have hw := Finset.mem_insert_of_mem (b := (0 : K)) hw
    rw [hφ v hv w hw δ, Int.toNat_of_nonneg (sub_nonneg.mpr (hge v hv)),
      Int.toNat_of_nonneg (sub_nonneg.mpr (hge w hw))]
    constructor <;> intro <;> linarith

end Cslib.Algorithms.TemporalNetworks
