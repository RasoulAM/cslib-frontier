/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.HammingBound
public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Sphere packing in terms of code dimension

[GuruswamiRudraSudan2025, Theorems 1.6.2 and 1.7.2, pp. 19 and 21] state the Hamming
sphere-packing bound as an upper bound on dimension, the logarithm of code size.

## Main results

* `Cslib.Code.dimension_le_sub_logb_hammingVolume`: the general Hamming bound.
* `Cslib.Code.dimension_le_sub_logb_of_three_le_minDist`: the binary distance-three case.
* `Cslib.Code.not_perfect_radius_one_length_four`: the radius-one case of Exercise 1.17.
-/

public section

namespace Cslib.Code

open Finset

/-- The Hamming bound for an alphabet of size `q ≥ 2`, in dimension form
[GuruswamiRudraSudan2025, Theorem 1.7.2]. A lower bound `d` on the minimum distance
suffices. -/
theorem dimension_le_sub_logb_hammingVolume {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nontrivial α] {C : Finset (ι → α)} (hC : C.Nonempty)
    {d : ℕ} (hd : 0 < d) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → α))) :
    dimension (C : Set (ι → α)) ≤ (Fintype.card ι : ℝ) -
      Real.logb (Fintype.card α)
        (∑ j ∈ range ((d - 1) / 2 + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j :
          ℕ) := by
  let q := Fintype.card α
  let V : ℕ := ∑ j ∈ range ((d - 1) / 2 + 1), (Fintype.card ι).choose j * (q - 1) ^ j
  have hsep : 2 * (((d - 1) / 2 : ℕ) : ℕ∞) < minDist (C : Set (ι → α)) :=
    (by exact_mod_cast (by omega : 2 * ((d - 1) / 2) < d) :
      2 * (((d - 1) / 2 : ℕ) : ℕ∞) < (d : ℕ∞)).trans_le hmin
  have hpack : #C * V ≤ q ^ Fintype.card ι :=
    card_mul_sum_choose_le_of_two_mul_lt_minDist (fun _ => rfl) hsep
  have hV : 0 < V := by
    refine lt_of_lt_of_le Nat.zero_lt_one ?_
    have h0 : 0 ∈ range ((d - 1) / 2 + 1) := mem_range.mpr (by omega)
    simpa using single_le_sum
      (f := fun j => (Fintype.card ι).choose j * (q - 1) ^ j) (fun _ _ => Nat.zero_le _) h0
  have hq : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hcard : (0 : ℝ) < #C := by exact_mod_cast card_pos.mpr hC
  have hvol : (0 : ℝ) < V := by exact_mod_cast hV
  have hpack' : (#C : ℝ) * (V : ℝ) ≤ (q : ℝ) ^ Fintype.card ι := by exact_mod_cast hpack
  have hlog := Real.logb_le_logb_of_le hq (mul_pos hcard hvol) hpack'
  rw [Real.logb_mul hcard.ne' hvol.ne', Real.logb_pow, Real.logb_self_eq_one hq, mul_one] at hlog
  unfold dimension
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact le_sub_iff_add_le.mpr hlog

/-- A binary code of length `n` and distance at least three has dimension at most
`n - log₂ (n + 1)` [GuruswamiRudraSudan2025, Theorem 1.6.2]. -/
theorem dimension_le_sub_logb_of_three_le_minDist {n : ℕ} {C : Finset (Fin n → Bool)}
    (hC : C.Nonempty) (hd : 3 ≤ minDist (C : Set (Fin n → Bool))) :
    dimension (C : Set (Fin n → Bool)) ≤ n - Real.logb 2 (n + 1) := by
  simpa [Finset.sum_range_succ, add_comm] using
    dimension_le_sub_logb_hammingVolume hC (d := 3) (by decide) hd

/-- No binary length-four code with distance at least three covers every word at radius one
[GuruswamiRudraSudan2025, Exercise 1.17]. Radius zero is excluded: the full space has
distance one and is perfect at radius zero. -/
theorem not_perfect_radius_one_length_four {C : Finset (Fin 4 → Bool)}
    (hd : 3 ≤ minDist (C : Set (Fin 4 → Bool))) :
    ¬∀ y : Fin 4 → Bool, ∃ x ∈ C, hammingDist x y ≤ 1 := by
  classical
  intro hcover
  have hsep : 2 * ((1 : ℕ) : ℕ∞) < minDist (C : Set (Fin 4 → Bool)) :=
    (by decide : 2 * ((1 : ℕ) : ℕ∞) < 3).trans_le hd
  have heq := (card_mul_card_filter_hammingDist_le_eq_prod_iff hsep (fun _ => false)).mpr hcover
  rw [card_filter_hammingDist_le_one (q := 2) (fun _ => rfl)] at heq
  norm_num [Finset.prod_const] at heq
  omega

end Cslib.Code
