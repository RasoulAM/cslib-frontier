/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Order.Field
import CslibFrontier.Foundations.Combinatorics.BalancedIntegerSquares
import CslibFrontier.Foundations.Data.Code.JohnsonConstructions
import CslibFrontier.Foundations.Data.Code.Plotkin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer-refined Johnson bound

The column frequencies in a finite code are integers. Affine lower
bounds for their squares yield the refined Johnson bound.
-/

public section

namespace Cslib.Code

open Finset

/-- The refined Johnson function [Roth2006], Problem 4.27, pp. 129–131,
for code size `M`, alphabet size `q`, and relative radius `θ`. -/
@[expose] noncomputable def refinedJohnsonBound (M q : ℕ) (θ : ℝ) : ℝ :=
  let x := (M : ℝ) * θ
  let ρ : ℝ := (⌈x⌉ : ℤ)
  let σ : ℝ := (⌈x / ((q : ℝ) - 1)⌉ : ℤ)
  (((M : ℝ) - ρ - σ + 1) * x + ρ * (ρ - 1) / 2 +
    ((q : ℝ) - 1) * σ * (σ - 1) / 2) / ((M : ℝ) * ((M : ℝ) - 1) / 2)

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

/-- Summing over the coordinates the integrality bounds `(N - ρ) * (N - ρ + 1) ≥ 0` for the number
`N` of words of `C` that differ from `w`, and their analogues with `σ` for the other symbols,
bounds the distances within `C` by the distances to `w`, for all integers `ρ` and `σ`. -/
theorem sum_pair_hammingDist_le_affine
    (C : Finset (ι → A)) (w : ι → A) (ρ σ : ℤ) :
    (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) ≤
      2 * ((C.card : ℝ) - ρ - σ + 1) * (∑ x ∈ C, (hammingDist x w : ℝ)) +
      Fintype.card ι * ((ρ : ℝ) * (ρ - 1) + ((Fintype.card A : ℝ) - 1) * σ * (σ - 1)) := by
  classical
  let M : ℝ := C.card
  let q : ℝ := Fintype.card A
  let N (i : ι) : ℕ := #{x ∈ C | x i ≠ w i}
  let f (i : ι) (a : A) : ℕ := #{x ∈ C | x i = a}
  have hM (i : ι) : (f i (w i) : ℝ) = M - N i := by
    have h := card_filter_add_card_filter_not (s := C) (fun x => x i = w i)
    have hn : f i (w i) + N i = C.card := h
    have hc : (f i (w i) : ℝ) + N i = (C.card : ℝ) := by exact_mod_cast hn
    change (f i (w i) : ℝ) + N i = M at hc
    linarith
  have hf (i : ι) : (∑ a ∈ univ.erase (w i), (f i a : ℝ)) = N i := by
    have hn : ∑ a : A, f i a = C.card :=
      (card_eq_sum_card_fiberwise (s := C) (t := (univ : Finset A))
        (f := fun x => x i) (fun _ _ => mem_univ _)).symm
    have h : (∑ a : A, (f i a : ℝ)) = (C.card : ℝ) := by exact_mod_cast hn
    change (∑ a : A, (f i a : ℝ)) = M at h
    rw [← add_sum_erase _ _ (mem_univ (w i)), hM] at h
    linarith
  have hcard (i : ι) : ((univ.erase (w i)).card : ℝ) = q - 1 := by
    rw [card_erase_of_mem (mem_univ (w i)), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨w i⟩), Nat.cast_one]
  have hσ (i : ι) : (2 * (σ : ℝ) - 1) * N i - (q - 1) * σ * (σ - 1) ≤
      ∑ a ∈ univ.erase (w i), (f i a : ℝ) ^ 2 := by
    have h := sum_le_sum (s := univ.erase (w i)) fun a _ =>
      Cslib.ForMathlib.affine_le_int_sq (f i a : ℤ) σ
    simp only [Int.cast_natCast, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      hf, hcard] at h
    linarith
  have hcol (i : ι) : M ^ 2 - (∑ a : A, (f i a : ℝ) ^ 2) ≤
      2 * (M - ρ - σ + 1) * N i + ((ρ : ℝ) * (ρ - 1) + (q - 1) * σ * (σ - 1)) := by
    rw [← add_sum_erase _ _ (mem_univ (w i)), hM]
    have hρ := Cslib.ForMathlib.affine_le_int_sq (N i : ℤ) ρ
    push_cast at hρ
    nlinarith only [hρ, hσ i]
  have hsumN : (∑ i, (N i : ℝ)) = ∑ x ∈ C, (hammingDist x w : ℝ) := by
    exact_mod_cast (show (∑ i, N i) = ∑ x ∈ C, hammingDist x w by
      simp only [N, hammingDist, card_filter, sum_comm (s := univ) (t := C)])
  have hdist : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) =
      ∑ i, (M ^ 2 - (∑ a : A, (f i a : ℝ) ^ 2)) := by
    have hn := sum_dist_add_sum_column_card_sq (C := C) (T := (univ : Finset ι))
      (fun _ _ _ _ i hi => False.elim (hi (mem_univ i)))
    rw [card_univ] at hn
    have hr : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) + ∑ i, ∑ a : A, (f i a : ℝ) ^ 2 =
        (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by exact_mod_cast hn
    change _ = (Fintype.card ι : ℝ) * M ^ 2 at hr
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith only [hr]
  rw [hdist]
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hcol i)
  rw [sum_add_distrib, ← mul_sum, hsumN, sum_const, card_univ, nsmul_eq_mul] at h
  exact h

/-- Roth's refined Johnson upper bound, Problem 4.27(2), p. 130, with the
blocklength multiplied through. Every codeword is within relative radius
`θ` of the center `w`. -/
theorem le_card_mul_refinedJohnsonBound {C : Finset (ι → A)} (hM : 1 < C.card)
    {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → A)))
    (w : ι → A) {θ : ℝ} (hθ : θ ≤ 1 - 1 / Fintype.card A)
    (hw : ∀ x ∈ C, (hammingDist x w : ℝ) ≤ Fintype.card ι * θ) :
    (d : ℝ) ≤ Fintype.card ι * refinedJohnsonBound C.card (Fintype.card A) θ := by
  classical
  obtain ⟨a, -, b, -, hab⟩ := one_lt_card.mp hM
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  let M : ℝ := C.card
  let q : ℝ := Fintype.card A
  let x := M * θ
  let ρ : ℤ := ⌈x⌉
  let σ : ℤ := ⌈x / (q - 1)⌉
  have hM' : 1 < M := Nat.one_lt_cast.mpr hM
  have hq' : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card_iff.mpr ⟨a i, b i, hi⟩)
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq'
  have hθ' : θ * q ≤ q - 1 := by
    have h := mul_le_mul_of_nonneg_right hθ hq0.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hq0.ne'] at h
  have hx : x + x / (q - 1) ≤ M := by
    have ht := mul_le_mul_of_nonneg_left hθ' (zero_le_one.trans hM'.le)
    have hd' : x / (q - 1) ≤ M - x := by
      apply (div_le_iff₀ hq1).mpr
      dsimp only [x]
      nlinarith only [ht]
    linarith only [hd']
  have hsInt : ρ + σ ≤ (C.card : ℤ) + 1 := by
    have h2 : ⌈x + x / (q - 1)⌉ ≤ (C.card : ℤ) :=
      Int.ceil_le.mpr (by simpa only [Int.cast_natCast] using hx)
    exact (Int.ceil_add_ceil_le x (x / (q - 1))).trans (by omega)
  have hs : 0 ≤ M - ρ - σ + 1 := by
    have hs' := (Int.cast_le (R := ℝ)).mpr hsInt
    push_cast at hs'
    change (ρ : ℝ) + σ ≤ M + 1 at hs'
    linarith
  have hsum : (∑ a ∈ C, (hammingDist a w : ℝ)) ≤ Fintype.card ι * x := by
    simpa only [x, M, sum_const, nsmul_eq_mul, mul_left_comm] using sum_le_sum hw
  have hlo := card_mul_card_sub_one_mul_le_sum_sum_hammingDist hd
  have hlo' : M * (M - 1) * d ≤ ∑ a ∈ C, ∑ b ∈ C, (hammingDist a b : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlo
    push_cast [Nat.cast_sub (Nat.one_le_of_lt hM)] at h
    exact h
  have hm0 : 0 ≤ 2 * (M - ρ - σ + 1) := mul_nonneg (by norm_num) hs
  have hbound := (hlo'.trans (sum_pair_hammingDist_le_affine C w ρ σ)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hsum hm0) _)
  have hm : 0 < M * (M - 1) / 2 := by positivity
  let B := (M - ρ - σ + 1) * x + (ρ : ℝ) * (ρ - 1) / 2 + (q - 1) * σ * (σ - 1) / 2
  change (d : ℝ) ≤ Fintype.card ι * (B / (M * (M - 1) / 2))
  rw [← mul_div_assoc (Fintype.card ι : ℝ) B, le_div_iff₀ hm]
  dsimp only [B]
  nlinarith only [hbound]

/-- At an integral balanced radius, the refined Johnson function reduces to the
ordinary Johnson expression, [Roth2006], Problem 4.27(3), p. 130. -/
theorem refinedJohnsonBound_eq_of_mul_eq {M q : ℕ} (hM : 1 < M) (hq : 1 < q)
    {θ : ℝ} {z : ℤ} (hz : (M : ℝ) * θ = ((q : ℝ) - 1) * z) :
    refinedJohnsonBound M q θ = (M : ℝ) / (M - 1) *
      (2 * θ - (q : ℝ) / (q - 1) * θ ^ 2) := by
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : ((q : ℝ) - 1) ≠ 0 := ne_of_gt (sub_pos.mpr hq')
  have hc : (⌈(M : ℝ) * θ⌉ : ℝ) = (M : ℝ) * θ := by
    rw [hz, show ((q : ℝ) - 1) * z = (((q : ℤ) - 1) * z : ℤ) by push_cast; rfl,
      Int.ceil_intCast]
  have hs : (⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉ : ℝ) = z := by
    rw [hz, mul_comm, mul_div_cancel_right₀ _ hq1, Int.ceil_intCast]
  simp only [refinedJohnsonBound, hc, hs]
  have hz' : (z : ℝ) = (M : ℝ) * θ / ((q : ℝ) - 1) :=
    (eq_div_iff hq1).mpr (by linarith only [hz])
  rw [hz']
  field_simp [ne_of_gt (show 0 < (M : ℝ) by positivity), ne_of_gt (sub_pos.mpr hM'), hq1]
  ring

open Finset Set

private theorem sum_range_natCast_mul_two (r : ℕ) :
    (∑ j ∈ range r, (j : ℝ)) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
  cases r with
  | zero => simp
  | succ r =>
    have h := congrArg (fun t : ℕ => (t : ℝ)) (sum_range_id_mul_two (r + 1))
    push_cast [Nat.cast_sub (by omega : 1 ≤ r + 1)] at h
    simpa only [Nat.cast_succ, add_sub_cancel_right] using h

private theorem sum_hinge_on_cell {N r : ℕ} (hrN : r ≤ N) {x : ℝ}
    (hlo : (r : ℝ) - 1 ≤ x) (hhi : x ≤ r) :
    (∑ j ∈ range N, max 0 (x - j)) = (r : ℝ) * x - (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  have htrim := sum_subset (f := fun j : ℕ => max 0 (x - j)) (range_mono hrN)
    (by
      intro j _ hj
      have hrj : (r : ℝ) ≤ j := by exact_mod_cast le_of_not_gt (fun h => hj (mem_range.mpr h))
      exact max_eq_left (sub_nonpos.mpr (hhi.trans hrj)))
  have hsum := sum_range_natCast_mul_two r
  have hterm (j : ℕ) (hj : j ∈ range r) : max 0 (x - j) = x - j := by
    have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast mem_range.mp hj
    exact max_eq_right (sub_nonneg.mpr (by linarith))
  rw [← htrim, sum_congr rfl hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

private theorem sum_hinge_eq {N : ℕ} {x : ℝ} (hx₀ : 0 ≤ x) (hxN : x ≤ N) :
    (∑ j ∈ range N, max 0 (x - j)) =
      (⌈x⌉ : ℤ) * x - (⌈x⌉ : ℤ) * ((⌈x⌉ : ℤ) - 1) / 2 := by
  have hc : (↑⌈x⌉₊ : ℤ) = ⌈x⌉ := Int.natCast_ceil_eq_ceil hx₀
  rw [← hc]
  push_cast
  exact sum_hinge_on_cell (Nat.ceil_le.mpr hxN)
    (by linarith [Nat.ceil_lt_add_one hx₀]) (Nat.le_ceil _)

private theorem refinedJohnsonBound_eq_hinges {M q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    refinedJohnsonBound M q θ =
      (((M : ℝ) + 1) * ((M : ℝ) * θ) -
        (∑ j ∈ range M, max 0 ((M : ℝ) * θ - j)) -
        ((q : ℝ) - 1) * (∑ j ∈ range M, max 0 ((M : ℝ) * θ / ((q : ℝ) - 1) - j))) /
      ((M : ℝ) * ((M : ℝ) - 1) / 2) := by
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  have hx₀ : 0 ≤ (M : ℝ) * θ := mul_nonneg hM hθ.1
  have hxM : (M : ℝ) * θ ≤ M := mul_le_of_le_one_right hM hθ.2
  have hy₀ : 0 ≤ (M : ℝ) * θ / ((q : ℝ) - 1) := div_nonneg hx₀ hden.le
  have hyM : (M : ℝ) * θ / ((q : ℝ) - 1) ≤ M :=
    (div_le_iff₀ hden).mpr (hxM.trans (le_mul_of_one_le_right hM (by linarith)))
  rw [sum_hinge_eq hx₀ hxM, sum_hinge_eq hy₀ hyM]
  unfold refinedJohnsonBound
  field_simp
  ring

/-- Roth's refined Johnson bound is continuous on its defining interval. -/
theorem continuousOn_refinedJohnsonBound (M : ℕ) {q : ℕ} (hq : 1 < q) :
    ContinuousOn (refinedJohnsonBound M q) (Icc (0 : ℝ) 1) := by
  apply ContinuousOn.congr _ (fun θ hθ => refinedJohnsonBound_eq_hinges hq hθ)
  apply Continuous.continuousOn
  fun_prop

private theorem sum_hinge_convex (M : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => ∑ j ∈ range M, max 0 (x - j)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => max_le ?_ ?_
  · positivity
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (x - j)) ha
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right 0 (y - j)) hb
    have h : (a + b) * (j : ℝ) = j := by rw [hab, one_mul]
    nlinarith only [h, h₁, h₂]

/-- Roth's refined Johnson bound is concave on its defining interval. -/
theorem concaveOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (refinedJohnsonBound M q) := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (M : ℝ) * ((M : ℝ) - 1) / 2 := by positivity
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  rw [refinedJohnsonBound_eq_hinges hq hx, refinedJohnsonBound_eq_hinges hq hy,
    refinedJohnsonBound_eq_hinges hq hz]
  have h := (sum_hinge_convex M).2 (mem_univ ((M : ℝ) * x)) (mem_univ ((M : ℝ) * y)) ha hb hab
  have h' := (sum_hinge_convex M).2 (mem_univ ((M : ℝ) * x / ((q : ℝ) - 1)))
    (mem_univ ((M : ℝ) * y / ((q : ℝ) - 1))) ha hb hab
  simp only [smul_eq_mul] at h h' ⊢
  rw [show a * ((M : ℝ) * x) + b * ((M : ℝ) * y) = (M : ℝ) * (a * x + b * y) by ring] at h
  rw [show a * ((M : ℝ) * x / ((q : ℝ) - 1)) + b * ((M : ℝ) * y / ((q : ℝ) - 1)) =
    (M : ℝ) * (a * x + b * y) / ((q : ℝ) - 1) by ring] at h'
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hden]
  nlinarith only [h, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq'.le)]

/-- The affine function `J_{r,s}(M, θ, q)` of [Roth2006], Problem 9.9, p. 293. The refined Johnson
function is the one with `r = ⌈M * θ⌉` and `s = ⌈M * θ / (q - 1)⌉`. -/
@[expose] noncomputable def johnsonAffine (M q r s : ℕ) (θ : ℝ) : ℝ :=
  (((M : ℝ) - r - s + 1) * ((M : ℝ) * θ) +
    (r : ℝ) * ((r : ℝ) - 1) / 2 + ((q : ℝ) - 1) * s * ((s : ℝ) - 1) / 2) /
    ((M : ℝ) * ((M : ℝ) - 1) / 2)

private theorem refinedJohnsonBound_eq_johnsonAffine {M q r s : ℕ} (hq : 1 < q)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ M) (hs : s ≤ M)
    (hx : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ))
    (hy : (M : ℝ) * θ / ((q : ℝ) - 1) ∈ Icc ((s : ℝ) - 1) (s : ℝ)) :
    refinedJohnsonBound M q θ = johnsonAffine M q r s θ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [refinedJohnsonBound_eq_hinges hq hθ, sum_hinge_on_cell hr hx.1 hx.2,
    sum_hinge_on_cell hs hy.1 hy.2]
  unfold johnsonAffine
  field_simp
  ring

private theorem mem_johnsonSubcell {q r : ℕ} (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Icc ((r : ℝ) - 1) (r : ℝ)) :
    x / ((q : ℝ) - 1) ∈ Icc ((⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ : ℝ) - 1)
      (⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ : ℝ) := by
  let s := ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
  have hr0 : 0 ≤ (r : ℝ) / ((q : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hden.le
  refine ⟨?_, (div_le_div_of_nonneg_right hx.2 hden.le).trans (Nat.le_ceil _)⟩
  apply (le_div_iff₀ hden).2
  have hlt : ((s : ℝ) - 1) * ((q : ℝ) - 1) < r := by
    have h := Nat.ceil_lt_add_one hr0
    exact (lt_div_iff₀ hden).1 (by dsimp only [s]; linarith)
  have hZ : ((s : ℤ) - 1) * ((q : ℤ) - 1) < r := by exact_mod_cast hlt
  have hZ' : ((s : ℤ) - 1) * ((q : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
  exact (show ((s : ℝ) - 1) * ((q : ℝ) - 1) ≤ (r : ℝ) - 1 by exact_mod_cast hZ').trans hx.1

private theorem johnsonSubcell_index_le {q r : ℕ} (hq : 1 < q) :
    ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ ≤ r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Nat.ceil_le.mpr
    ((div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))

private theorem refinedJohnsonBound_eq_johnsonAffine_on_cell {M q r : ℕ} (hM : 0 < M)
    (hq : 1 < q) (hr₀ : 1 ≤ r) (hr : r ≤ M)
    {θ : ℝ} (hθ : θ ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M)) :
    refinedJohnsonBound M q θ = johnsonAffine M q r ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ θ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hr₀' : (1 : ℝ) ≤ r := by exact_mod_cast hr₀
  have hx : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ) :=
    ⟨by simpa only [mul_comm θ] using (div_le_iff₀ hM').mp hθ.1,
      by simpa only [mul_comm θ] using (le_div_iff₀ hM').mp hθ.2⟩
  have hy : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg (sub_nonneg.mpr hr₀') hM'.le).trans hθ.1,
      hθ.2.trans ((div_le_one hM').mpr (Nat.cast_le.mpr hr))⟩
  exact refinedJohnsonBound_eq_johnsonAffine hq hy hr
    ((johnsonSubcell_index_le hq).trans hr) hx (mem_johnsonSubcell hq hx)

private theorem johnsonAffine_sub {M q r s : ℕ} (hM : 1 < M) (x y : ℝ) :
    johnsonAffine M q r s y - johnsonAffine M q r s x =
      2 * (1 - ((r : ℝ) + s - 2) / ((M : ℝ) - 1)) * (y - x) := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  unfold johnsonAffine
  field_simp [ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans hM'), ne_of_gt (sub_pos.mpr hM')]
  ring

/-- On each closed cell of width 1/M, Roth's refined Johnson bound is affine
with the stated slope [Roth2006], Problem 4.27(4b), p. 131. The ceiling in
the slope combines the two ceilings of the definition. -/
theorem refinedJohnsonBound_sub_of_mem_cell {M q r : ℕ} (hM : 1 < M) (hq : 1 < q)
    (hr₀ : 1 ≤ r) (hr : r ≤ M) {x y : ℝ}
    (hx : x ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M))
    (hy : y ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M)) :
    refinedJohnsonBound M q y - refinedJohnsonBound M q x =
      2 * (1 - (((⌈(r : ℝ) * q / ((q : ℝ) - 1)⌉ : ℤ) : ℝ) - 2) / ((M : ℝ) - 1)) *
        (y - x) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : (r : ℝ) * q / ((q : ℝ) - 1) = (r : ℝ) / ((q : ℝ) - 1) + r := by
    field_simp
    ring
  rw [refinedJohnsonBound_eq_johnsonAffine_on_cell (by omega : 0 < M) hq hr₀ hr hy,
    refinedJohnsonBound_eq_johnsonAffine_on_cell (by omega : 0 < M) hq hr₀ hr hx,
    johnsonAffine_sub hM, hc, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast,
    ← Int.natCast_ceil_eq_ceil (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq'.le)),
    Int.cast_natCast]
  ring

private theorem ceil_affine_le (x : ℝ) (r : ℕ) :
    (⌈x⌉ : ℝ) * (⌈x⌉ - 1) / 2 - ⌈x⌉ * x ≤ r * (r - 1) / 2 - r * x := by
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  rcases lt_trichotomy (r : ℤ) ⌈x⌉ with h | h | h
  · have h' : (r : ℝ) + 1 ≤ ⌈x⌉ := by exact_mod_cast h
    nlinarith
  · rw [← h, Int.cast_natCast]
  · have h' : (⌈x⌉ : ℝ) + 1 ≤ r := by exact_mod_cast h
    nlinarith

/-- The refined Johnson function is a lower bound of every `johnsonAffine M q r s`, [Roth2006],
Problem 9.9(2), p. 294. -/
theorem refinedJohnsonBound_le_johnsonAffine {M q : ℕ} (hq : 1 < q) (r s : ℕ)
    (θ : ℝ) : refinedJohnsonBound M q θ ≤ johnsonAffine M q r s θ := by
  have hq' : (0 : ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  have h1 := ceil_affine_le (M * θ) r
  have h2 := mul_le_mul_of_nonneg_left (ceil_affine_le (M * θ / (q - 1)) s) hq'.le
  have e (a : ℝ) : (q - 1 : ℝ) * (a * (a - 1) / 2 - a * (M * θ / (q - 1))) =
      (q - 1) * a * (a - 1) / 2 - a * (M * θ) := by field_simp
  rw [e, e] at h2
  simp only [refinedJohnsonBound, johnsonAffine]
  refine div_le_div_of_nonneg_right (by linarith) ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

/-- The refined Johnson function is the `johnsonAffine` whose indices are the two ceilings of its
definition. -/
theorem refinedJohnsonBound_eq_johnsonAffine_ceil {M q : ℕ} (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    refinedJohnsonBound M q θ =
      johnsonAffine M q ⌈(M : ℝ) * θ⌉₊ ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ θ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : 0 ≤ (M : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ
  have hy : 0 ≤ (M : ℝ) * θ / ((q : ℝ) - 1) := div_nonneg hx (sub_nonneg.mpr hq'.le)
  unfold refinedJohnsonBound johnsonAffine
  dsimp only
  rw [← Int.natCast_ceil_eq_ceil hx, ← Int.natCast_ceil_eq_ceil hy]
  push_cast
  rfl

private theorem refinedJohnsonCeil_le {M q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : θ ≤ 1) :
    ⌈(M : ℝ) * θ⌉₊ ≤ M ∧ ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ ≤ M := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hx : (M : ℝ) * θ ≤ M := mul_le_of_le_one_right hM hθ
  exact ⟨Nat.ceil_le.mpr hx, Nat.ceil_le.mpr
    ((div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
      (hx.trans (le_mul_of_one_le_right hM (by linarith))))⟩

/-- If `M * θ ≤ M - c` for some `c` with `c ≤ M ≤ c * q`, then the two ceilings of the refined
Johnson function add up to at most `M`. With `c = ⌈M / q⌉` this is the range up to the plateau. -/
theorem ceil_mul_add_ceil_mul_div_le {M q c : ℕ} (hcM : c ≤ M) (hc : M ≤ c * q) {θ : ℝ}
    (hθ : (M : ℝ) * θ ≤ M - c) :
    ⌈(M : ℝ) * θ⌉₊ + ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ ≤ M := by
  have hr : ⌈(M : ℝ) * θ⌉₊ ≤ M - c := Nat.ceil_le.mpr (by rwa [Nat.cast_sub hcM])
  have hs : ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ ≤ c := by
    rcases le_or_gt q 1 with hq | hq
    · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
      · obtain rfl : M = 0 := by omega
        simp
      · simp
    refine Nat.ceil_le.mpr ((div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hq))).mpr ?_)
    have : (M : ℝ) ≤ c * q := by exact_mod_cast hc
    linarith
  omega

/-- The refined Johnson function is strictly increasing below the left endpoint
of the plateau specified in Roth's Problem 4.27(4). -/
theorem strictMonoOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    StrictMonoOn (refinedJohnsonBound M q)
      (Ioo 0 (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)) := by
  intro x hx y hy hxy
  let c := ⌈(M : ℝ) / q⌉₊
  let r := ⌈(M : ℝ) * y⌉₊
  let s := ⌈(M : ℝ) * y / ((q : ℝ) - 1)⌉₊
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hMθ : (M : ℝ) * y < M - c := by
    calc
      _ < (M : ℝ) * (1 - (c : ℝ) / M) := mul_lt_mul_of_pos_left hy.2 hM0
      _ = _ := by field_simp
  have hcM : c ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith [mul_nonneg hM0.le hy.1.le]
  have hrsM : r + s ≤ M := ceil_mul_add_ceil_mul_div_le hcM
    (by exact_mod_cast (div_le_iff₀ hq0).mp (Nat.le_ceil ((M : ℝ) / q))) hMθ.le
  have hy' : y ∈ Icc (0 : ℝ) 1 :=
    ⟨hy.1.le, hy.2.le.trans (sub_le_self _ (by positivity))⟩
  rw [refinedJohnsonBound_eq_johnsonAffine_ceil hq hy.1.le]
  change _ < johnsonAffine M q r s y
  refine (refinedJohnsonBound_le_johnsonAffine hq r s x).trans_lt ?_
  apply sub_pos.mp
  rw [johnsonAffine_sub hM]
  have hrs : (r : ℝ) + s ≤ M := by
    exact_mod_cast hrsM
  apply mul_pos _ (sub_pos.mpr hxy)
  apply mul_pos (by norm_num)
  exact sub_pos.mpr ((div_lt_one (sub_pos.mpr hM')).mpr (by linarith))

/-- The refined Johnson function is strictly decreasing above the right
endpoint of the plateau specified in Roth's Problem 4.27(4). -/
theorem strictAntiOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    StrictAntiOn (refinedJohnsonBound M q)
      (Ioo (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M) 1) := by
  intro x hx y hy hxy
  let f := ⌊(M : ℝ) / q⌋₊
  let r := ⌈(M : ℝ) * x⌉₊
  let s := ⌈(M : ℝ) * x / ((q : ℝ) - 1)⌉₊
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hMθ : (M : ℝ) - f < (M : ℝ) * x := by
    calc
      _ = (M : ℝ) * (1 - (f : ℝ) / M) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hx.1 hM0
  have hf₀ : 0 ≤ (M : ℝ) / q := by positivity
  have hf : (f : ℝ) * q ≤ M := (le_div_iff₀ hq0).mp (Nat.floor_le hf₀)
  have hfM : (f : ℝ) ≤ M := (le_mul_of_one_le_right (Nat.cast_nonneg _) hq'.le).trans hf
  have hr : M - f < r := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sub (Nat.cast_le.mp hfM)]
    exact hMθ.trans_le (Nat.le_ceil _)
  have hs : f < s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine ((lt_div_iff₀ (sub_pos.mpr hq')).mpr ?_).trans_le (Nat.le_ceil _)
    linarith
  have hx' : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(sub_nonneg.mpr ((div_le_one hM0).mpr hfM)).trans hx.1.le, hx.2.le⟩
  rw [refinedJohnsonBound_eq_johnsonAffine_ceil hq hx'.1]
  refine (refinedJohnsonBound_le_johnsonAffine hq r s y).trans_lt ?_
  apply sub_neg.mp
  rw [johnsonAffine_sub hM]
  have hrs : (M : ℝ) + 2 ≤ (r : ℝ) + s := by
    exact_mod_cast (by have := (Nat.cast_le (α := ℝ)).mp hfM; omega : M + 2 ≤ r + s)
  apply mul_neg_of_neg_of_pos _ (sub_pos.mpr hxy)
  apply mul_neg_of_pos_of_neg (by norm_num)
  exact sub_neg.mpr ((one_lt_div (sub_pos.mpr hM')).mpr (by linarith))

/-- The refined Johnson function is constant between the two rounded rate
thresholds of Roth's Problem 4.27(4). If the thresholds coincide, the open
interval is empty. -/
theorem refinedJohnsonBound_eq_of_mem_flat_interval {M q : ℕ} (hM : 1 < M) (hq : 1 < q)
    {x y : ℝ}
    (hx : x ∈ Ioo (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)
      (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M))
    (hy : y ∈ Ioo (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)
      (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M)) :
    refinedJohnsonBound M q x = refinedJohnsonBound M q y := by
  let f := ⌊(M : ℝ) / q⌋₊
  let c := ⌈(M : ℝ) / q⌉₊
  let r := M - f
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hf₀ : 0 ≤ (M : ℝ) / q := by positivity
  have hflo : (f : ℝ) ≤ (M : ℝ) / q := Nat.floor_le hf₀
  have hfhi : (M : ℝ) / q < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfc : f ≤ c := by
    exact_mod_cast hflo.trans (Nat.le_ceil ((M : ℝ) / q))
  have hfc' : c ≤ f + 1 := Nat.ceil_le.mpr (by push_cast; exact hfhi.le)
  change x ∈ Ioo (1 - (c : ℝ) / M) (1 - (f : ℝ) / M) at hx
  have hfne : f ≠ c := by
    intro h
    rw [h] at hx
    exact lt_asymm hx.1 hx.2
  have hceq : c = f + 1 := by omega
  have hceq' : (c : ℝ) = (f : ℝ) + 1 := by exact_mod_cast hceq
  have hflt : (f : ℝ) < (M : ℝ) / q := by
    refine lt_of_le_of_ne hflo ?_
    intro h
    have hh := congrArg Nat.ceil h
    rw [Nat.ceil_natCast] at hh
    exact hfne hh
  have hfM : f ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hflo.trans <| (div_le_self (Nat.cast_nonneg _) hq'.le)
  have hcM : c ≤ M := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) hq'.le)
  have hrcast : (r : ℝ) = (M : ℝ) - f := Nat.cast_sub hfM
  have hleft : (q : ℝ) * f + 1 ≤ M := by
    have h : q * f < M := by
      exact_mod_cast (by simpa [mul_comm] using (lt_div_iff₀ hq0).mp hflt :
        (q : ℝ) * f < M)
    exact_mod_cast Nat.succ_le_of_lt h
  have hright : (M : ℝ) + 1 ≤ (q : ℝ) * c := by
    have h : M < q * c := by
      exact_mod_cast (by simpa [mul_comm, hceq'] using (div_lt_iff₀ hq0).mp hfhi :
        (M : ℝ) < (q : ℝ) * c)
    exact_mod_cast Nat.succ_le_of_lt h
  have hl (θ : ℝ) (hθ : θ ∈ Ioo (1 - (c : ℝ) / M) (1 - (f : ℝ) / M)) :
      refinedJohnsonBound M q θ = johnsonAffine M q r c θ := by
    have hθ₀ : 0 ≤ θ :=
      (sub_nonneg.mpr ((div_le_one hM0).mpr (Nat.cast_le.mpr hcM))).trans hθ.1.le
    have hθ₁ : θ ≤ 1 := hθ.2.le.trans (sub_le_self _ (by positivity))
    have hl : (M : ℝ) - c < (M : ℝ) * θ := by
      calc
        _ = (M : ℝ) * (1 - (c : ℝ) / M) := by field_simp
        _ < _ := mul_lt_mul_of_pos_left hθ.1 hM0
    have hu : (M : ℝ) * θ < (M : ℝ) - f := by
      calc
        _ < (M : ℝ) * (1 - (f : ℝ) / M) := mul_lt_mul_of_pos_left hθ.2 hM0
        _ = _ := by field_simp
    have hcell : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ) := by
      rw [hrcast]
      exact ⟨by linarith, hu.le⟩
    have hsubcell : (M : ℝ) * θ / ((q : ℝ) - 1) ∈ Icc ((c : ℝ) - 1) (c : ℝ) := by
      have hq1 : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
      exact ⟨(le_div_iff₀ hq1).2 (by nlinarith only [hl, hleft, hceq']),
        (div_le_iff₀ hq1).2 (by nlinarith only [hu, hright, hceq'])⟩
    exact refinedJohnsonBound_eq_johnsonAffine hq ⟨hθ₀, hθ₁⟩
      (Nat.sub_le _ _) hcM hcell hsubcell
  rw [hl x hx, hl y hy]
  apply sub_eq_zero.mp
  rw [johnsonAffine_sub hM, show (r : ℝ) + c - 2 = (M : ℝ) - 1 by linarith,
    div_self (sub_pos.mpr hM').ne', sub_self, mul_zero, zero_mul]

/-- Roth's Problem 4.29, p. 131. The left endpoint of the maximum plateau of
the refined Johnson function attains the normalized refined Plotkin bound. -/
theorem refinedJohnsonBound_maximum {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    let r := M ⌈/⌉ q
    let θ := 1 - (r : ℝ) / M
    θ ∈ Icc (0 : ℝ) 1 ∧
      refinedJohnsonBound M q θ =
        ((M - r + 1).choose 2 + (q - 1) * r.choose 2 : ℕ) / (M.choose 2 : ℝ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, refinedJohnsonBound M q x ≤ refinedJohnsonBound M q θ := by
  dsimp only
  let r := M ⌈/⌉ q
  let θ := 1 - (r : ℝ) / M
  let s := M - r + 1
  have hq₀ : 0 < q := by omega
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hM' : 0 < (M : ℝ) := by positivity
  have hrM : r ≤ M := (ceilDiv_le_iff_le_mul hq₀).mpr (Nat.le_mul_of_pos_left _ hq₀)
  have hMul : M ≤ q * r := (ceilDiv_le_iff_le_mul hq₀).mp le_rfl
  have hr₀ : 1 ≤ r := by
    by_contra! h
    have hr : r = 0 := by omega
    rw [hr, mul_zero] at hMul
    omega
  have hMul' : q * (r - 1) < M := by
    by_contra! h
    have := (ceilDiv_le_iff_le_mul hq₀).mpr h
    omega
  have hMl : (M : ℝ) ≤ q * r := by exact_mod_cast hMul
  have hMr : (q : ℝ) * ((r : ℝ) - 1) + 1 ≤ M := by
    have h : q * (r - 1) + 1 ≤ M := hMul'
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hr₀] at h'
    exact h'
  have hsM : s ≤ M := by dsimp [s]; omega
  have hs₀ : 1 ≤ s := by dsimp [s]; omega
  have hs : (s : ℝ) = (M : ℝ) - r + 1 := by simp [s, Nat.cast_sub hrM]
  have hθprod : (M : ℝ) * θ = (M : ℝ) - r := by
    dsimp [θ]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hM'.ne']
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply nonneg_of_mul_nonneg_right _ hM'
      rw [hθprod]
      exact sub_nonneg.mpr (by exact_mod_cast hrM)
    · exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hM'.le)
  have heq := refinedJohnsonBound_eq_johnsonAffine hq hθ hsM hrM
    (by rw [hθprod, hs]; constructor <;> linarith)
    (by rw [hθprod]; exact
        ⟨(le_div_iff₀ (sub_pos.mpr hq')).mpr (by nlinarith only [hMr]),
          (div_le_iff₀ (sub_pos.mpr hq')).mpr (by nlinarith only [hMl])⟩)
  have hflat (x : ℝ) : johnsonAffine M q s r x =
      ((s.choose 2 + (q - 1) * r.choose 2 : ℕ) : ℝ) / (M.choose 2 : ℝ) := by
    have hchoose (n : ℕ) (hn : 1 ≤ n) :
        (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) / 2 := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.two_mul_choose_two n)
      push_cast [Nat.cast_sub hn] at h
      linarith
    unfold johnsonAffine
    rw [show (M : ℝ) - s - r + 1 = 0 by linarith only [hs], zero_mul, zero_add]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    rw [hchoose s hs₀, hchoose r hr₀, hchoose M (by omega)]
    ring
  refine ⟨hθ, heq.trans (hflat θ), fun x hx => ?_⟩
  rw [heq, hflat θ]
  exact (refinedJohnsonBound_le_johnsonAffine hq _ _ x).trans_eq (hflat x)

section Attainment

variable {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Every positive rational radius in the Johnson range is attained by an
equidistant code with all codewords at that relative weight.
[Roth2006], Problem 4.28, p. 131. -/
theorem exists_equidistant_code_attaining_refinedJohnson {M : ℕ} (hM : 1 < M)
    (θ : ℚ) (hθ : 0 < θ) (hθ' : (θ : ℝ) ≤ 1 - 1 / (Fintype.card A : ℝ)) :
    ∃ (n : ℕ) (encode : Fin M → Fin n → A),
      0 < n ∧ Function.Injective encode ∧
      (∀ i, (hammingNorm (encode i) : ℝ) = (θ : ℝ) * n) ∧
      ∀ i j, i ≠ j →
        (hammingDist (encode i) (encode j) : ℝ) =
          refinedJohnsonBound M (Fintype.card A) (θ : ℝ) * n := by
  classical
  have hq : 2 ≤ Fintype.card A := by
    by_contra! h
    rw [show Fintype.card A = 1 by have := Fintype.card_pos (α := A); omega] at hθ'
    have h₀ : (θ : ℝ) ≤ 0 := by simpa using hθ'
    exact hθ.not_ge (by exact_mod_cast h₀)
  -- Construct the compositions at the two ends of the ceiling interval.
  let q := Fintype.card A
  let Q := q - 1
  let x : ℝ := (M : ℝ) * (θ : ℝ)
  let ρ : ℕ := ⌈x⌉₊
  let σ : ℕ := ⌈x / (Q : ℝ)⌉₊
  let r := ρ - 1
  let s := σ - 1
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (Q : ℝ) = (q : ℝ) - 1 := Nat.cast_pred (by omega : 0 < q)
  have hQpos : 0 < (Q : ℝ) := by linarith only [hQ, hq₂]
  have hx : 0 < x := mul_pos (by positivity) (by exact_mod_cast hθ)
  have hθ_le : (θ : ℝ) ≤ 1 := hθ'.trans (sub_le_self _ (by positivity))
  have hρM : ρ ≤ M := (refinedJohnsonCeil_le (by omega : 1 < q) hθ_le).1
  have hρ : 0 < ρ := Nat.ceil_pos.mpr hx
  have hσ : 0 < σ := Nat.ceil_pos.mpr (div_pos hx hQpos)
  have hr : r + 1 = ρ := Nat.sub_add_cancel hρ
  have hs : s + 1 = σ := Nat.sub_add_cancel hσ
  have hrR : (r : ℝ) + 1 = ρ := by exact_mod_cast hr
  have hsR : (s : ℝ) + 1 = σ := by exact_mod_cast hs
  have hσM : σ ≤ M - 1 := by
    have hqpos : (0 : ℝ) < q := by positivity
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    calc
      x / (Q : ℝ) ≤ (M : ℝ) / q := by
        rw [div_le_iff₀ hQpos, div_mul_eq_mul_div, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rwa [hQ, sub_div, div_self hqpos.ne']
      _ ≤ (M : ℝ) - 1 := by
        rw [div_le_iff₀ hqpos]
        nlinarith only [mul_nonneg (show 0 ≤ (M : ℝ) - 1 by linarith only [hM₂])
          (show 0 ≤ (q : ℝ) - 2 by linarith only [hq₂]), hM₂]
  have hlos : Q * s ≤ r := by
    have hlt := Nat.lt_ceil.mp (show s < ⌈x / (Q : ℝ)⌉₊ by omega)
    have hlt' : Q * s < ρ := Nat.lt_ceil.mpr (by
      rw [Nat.cast_mul, mul_comm]
      exact (lt_div_iff₀ hQpos).mp hlt)
    omega
  have hhis : ρ ≤ Q * (s + 1) := Nat.ceil_le.mpr (by
    rw [hs, Nat.cast_mul, mul_comm]
    exact (div_le_iff₀ hQpos).mp (Nat.le_ceil (x / (Q : ℝ))))
  obtain ⟨b₀, hsum₀, hw₀, hsq₀, -, -⟩ :=
    CompositionColumn.exists_composition_sum_sq (A := A) (by omega : r ≤ M) hlos
      (by omega : r ≤ Q * (s + 1))
  obtain ⟨b₁, hsum₁, hw₁, hsq₁, hb₁z, hb₁nz⟩ :=
    CompositionColumn.exists_composition_sum_sq (A := A) hρM (by omega : Q * s ≤ ρ) hhis
  -- The numerator and denominator of the rational interpolation coefficient
  -- determine the multiplicities of the two column ensembles.
  let y : ℚ := (M : ℚ) * θ - r
  have hy : (y : ℝ) = x - r := by simp only [y, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, x]
  have hrx : (r : ℝ) < x := Nat.lt_ceil.mp (by omega : r < ρ)
  have hy₀ : 0 < (y : ℝ) := hy.symm ▸ sub_pos.mpr hrx
  have hy₁ : (y : ℝ) ≤ 1 := by
    rw [hy]
    linarith only [Nat.le_ceil x, hrR]
  obtain ⟨v, hyv⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr (Rat.cast_pos.mp hy₀)).le
  have hv : 0 < v := by have := Rat.num_pos.mpr (Rat.cast_pos.mp hy₀); omega
  have hvy : (v : ℝ) = (y : ℝ) * y.den := by
    exact_mod_cast (congrArg (Int.cast (R := ℚ)) hyv).symm.trans (Rat.mul_den_eq_num y).symm
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (show v ≤ y.den by
    exact_mod_cast hvy.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hy₁))
  rw [hu, Nat.cast_add] at hvy
  have havg : (u : ℝ) * r + (v : ℝ) * ρ = ((u : ℝ) + v) * x := by
    linear_combination hvy - (v : ℝ) * hrR + ((u : ℝ) + v) * hy
  -- The exact squared counts at the endpoints evaluate the refined affine bound.
  let D : ℝ := (M : ℝ) * ((M : ℝ) - 1)
  let f (z : ℝ) : ℝ :=
    2 * ((M : ℝ) - ρ - σ + 1) * z + ((ρ : ℝ) * (ρ - 1) + (Q : ℝ) * σ * (σ - 1))
  have hfJ : f x = D * refinedJohnsonBound M q (θ : ℝ) := by
    rw [refinedJohnsonBound_eq_johnsonAffine_ceil (by omega : 1 < q)
      (by exact_mod_cast hθ.le), ← hQ]
    dsimp only [johnsonAffine, f, D, ρ, σ, x]
    rw [← hQ]
    field_simp [show (M : ℝ) ≠ 0 by positivity, show (M : ℝ) - 1 ≠ 0 by linarith only [hM₂]]
    ring
  have hsq₀' : ((M : ℝ) ^ 2 - ∑ a, (b₀ a : ℝ) ^ 2) = f r := by
    simp only [hsq₀, show (Fintype.card A : ℝ) - 1 = (Q : ℝ) from hQ.symm, f, ← hrR, ← hsR]
    ring
  have hsq₁' : ((M : ℝ) ^ 2 - ∑ a, (b₁ a : ℝ) ^ 2) = f ρ := by
    simp only [hsq₁, show (Fintype.card A : ℝ) - 1 = (Q : ℝ) from hQ.symm, f, ← hsR]
    ring
  have hb₁_lt (a : A) : b₁ a < M := by
    by_cases ha : a = 0
    · simpa only [ha, hb₁z] using Nat.sub_lt (by omega : 0 < M) hρ
    · exact (hb₁nz a ha).trans_lt (by omega)
  refine CompositionColumn.exists_equidistant_rows_of_composition_mix
    (I := Fin M) (u := u) hv
    (by simpa only [Fintype.card_fin] using hsum₀)
    (by simpa only [Fintype.card_fin] using hsum₁)
    (by simpa only [Fintype.card_fin] using hb₁_lt) ?_ ?_
  · simpa only [Fintype.card_fin, hw₀, hw₁, x] using havg
  · rw [Fintype.card_fin, hsq₀', hsq₁']
    dsimp only [f, D] at hfJ ⊢
    linear_combination (2 * ((M : ℝ) - ρ - σ + 1)) * havg + ((u : ℝ) + v) * hfJ

end Attainment

end Cslib.Code
