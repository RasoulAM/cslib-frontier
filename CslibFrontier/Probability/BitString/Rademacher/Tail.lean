/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail bounds for Rademacher sums

The moment-generating-function estimate for weighted independent signs gives an upper tail
`exp (-t² / (2 V))` whenever the squared weights sum to at most the positive number `V`.
The two-sided bound is used for bilinear forms of random symmetric sign matrices.

## Main results

* `Cslib.BitString.dens_sum_mul_signVal_ge_le`: the one-sided sub-Gaussian bound.
* `Cslib.BitString.dens_abs_sum_mul_signVal_ge_le`: the two-sided bound.
* `Cslib.BitString.expect_abs_sum_mul_signVal_tail_le`: the first absolute moment on the
  tail of a normalized sum [O'Donnell, Lemma 5.31][ODonnell2014].
* `Cslib.BitString.expect_sum_mul_signVal_gt_ge_of_tilt`: exponential-tilting lower bound on
  the upper tail of a weighted Rademacher sum.
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A weighted sum of independent uniform signs has an exponentially small upper tail. -/
theorem dens_sum_mul_signVal_ge_le (a : ι → ℝ) {V t : ℝ}
    (hV : 0 < V) (ha : ∑ i, a i ^ 2 ≤ V) (ht : 0 ≤ t) :
    (dens ({x : ι → Bool | t ≤ ∑ i, a i * signVal (x i)} : Finset _) : ℝ) ≤
      exp (-(t ^ 2) / (2 * V)) := by
  classical
  let f : (ι → Bool) → ℝ := fun x => exp ((t / V) * ∑ i, a i * signVal (x i))
  have hsub : ({x : ι → Bool | t ≤ ∑ i, a i * signVal (x i)} : Finset _) ⊆
      ({x | exp ((t / V) * t) ≤ f x} : Finset _) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hx (div_nonneg ht hV.le))
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (fun x => (exp_pos _).le : ∀ x, 0 ≤ f x) (exp ((t / V) * t))
  calc
    (dens ({x : ι → Bool | t ≤ ∑ i, a i * signVal (x i)} : Finset _) : ℝ)
        ≤ dens ({x | exp ((t / V) * t) ≤ f x} : Finset _) := by
          exact_mod_cast dens_le_dens hsub
    _ ≤ (𝔼 x, f x) / exp ((t / V) * t) := by
          rw [le_div_iff₀ (exp_pos _), mul_comm]
          exact hmarkov
    _ ≤ exp ((t / V) ^ 2 * (∑ i, a i ^ 2) / 2) / exp ((t / V) * t) :=
          div_le_div_of_nonneg_right (expect_exp_mul_sum_mul_signVal_le a _) (exp_pos _).le
    _ ≤ exp ((t / V) ^ 2 * V / 2) / exp ((t / V) * t) := by
          gcongr
    _ = exp (-(t ^ 2) / (2 * V)) := by
          rw [← exp_sub]
          congr 1
          field_simp
          ring

/-- A weighted sum of independent uniform signs has a two-sided sub-Gaussian tail. -/
theorem dens_abs_sum_mul_signVal_ge_le (a : ι → ℝ) {V t : ℝ}
    (hV : 0 < V) (ha : ∑ i, a i ^ 2 ≤ V) (ht : 0 ≤ t) :
    (dens ({x : ι → Bool | t ≤ |∑ i, a i * signVal (x i)|} : Finset _) : ℝ) ≤
      2 * exp (-(t ^ 2) / (2 * V)) := by
  classical
  have hsub : ({x : ι → Bool | t ≤ |∑ i, a i * signVal (x i)|} : Finset _) ⊆
      ({x : ι → Bool | t ≤ ∑ i, a i * signVal (x i)} : Finset _) ∪
        ({x : ι → Bool | t ≤ ∑ i, (-a i) * signVal (x i)} : Finset _) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union, le_abs, neg_mul,
      sum_neg_distrib] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by linarith)
  have hneg : ∑ i, (-a i) ^ 2 ≤ V := by simpa only [neg_sq] using ha
  calc
    (dens ({x : ι → Bool | t ≤ |∑ i, a i * signVal (x i)|} : Finset _) : ℝ)
        ≤ dens ({x : ι → Bool | t ≤ ∑ i, a i * signVal (x i)} : Finset _) +
          dens ({x : ι → Bool | t ≤ ∑ i, (-a i) * signVal (x i)} : Finset _) := by
            exact_mod_cast (dens_le_dens hsub).trans (dens_union_le _ _)
    _ ≤ _ := by
          rw [two_mul]
          exact add_le_add (dens_sum_mul_signVal_ge_le a hV ha ht)
            (dens_sum_mul_signVal_ge_le (fun i => -a i) hV hneg ht)

private theorem abs_tail_le_exp_sum {s : ℝ} (hs : 1 ≤ s) (y : ℝ) :
    (if s < |y| then |y| else 0) ≤ s * exp (-(s ^ 2)) * (exp (s * y) + exp (-s * y)) := by
  have hs0 : 0 < s := by linarith
  split_ifs with hy
  · calc
      |y| ≤ s * (s * (|y| - s) + 1) := by
        nlinarith [mul_nonneg (show 0 ≤ s ^ 2 - 1 by nlinarith) (sub_nonneg.mpr hy.le)]
      _ ≤ s * exp (s * (|y| - s)) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) hs0.le
      _ = s * exp (-(s ^ 2)) * exp (s * |y|) := by
        rw [mul_assoc, ← exp_add]
        ring_nf
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [abs_mul, abs_of_pos hs0, neg_mul] using exp_abs_le (s * y)
  · positivity

/-- For a normalized linear form `ℓ`, the expectation of `|ℓ|` on the tail `|ℓ| > s` is at most
`2s exp(-s²/2)`, improving the factor `2s + 2` in [O'Donnell, Lemma 5.31][ODonnell2014]. -/
theorem expect_abs_sum_mul_signVal_tail_le {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (𝔼 x : ι → Bool, if s < |∑ i, a i * signVal (x i)| then
      |∑ i, a i * signVal (x i)| else 0) ≤ 2 * s * exp (-(s ^ 2 / 2)) := by
  refine (expect_le_expect fun x _ => abs_tail_le_exp_sum hs (∑ i, a i * signVal (x i))).trans ?_
  rw [← mul_expect, expect_add_distrib]
  have hs0 : 0 < s := by linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add (expect_exp_mul_sum_mul_signVal_le a s)
    (expect_exp_mul_sum_mul_signVal_le a (-s))) (by positivity)).trans_eq ?_
  rw [ha, neg_sq, mul_one, show -(s ^ 2 / 2) = -(s ^ 2) + s ^ 2 / 2 by ring, exp_add]
  ring

private theorem tilted_product_var_le (a : ι → ℝ) (lam : ℝ) :
    let q : ι → Bool → ℝ := fun ν b =>
      exp (lam * (signVal b * a ν)) / (2 * cosh (lam * a ν))
    let w : (ι → Bool) → ℝ := fun ε => ∏ ν : ι, q ν (ε ν)
    let μQ : ℝ := ∑ ν : ι, a ν * tanh (lam * a ν)
    (∑ ε : ι → Bool, w ε = 1) ∧
    (∑ ε : ι → Bool, w ε * ((∑ ν, a ν * signVal (ε ν)) - μQ) ^ 2 ≤ ∑ ν : ι, a ν ^ 2) := by
  intro q w μQ
  have hq_sum (ν : ι) : ∑ b : Bool, q ν b = 1 := by
    rw [Fintype.sum_bool]
    dsimp [q]
    have hc : 2 * cosh (lam * a ν) ≠ 0 := by linarith [cosh_pos (lam * a ν)]
    rw [← add_div, div_eq_one_iff_eq hc, cosh_eq]
    simp
    ring
  have hq_mean (ν : ι) : ∑ b : Bool, q ν b * signVal b = tanh (lam * a ν) := by
    rw [Fintype.sum_bool]
    dsimp [q]
    have hc : cosh (lam * a ν) ≠ 0 := (cosh_pos _).ne'
    rw [tanh_eq_sinh_div_cosh, sinh_eq]
    simp only [mul_one, mul_neg]
    field_simp [hc]
    ring
  have hw_prod (g : ι → Bool → ℝ) :
      ∑ ε : ι → Bool, w ε * ∏ ν : ι, g ν (ε ν) = ∏ ν : ι, ∑ b : Bool, q ν b * g ν b := by
    simp_rw [w, ← prod_mul_distrib]
    exact (Fintype.prod_sum (f := fun ν b => q ν b * g ν b)).symm
  refine ⟨by simpa only [prod_const_one, mul_one, hq_sum] using hw_prod (fun _ _ => 1), ?_⟩
  let d : ι → Bool → ℝ := fun ν b => a ν * (signVal b - tanh (lam * a ν))
  have hd_mean (ν : ι) : ∑ b : Bool, q ν b * d ν b = 0 := by
    have hrew (b : Bool) : q ν b * d ν b =
        a ν * (q ν b * signVal b) - a ν * tanh (lam * a ν) * q ν b := by
      dsimp [d]
      ring
    simp_rw [hrew, sum_sub_distrib, ← mul_sum, hq_mean, hq_sum]
    ring
  have hsub (ε : ι → Bool) : (∑ ν, a ν * signVal (ε ν)) - μQ = ∑ ν, d ν (ε ν) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ν _ => by
      dsimp [d]
      ring
  have hpair (i j : ι) :
      ∑ ε : ι → Bool, w ε * (d i (ε i) * d j (ε j)) =
        if i = j then ∑ b : Bool, q i b * (d i b * d i b) else 0 := by
    by_cases hij : i = j
    · subst hij
      have hp := hw_prod (fun ν b => if ν = i then d i b * d i b else 1)
      have hl (ε : ι → Bool) :
          (∏ ν : ι, if ν = i then d i (ε ν) * d i (ε ν) else 1) = d i (ε i) * d i (ε i) := by
        simp
      simp_rw [hl] at hp
      rw [ite_eq_left rfl, hp, prod_eq_single i
        (fun ν _ hν => by
          simp only [hν, ↓reduceIte, mul_one]
          exact hq_sum ν)
        (fun hi => (hi (mem_univ i)).elim)]
      simp
    · have hp := hw_prod (fun ν b => if ν = i then d i b else if ν = j then d j b else 1)
      have hl (ε : ι → Bool) :
          (∏ ν : ι, if ν = i then d i (ε ν) else if ν = j then d j (ε ν) else 1) =
            d i (ε i) * d j (ε j) := by
        rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl,
          prod_eq_single j (fun ν hν hνj => by simp [ne_of_mem_erase hν, hνj])
            (fun hj => (hj (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)).elim),
          ite_eq_right (Ne.symm hij), ite_eq_left rfl]
      simp_rw [hl] at hp
      rw [ite_eq_right hij, hp]
      exact prod_eq_zero (mem_univ i) (by simp only [↓reduceIte]; exact hd_mean i)
  simp_rw [hsub]
  have hsq (ε : ι → Bool) : (∑ ν : ι, d ν (ε ν)) ^ 2 = ∑ i : ι, ∑ j : ι, d i (ε i) * d j (ε j) := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [hsq, mul_sum]
  rw [sum_comm]
  calc ∑ i : ι, ∑ ε : ι → Bool, ∑ j : ι, w ε * (d i (ε i) * d j (ε j))
      = ∑ i : ι, ∑ j : ι, ∑ ε : ι → Bool, w ε * (d i (ε i) * d j (ε j)) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i : ι, ∑ b : Bool, q i b * (d i b * d i b) := by
        refine sum_congr rfl fun i _ => ?_
        simp_rw [hpair]
        simp
    _ ≤ ∑ i : ι, a i ^ 2 := sum_le_sum fun i _ => by
        have hrew (b : Bool) : q i b * (d i b * d i b) =
            a i ^ 2 * (q i b - 2 * tanh (lam * a i) * (q i b * signVal b) +
              tanh (lam * a i) ^ 2 * q i b) := by
          dsimp [d]
          have hs := signVal_sq b
          calc q i b * (a i * (signVal b - tanh (lam * a i)) *
                (a i * (signVal b - tanh (lam * a i))))
              = a i ^ 2 * (q i b * signVal b ^ 2 - 2 * tanh (lam * a i) * (q i b * signVal b) +
                  tanh (lam * a i) ^ 2 * q i b) := by ring
            _ = _ := by rw [hs, mul_one]
        simp_rw [hrew, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq_sum, hq_mean]
        nlinarith [sq_nonneg (a i), sq_nonneg (tanh (lam * a i))]

/-- **Exponential-tilting lower bound on a weighted Rademacher tail:** if the tilted mean
`μ_Q = ∑ ν, a ν * tanh (lam * a ν)` satisfies `t + h < μ_Q` and `μ_Q + h ≤ u` with
`∑ ν, a ν² ≤ h² / 2`, then
`(1 / 2) * (∏ ν, cosh (lam * a ν)) * exp (-lam * u) ≤ ℙ(∑ ν, a ν * signVal (ε ν) > t)`. -/
theorem expect_sum_mul_signVal_gt_ge_of_tilt (a : ι → ℝ) {lam t u h : ℝ}
    (hlam : 0 ≤ lam) (hh : 0 < h)
    (hlo : t + h < ∑ ν : ι, a ν * tanh (lam * a ν))
    (hhi : ∑ ν : ι, a ν * tanh (lam * a ν) + h ≤ u)
    (hvar : ∑ ν : ι, a ν ^ 2 ≤ h ^ 2 / 2) :
    (1 / 2 : ℝ) * (∏ ν : ι, cosh (lam * a ν)) * exp (-lam * u) ≤
      𝔼 ε : ι → Bool, if t < ∑ ν : ι, a ν * signVal (ε ν) then (1 : ℝ) else 0 := by
  let q : ι → Bool → ℝ := fun ν b => exp (lam * (signVal b * a ν)) / (2 * cosh (lam * a ν))
  let w : (ι → Bool) → ℝ := fun ε => ∏ ν : ι, q ν (ε ν)
  let μQ : ℝ := ∑ ν : ι, a ν * tanh (lam * a ν)
  have hw_nn (ε : ι → Bool) : 0 ≤ w ε :=
    prod_nonneg fun ν _ => div_nonneg (exp_pos _).le (by linarith [cosh_pos (lam * a ν)])
  obtain ⟨hw_sum, hw_var⟩ := tilted_product_var_le a lam
  have hbad : ∑ ε : ι → Bool,
      (if |(∑ ν, a ν * signVal (ε ν)) - μQ| < h then (0 : ℝ) else w ε) ≤ 1 / 2 := by
    calc _ ≤ ∑ ε, w ε * ((∑ ν, a ν * signVal (ε ν)) - μQ) ^ 2 / h ^ 2 :=
            sum_le_sum fun ε _ => by
              split_ifs with hε
              · positivity
              · push Not at hε
                rw [le_div_iff₀ (sq_pos_of_pos hh)]
                exact mul_le_mul_of_nonneg_left
                  (by nlinarith [sq_abs ((∑ ν, a ν * signVal (ε ν)) - μQ)]) (hw_nn ε)
      _ = (∑ ε, w ε * ((∑ ν, a ν * signVal (ε ν)) - μQ) ^ 2) / h ^ 2 := (sum_div _ _ _).symm
      _ ≤ (h ^ 2 / 2) / h ^ 2 := div_le_div_of_nonneg_right (hw_var.trans hvar) (sq_nonneg h)
      _ = 1 / 2 := by field_simp [hh.ne']
  have hgood : (1 / 2 : ℝ) ≤ ∑ ε : ι → Bool,
      if t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u then w ε else 0 := by
    have hsum := sum_le_sum fun ε (_ : ε ∈ univ) => show w ε ≤
        (if t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u then w ε else 0) +
        (if |(∑ ν, a ν * signVal (ε ν)) - μQ| < h then (0 : ℝ) else w ε) by
      by_cases hε : |(∑ ν, a ν * signVal (ε ν)) - μQ| < h
      · have habs := abs_lt.mp hε
        have hmem : t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u :=
          ⟨by linarith [habs.1], by linarith [habs.2]⟩
        simp [hε, hmem]
      · simp only [hε, ↓reduceIte]
        split_ifs <;> linarith [hw_nn ε]
    rw [hw_sum, sum_add_distrib] at hsum
    linarith
  set Z : ℝ := ∏ ν : ι, cosh (lam * a ν)
  have hZ_pos : 0 < Z := prod_pos fun ν _ => cosh_pos _
  have hw_eq (ε : ι → Bool) :
      w ε = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * exp (lam * ∑ ν, a ν * signVal (ε ν)) / Z := by
    dsimp [w, q, Z]
    rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, ← exp_sum, ← mul_sum,
      sum_congr rfl fun _ _ => mul_comm _ _]
    ring
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [div_eq_inv_mul, mul_sum]
  calc (1 / 2 : ℝ) * Z * exp (-lam * u)
      ≤ (∑ ε : ι → Bool,
          if t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u then w ε else 0) *
          (Z * exp (-lam * u)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hgood (by positivity)
    _ = ∑ ε : ι → Bool,
          (if t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u then w ε else 0) *
            (Z * exp (-lam * u)) := sum_mul _ _ _
    _ ≤ ∑ ε : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          if t < ∑ ν, a ν * signVal (ε ν) then (1 : ℝ) else 0 := sum_le_sum fun ε _ => by
        by_cases hε : t < ∑ ν, a ν * signVal (ε ν) ∧ ∑ ν, a ν * signVal (ε ν) ≤ u
        · simp only [hε, and_self, ↓reduceIte, mul_one, hw_eq ε]
          rw [show ((2 : ℝ) ^ Fintype.card ι)⁻¹ * exp (lam * ∑ ν, a ν * signVal (ε ν)) / Z *
              (Z * exp (-lam * u)) =
              ((2 : ℝ) ^ Fintype.card ι)⁻¹ * exp (lam * ((∑ ν, a ν * signVal (ε ν)) - u)) by
            field_simp [hZ_pos.ne']
            rw [← exp_add]
            congr 1
            ring]
          exact (mul_le_mul_of_nonneg_left
            (exp_le_one_iff.mpr (by nlinarith [hε.2])) (by positivity)).trans_eq (mul_one _)
        · simp only [hε, ↓reduceIte, zero_mul]
          split_ifs <;> positivity

end Cslib.BitString
