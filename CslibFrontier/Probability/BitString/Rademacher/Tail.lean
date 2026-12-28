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

end Cslib.BitString
