/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Redundancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.InformationTheory.Coding.KraftConverse

/-!
# Prefix codes for the natural numbers with redundancy `log_r log_r n`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, Theorem 11.5(1), p. 590] state,
citing Levenshtein, that over an alphabet `X` with `|X| = r > 1` there is an injective,
length-monotonic mapping `κ : ℕ₀ → X*` such that `K_κ = κ(ℕ₀)` is a prefix code and
`ϱ_κ(n) ~ log_r log_r n` as `n → ∞`, where `ϱ_κ` is the redundancy
(`Cslib.Language.redundancy`) and `f ~ g` means `lim f(n) / g(n) = 1` (p. 590).
This module proves the statement
(`Cslib.Language.exists_isPrefixFree_tendsto_redundancy_div_logb_logb`).

The chapter gives no proof; the following argument is original (Levenshtein's paper, [82] of the
chapter, was not consulted), in the spirit of Elias's and Levenshtein's recursive codes. With
`L = ⌊log_r ·⌋` and `a = L n`, `b = L a`, `c = L b`, take the lengths
`ℓ(n) = a + b + 2c + 4`. Grouping the indices `n` by `L n` (there are at most `r^(a+1)` of them
with `L n = a`) three times reduces the Kraft sum `∑ r^(-ℓ(n))` to `∑ r^(-(c+1)) ≤ 1`, so
Kraft's converse
(`Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq`) gives a prefix
code `κ` with `|κ(n)| = ℓ(n)`. Its redundancy is exactly `ϱ_κ(n) = b + 2c + 3`, that is,
`log_r log_r n + 2 log_r log_r log_r n + O(1)`.

## Main results

* `Cslib.Language.exists_isPrefixFree_tendsto_redundancy_div_logb_logb`: Theorem 11.5(1).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Filter Topology Finset

/-- Grouping a Kraft sum by `L n = ⌊log_r n⌋`: at most `r^(a+1)` indices have `L n = a`. -/
private theorem sum_pow_log_le {r : ℕ} (hr : 1 < r) (f : ℕ → ℕ) (N : ℕ) :
    ∑ n ∈ range N, (1 / (r : ℝ)) ^ (Nat.log r n + 1 + f (Nat.log r n)) ≤
      ∑ a ∈ range N, (1 / (r : ℝ)) ^ f a := by
  have hmaps : ∀ n ∈ range N, Nat.log r n ∈ range N := fun n hn =>
    mem_range.2 ((Nat.log_le_self r n).trans_lt (mem_range.1 hn))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun a _ => ?_
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (zero_lt_one.trans hr)
  rw [sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2], sum_const, nsmul_eq_mul]
  have hcard : (((range N).filter fun n => Nat.log r n = a).card : ℝ) ≤ (r : ℝ) ^ (a + 1) := by
    have : (range N).filter (fun n => Nat.log r n = a) ⊆ range (r ^ (a + 1)) := fun n hn =>
      mem_range.2 ((mem_filter.1 hn).2 ▸ Nat.lt_pow_succ_log_self hr n)
    exact_mod_cast (card_le_card this).trans (card_range _).le
  calc _ ≤ (r : ℝ) ^ (a + 1) * (1 / (r : ℝ)) ^ (a + 1 + f a) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 / (r : ℝ)) ^ f a := by
        rw [pow_add (1 / (r : ℝ)) (a + 1), ← mul_assoc, ← mul_pow, mul_one_div_cancel hr0.ne',
          one_pow, one_mul]

/-- `ℓ(n) = a + b + 2c + 4` with `a = ⌊log_r n⌋`, `b = ⌊log_r a⌋`, `c = ⌊log_r b⌋` satisfies
Kraft's inequality. -/
private theorem sum_pow_length_le_one {r : ℕ} (hr : 1 < r) (N : ℕ) :
    ∑ n ∈ range N, (1 / (r : ℝ)) ^ (Nat.log r n + Nat.log r (Nat.log r n) +
      2 * Nat.log r (Nat.log r (Nat.log r n)) + 4) ≤ 1 := by
  set L := Nat.log r
  have hx : 1 / (r : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast hr)
  calc _ = ∑ n ∈ range N, (1 / (r : ℝ)) ^ (L n + 1 + (L (L n) + 1 +
        (L (L (L n)) + 1 + (L (L (L n)) + 1)))) :=
        sum_congr rfl fun n _ => by congr 1; ring
    _ ≤ ∑ a ∈ range N, (1 / (r : ℝ)) ^ (L a + 1 + (L (L a) + 1 + (L (L a) + 1))) :=
        sum_pow_log_le hr (fun a => L a + 1 + (L (L a) + 1 + (L (L a) + 1))) N
    _ ≤ ∑ b ∈ range N, (1 / (r : ℝ)) ^ (L b + 1 + (L b + 1)) :=
        sum_pow_log_le hr (fun b => L b + 1 + (L b + 1)) N
    _ ≤ ∑ c ∈ range N, (1 / (r : ℝ)) ^ (c + 1) := sum_pow_log_le hr (fun c => c + 1) N
    _ ≤ ∑ c ∈ range N, (1 / 2 : ℝ) ^ (c + 1) :=
        sum_le_sum fun c _ => pow_le_pow_left₀ (by positivity) hx _
    _ ≤ 1 := by
        simp_rw [pow_succ, ← sum_mul]
        linarith [sum_geometric_two_le N]

/-- `(⌊log_r ⌊log_r n⌋⌋ + 2 ⌊log_r ⌊log_r ⌊log_r n⌋⌋⌋ + 3) / log_r log_r n → 1`. -/
private theorem tendsto_div_logb_logb {r : ℕ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((Nat.log r (Nat.log r n) + 2 * Nat.log r (Nat.log r (Nat.log r n)) +
      3 : ℕ) : ℝ) / Real.logb r (Real.logb r n)) atTop (𝓝 1) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hlo : ∀ m : ℕ, (Nat.log r m : ℝ) ≤ Real.logb r m := fun m => Real.natLog_le_logb m r
  have hhi : ∀ m : ℕ, Real.logb r m < Nat.log r m + 1 := fun m => by
    rw [← Real.natFloor_logb_natCast]
    exact Nat.lt_floor_add_one _
  set X : ℕ → ℝ := fun n => Real.logb r (Real.logb r n)
  have hX : Tendsto X atTop atTop :=
    (Real.tendsto_logb_atTop hr').comp
      ((Real.tendsto_logb_atTop hr').comp tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun x : ℝ => (2 * Real.logb r x + 3) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.const_mul (2 / Real.log r)).add
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_id)
    rw [mul_zero, zero_add] at h2
    refine h2.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    have : Real.log r ≠ 0 := (Real.log_pos hr').ne'
    simp only [id, Real.logb]
    field_simp
  have hupper := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog.comp hX)
  have hlower := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hX)
  rw [add_zero] at hupper
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop (r ^ r)] with n hn
    set a := Nat.log r n
    set b := Nat.log r a
    have ha : r ≤ a := Nat.le_log_of_pow_le hr hn
    have hb : 1 ≤ b := Nat.log_pos hr ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (zero_lt_one.trans hr).trans_le ha
    have hy : (a : ℝ) ≤ Real.logb r n := hlo n
    have hbx : (b : ℝ) ≤ X n :=
      (hlo a).trans (Real.logb_le_logb_of_le hr' ha0 hy)
    have hx0 : 0 < X n := lt_of_lt_of_le (by exact_mod_cast hb) hbx
    have hc : (Nat.log r b : ℝ) ≤ Real.logb r (X n) :=
      (hlo b).trans (Real.logb_le_logb_of_le hr' (by exact_mod_cast hb) hbx)
    have hxb : X n < b + 2 := by
      have h2 : Real.logb r 2 ≤ 1 := by
        rw [← Real.logb_self_eq_one hr']
        exact Real.logb_le_logb_of_le hr' two_pos (by exact_mod_cast hr)
      have : X n ≤ Real.logb r 2 + Real.logb r a := by
        rw [← Real.logb_mul two_ne_zero ha0.ne']
        refine Real.logb_le_logb_of_le hr' (ha0.trans_le hy) ?_
        have := hhi n
        have : (1 : ℝ) ≤ a := by exact_mod_cast hr.le.trans ha
        linarith
      linarith [hhi a]
    push_cast
    first
    | rw [le_div_iff₀ hx0, sub_mul, div_mul_cancel₀ _ hx0.ne', one_mul]; linarith
    | simp only [Function.comp_apply]
      rw [div_le_iff₀ hx0, add_mul, div_mul_cancel₀ _ hx0.ne', one_mul]; linarith

/-- [JurgensenKonstantinidis1997, Theorem 11.5(1), p. 590]: over an alphabet with `r > 1` letters
there is an injective, length-monotonic `κ : ℕ → X*` whose image is a prefix code and whose
redundancy satisfies `ϱ_κ(n) ~ log_r log_r n`. The code constructed here has redundancy exactly
`⌊log_r ⌊log_r n⌋⌋ + 2 ⌊log_r ⌊log_r ⌊log_r n⌋⌋⌋ + 3`. The proof is original. -/
theorem exists_isPrefixFree_tendsto_redundancy_div_logb_logb {α : Type*} [Fintype α]
    (hα : 1 < Fintype.card α) :
    ∃ κ : ℕ → List α, Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧
      IsPrefixFree (Set.range κ) ∧
      (∀ n, redundancy κ n = Nat.log (Fintype.card α) (Nat.log (Fintype.card α) n) +
        2 * Nat.log (Fintype.card α) (Nat.log (Fintype.card α) (Nat.log (Fintype.card α) n)) +
        3) ∧
      Tendsto (fun n => (redundancy κ n : ℝ) /
        Real.logb (Fintype.card α) (Real.logb (Fintype.card α) n)) atTop (𝓝 1) := by
  set r := Fintype.card α
  have : Nonempty α := Fintype.card_pos_iff.1 (zero_lt_one.trans hα)
  have hmono : Monotone fun n => Nat.log r n + Nat.log r (Nat.log r n) +
      2 * Nat.log r (Nat.log r (Nat.log r n)) + 4 := fun m n h => by
    have h1 := Nat.log_mono_right (b := r) h
    have h2 := Nat.log_mono_right (b := r) h1
    have h3 := Nat.log_mono_right (b := r) h2
    dsimp only
    omega
  obtain ⟨κ, hinj, hpf, hlen⟩ :=
    Cslib.ForMathlib.InformationTheory.exists_injective_isPrefixFree_length_eq
      (sum_pow_length_le_one hα)
  have hred : ∀ n, redundancy κ n = Nat.log r (Nat.log r n) +
      2 * Nat.log r (Nat.log r (Nat.log r n)) + 3 := fun n => by
    simp only [redundancy, hlen]
    push_cast
    ring
  refine ⟨κ, hinj, fun m n h => by simpa only [hlen] using hmono h, hpf, hred, ?_⟩
  refine (tendsto_div_logb_logb hα).congr fun n => ?_
  rw [hred]
  push_cast
  rfl

end Cslib.Language
