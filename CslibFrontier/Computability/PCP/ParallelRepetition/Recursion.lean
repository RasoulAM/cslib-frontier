/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The recursion behind the parallel repetition theorem

Holenstein's proof of the parallel repetition theorem picks coordinates one at a time. With `p_m`
the probability of winning the `m` coordinates picked so far, Lemma 6.5 bounds each step by
`p_{m+1} ≤ p_m (v + C √((m L + ln (1 / p_m)) / (n - m)))`, where `v` is the value of the game and
`L` stands for `ln (|A| |B|)`. Lemma 7.1 turns this recursion into an exponential bound
[Holenstein, Lemma 7.1][Holenstein2009]: while `12 C² m L ≤ (1 - v)² (n - m)`, the probability
`p_m` is at most `((1 + v) / 2)^m`, and therefore the probability of winning all
`n` coordinates is at most `((1 + v) / 2)^⌊(1 - v)² n / (13 C² L)⌋`
(`le_pow_floor_of_step`). Holenstein's Lemma 7.1 is stated with `c = C²` inside the root and
`c ≥ 12`; his proof of Theorem 2.5 applies it with `C = 15` by (7.6), and his (7.4) ignores the
rounding of the number of steps, which the floor here records.

The induction itself (`le_pow_of_step`) works for any ratio `b ≥ v`. With the ratio
`1 - (1 - v) / 5` in place of `(1 + v) / 2`, `le_rpow_of_step` obtains Holenstein's final bound
`p_n ≤ (1 - (1 - v)³ / 6000)^{n / L}` exactly, rounding included, for every `0 ≤ C ≤ 21`. This
sharpens the bookkeeping of Holenstein's (7.4) and (7.7); it is not the paper's argument.

This file is the analytic part of the theorem only: it assumes the recursion, which the
embedding lemmas establish.

## Main results

* `Cslib.PCP.ParallelRepetition.le_pow_of_step`: the induction in the proof of Lemma 7.1, for an
  arbitrary ratio.
* `Cslib.PCP.ParallelRepetition.le_pow_floor_of_step`: the resulting bound on `p_n` with
  Holenstein's ratio.
* `Cslib.PCP.ParallelRepetition.le_two_mul_rpow_of_step`: the bound in Holenstein's exponential
  form for every `C ≥ 1`, `p_n ≤ 2 (1 - (1 - v)³ / (26 C²))^{n / L}`.
* `Cslib.PCP.ParallelRepetition.le_rpow_of_step`: the bound of Theorem 2.5,
  `p_n ≤ (1 - (1 - v)³ / 6000)^{n / L}`, for `0 ≤ C ≤ 21`.
* `Cslib.PCP.ParallelRepetition.le_exp_of_step`: the answer-size-independent (`L = 0`) bound
  `p_n ≤ exp (-((1 - v)² n / 3200))` for `C ≤ 20`, used for projection games.
* `Cslib.PCP.ParallelRepetition.noSignaling_le_pow_of_step`: the `L = 0` power bound
  `p_n ≤ (1 - (1 - v)² / 1000)^n` for `v ≤ 1` and `C² ≤ 50` (Holenstein Lemma 8.6).
* `Cslib.PCP.ParallelRepetition.exists_antitone_chain`: builds a greedy coordinate chain
  `∅ = C₀ ⊂ ⋯ ⊂ Cₙ = univ` for any antitone set function satisfying a one-step insertion bound.
* `Cslib.PCP.ParallelRepetition.le_pow_of_rpow_step`: Holenstein-style 1/8-root induction for an
  arbitrary ratio `b ≥ v`, with no sign assumption on `C`.
* `Cslib.PCP.ParallelRepetition.le_exp_of_rpow_step`: prefactor-free exponential bound
  `p_n ≤ exp (-((1 - v)⁹ n / (8192 C⁸ L)))` for the 1/8-root recurrence, with no side bounds on `v`.
* `Cslib.PCP.ParallelRepetition.le_pow_of_fourthRoot_step`: Holenstein-style fourth-root induction
  for the combined `3 * √(√δ) / √lam + √(δ / 2)` coordinate recurrence, with no side bounds on `ε`.
* `Cslib.PCP.ParallelRepetition.le_exp_of_fourthRoot_step`: threshold-free, prefactor-free
  exponential bound `p_n ≤ exp (-(1 / 80000) * ε⁵ * lam² * n / L)` for the fourth-root recurrence,
  with no side bounds on `ε`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer Parallel Repetition for Expander
  Games*, §2.5][DinurHarshaVenkatYuen2017]
* [M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel Repetition for Nonlocal Games*,
  §6.2][BavarianVidickYuen2022] (arXiv:1509.07466v2).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

public section

namespace Cslib.PCP.ParallelRepetition

variable {v C L : ℝ} {n : ℕ} {p : ℕ → ℝ}

/-- A nonincreasing sequence starting at `1` stays in `[0, 1]`. -/
theorem le_one_of_antitone (hp0 : p 0 = 1) (hmono : ∀ m, p (m + 1) ≤ p m) : ∀ m, p m ≤ 1
  | 0 => hp0.le
  | m + 1 => (hmono m).trans (le_one_of_antitone hp0 hmono m)

/-- The first step of the recursion: since `p_0 = 1`, the error term vanishes and `p_1 ≤ v`. -/
private theorem le_of_step_zero (hp0 : p 0 = 1) (hn : 0 < n)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m)))) :
    p 1 ≤ v := by
  simpa [hp0] using hstep 0 hn

/-- **The induction of Holenstein's Lemma 7.1**, for any ratio `b ≥ v`
[Holenstein, proof of Lemma 7.1][Holenstein2009]: if `p_0 = 1`, `p` is nonnegative and
nonincreasing, and every step satisfies
`p_{m+1} ≤ p_m (v + C √((m L + ln (1 / p_m)) / (n - m)))`, then `p_M ≤ b^M` for `M ≤ n`, provided
that `C² (m L + (m + 1) ln (1 / b)) ≤ (b - v)² (n - m)` at every step `0 < m < M` with
`b^{m+1} ≤ p_m`. At such a step `ln (1 / p_m) ≤ (m + 1) ln (1 / b)`, so the error term is at most
`b - v`; at the other steps `p_{m+1} ≤ p_m < b^{m+1}` already, and the first step gives
`p_1 ≤ v`. Holenstein's induction uses `b = (1 + v) / 2` (`le_pow_floor_of_step`). -/
theorem le_pow_of_step {b : ℝ} (hb : 0 < b) (hvb : v ≤ b) (hp0 : p 0 = 1)
    (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m))))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → b ^ (m + 1) ≤ p m →
      C ^ 2 * (m * L + (m + 1) * Real.log (1 / b)) ≤ (b - v) ^ 2 * (n - m)) :
    p M ≤ b ^ M := by
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm => hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using (le_of_step_zero hp0 (by omega) hstep).trans hvb
    have hnm : (0 : ℝ) < n - m := sub_pos.2 (Nat.cast_lt.2 hmn)
    -- `ln (1 / p_m) ≤ (m + 1) ln (1 / b)`.
    have hlog : Real.log (1 / p m) ≤ (m + 1) * Real.log (1 / b) := by real_log [hsmall]
    have herr : C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m)) ≤ b - v :=
      calc C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m))
          ≤ |C| * Real.sqrt ((m * L + (m + 1) * Real.log (1 / b)) / (n - m)) :=
            by gcongr; exact le_abs_self C
        _ = Real.sqrt (C ^ 2 * ((m * L + (m + 1) * Real.log (1 / b)) / (n - m))) := by
            rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt ((b - v) ^ 2) := by
            gcongr
            rw [mul_div_assoc', div_le_iff₀ hnm]
            exact hcond m hm (by omega) hsmall
        _ = b - v := Real.sqrt_sq (sub_nonneg.2 hvb)
    calc p (m + 1) ≤ p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m))) :=
          hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith only [herr]) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- **The bound of Holenstein's Lemma 7.1** [Holenstein, Lemma 7.1, (7.4)][Holenstein2009]: under
the recursion of `le_pow_of_step` with `C ≥ 1`, `p_n ≤ ((1 + v) / 2)^⌊(1 - v)² n / (13 C² L)⌋`.
The ratio is Holenstein's `(1 + v) / 2`, and the induction runs while
`12 C² m L ≤ (1 - v)² (n - m)`. -/
theorem le_pow_floor_of_step (hv : 0 ≤ v) (hv1 : v ≤ 1) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m)))) :
    p n ≤ ((1 + v) / 2) ^ ⌊(1 - v) ^ 2 * n / (13 * C ^ 2 * L)⌋₊ := by
  set M := ⌊(1 - v) ^ 2 * n / (13 * C ^ 2 * L)⌋₊
  have hK : 0 < 13 * C ^ 2 * L := by positivity
  have hM' : 13 * (C ^ 2 * L * M) ≤ (1 - v) ^ 2 * n := by
    have := (le_div_iff₀' hK).1
      (Nat.floor_le (show 0 ≤ (1 - v) ^ 2 * n / (13 * C ^ 2 * L) by positivity))
    linarith only [this, show 13 * C ^ 2 * L * (M : ℝ) = 13 * (C ^ 2 * L * M) by ring]
  have hsq1 : (1 - v) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.2 hv1) (sub_le_self _ hv)
  have hCL : 1 ≤ C ^ 2 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hL
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hCLM : (M : ℝ) ≤ C ^ 2 * L * M := le_mul_of_one_le_left hM0 hCL
  have hcond : 12 * (C ^ 2 * L * M) ≤ (1 - v) ^ 2 * (n - M) := by
    rw [mul_sub]
    linarith only [hM', (mul_le_of_le_one_left hM0 hsq1).trans hCLM]
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).1 <| by
    linarith only [hM', hCLM, hM0, mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hsq1]
  refine (antitone_nat_of_succ_le hmono hMn).trans (le_pow_of_step (by linarith only [hv])
    (by linarith only [hv1]) hp0 hnn hmono hstep hMn fun k hk hkM _ => ?_)
  -- `ln (2 / (1 + v)) ≤ 1` and `k + 1 ≤ 2 k ≤ 2 k L`, so the left side is at most `3 C² M L`.
  have hlog : Real.log (1 / ((1 + v) / 2)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / ((1 + v) / 2) by positivity)
    have : 1 / ((1 + v) / 2) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith only [hv])
    linarith only [h, this]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hkM' : (k : ℝ) ≤ M := Nat.cast_le.2 hkM.le
  have h1 : (k : ℝ) * L + (k + 1) * Real.log (1 / ((1 + v) / 2)) ≤ 3 * (M * L) := by
    linarith only [hk1, le_mul_of_one_le_right (Nat.cast_nonneg k) hL,
      mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ k + 1),
      mul_le_mul_of_nonneg_right hkM' (by linarith only [hL] : (0 : ℝ) ≤ L)]
  calc C ^ 2 * (k * L + (k + 1) * Real.log (1 / ((1 + v) / 2)))
      ≤ C ^ 2 * (3 * (M * L)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
    _ = 12 * (C ^ 2 * L * M) / 4 := by ring
    _ ≤ (1 - v) ^ 2 * (n - k) / 4 := div_le_div_of_nonneg_right
        (hcond.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hkM' _) (sq_nonneg _)))
        (by norm_num)
    _ = ((1 + v) / 2 - v) ^ 2 * (n - k) := by ring

/-- **The bound of Holenstein's Theorem 2.5, in exponential form** [Holenstein, Lemma 7.1, (7.2)
and (7.7)][Holenstein2009]: under the recursion of `le_pow_of_step` with `C ≥ 1`,
`p_n ≤ 2 (1 - (1 - v)³ / (26 C²))^{n / L}`. The factor `2` accounts for rounding the number of
steps down; Holenstein's `6000` corresponds to `26 C²` with `C = 15` (`26 · 225 = 5850`). For
`0 ≤ C ≤ 21`, `le_rpow_of_step` gives the bound with the constant `6000` and no factor `2`. -/
theorem le_two_mul_rpow_of_step (hv : 0 ≤ v) (hv1 : v ≤ 1) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m)))) :
    p n ≤ 2 * (1 - (1 - v) ^ 3 / (26 * C ^ 2)) ^ ((n : ℝ) / L) := by
  set b := (1 + v) / 2
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by simp only [b]; linarith only [hv1]
  have hbhalf : 1 / 2 ≤ b := by simp only [b]; linarith only [hv]
  set a := (1 - v) ^ 2 / (13 * C ^ 2)
  set x := (1 - v) ^ 2 * n / (13 * C ^ 2 * L)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).2 <|
    (pow_le_one₀ (sub_nonneg.2 hv1) (sub_le_self _ hv)).trans
      (by linarith only [one_le_pow₀ hC (n := 2)])
  have hx : x = a * (n / L) := by simp only [x, a]; field_simp
  have hfloor := le_pow_floor_of_step hv hv1 hC hL hp0 hnn hmono hstep
  -- Round the number of steps down at the cost of a factor `2`.
  have hround : b ^ ⌊x⌋₊ ≤ 2 * b ^ x := by real_log [hbhalf, hb1, Nat.lt_floor_add_one x]
  -- Bernoulli's inequality for the exponent `a ∈ [0, 1]`.
  have hbern : b ^ a ≤ 1 - (1 - v) ^ 3 / (26 * C ^ 2) := by
    have h := rpow_one_add_le_one_add_mul_self (s := -((1 - v) / 2)) (by linarith only [hv]) ha0 ha1
    have hb : 1 + -((1 - v) / 2) = b := by simp only [b]; ring
    rw [hb] at h
    exact h.trans_eq (by simp only [a]; field_simp; ring)
  calc p n ≤ b ^ ⌊x⌋₊ := hfloor
    _ ≤ 2 * b ^ x := hround
    _ = 2 * (b ^ a) ^ ((n : ℝ) / L) := by rw [hx, Real.rpow_mul hb0.le]
    _ ≤ 2 * (1 - (1 - v) ^ 3 / (26 * C ^ 2)) ^ ((n : ℝ) / L) := by gcongr

/-- **The bound of Holenstein's Theorem 2.5 from the recursion**: under the recursion of
`le_pow_of_step` with `0 ≤ C ≤ 21`, `p_n ≤ (1 - (1 - v)³ / 6000)^{n / L}`. This is the bound that
Holenstein derives from Lemma 7.1 in (7.7) [Holenstein, Lemma 7.1 and (7.4)–(7.7)][Holenstein2009],
with the rounding accounted for.

The proof sharpens Holenstein's bookkeeping in (7.4) and (7.7) instead of following it; the paper
neither states nor proves this lemma. His (7.4) raises `(1 + v) / 2` to the power
`(1 - v)² n / (13 c ℓ)` and ignores that the number of steps is an integer; accounting for that
rounding with his ratio costs the factor `2` of `le_two_mul_rpow_of_step`. Here, with `u = 1 - v`:

* if `u² n / L ≤ 6000`, then already `p_n ≤ p_1 ≤ v` lies below the bound;
* otherwise `le_pow_of_step` runs `⌊u² n / (1000 L)⌋ ≥ (u² / 1200) (n / L)` steps with the
  ratio `b = 1 - u / 5`, and Bernoulli's inequality gives `b^{u² / 1200} ≤ 1 - u³ / 6000`. A step
  with `b^{m+1} ≤ p_m ≤ v ≤ b^5` has `m ≥ 4`, so the induction needs only
  `(25 / 16) (21 / 16) C² + 1 ≤ 1000`, which holds for `C ≤ 21`.

The range covers Holenstein's constant `C = 15` of (7.6), and also `C = 27 / √2 ≈ 19.09`. The
library's Corollary 5.3, `Cslib.Probability.CorrelatedSampling.isEmbeddable_diag_of_dist_le`, has
the constant `7 ε₁ + 2 ε₂` where Holenstein's has `3 ε₁ + 2 ε₂`. In his derivation of (6.2) and
(7.6), `ε₁` and `ε₂` each sum to at most `3 ε_Tot` by (6.15) and (6.16), so this turns
`15 = 3 (3 + 2)` into `27 = 3 (7 + 2)`. The factor `1 / √2` comes from the library's Lemma 4.1,
which bounds the sum of squared distances by `ln (1 / Pr[W]) / 2` in nats where Holenstein's (4.1)
has `log₂ (1 / Pr[W])`. -/
theorem le_rpow_of_step (hv : 0 ≤ v) (hv1 : v ≤ 1) (hC0 : 0 ≤ C) (hC : C ≤ 21) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt ((m * L + Real.log (1 / p m)) / (n - m)))) :
    p n ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  have hp1 : p 1 ≤ v := le_of_step_zero hp0 hn hstep
  set u := 1 - v with hu
  have hu0 : 0 ≤ u := sub_nonneg.2 hv1
  have hu1 : u ≤ 1 := sub_le_self _ hv
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  set t := (n : ℝ) / L with ht
  have hL0 : 0 < L := by positivity
  have ht0 : 0 ≤ t := by positivity
  have htL : t * L = n := by rw [ht]; field_simp
  have hr0 : 0 < 1 - u ^ 3 / 6000 := by linarith only [pow_le_one₀ hu0 hu1 (n := 3)]
  have hr1 : 1 - u ^ 3 / 6000 ≤ 1 := sub_le_self _ (by positivity)
  rcases le_or_gt (u ^ 2 * t) 6000 with hA | hB
  · -- Few steps: `p_n ≤ p_1 ≤ v = 1 - u` is already below the bound.
    calc p n ≤ p 1 := hanti hn
      _ ≤ 1 - u := by linarith only [hp1, hu]
      _ ≤ (1 - u ^ 3 / 6000) ^ t := by
        rcases le_total t 1 with ht1 | ht1
        · calc 1 - u ≤ 1 - u ^ 3 / 6000 := by
                linarith only [mul_le_of_le_one_right hu0 hu2, pow_succ' u 2, pow_nonneg hu0 3]
            _ = (1 - u ^ 3 / 6000) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 - u ^ 3 / 6000) ^ t := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ht1
        · -- Bernoulli's inequality for the exponent `t ≥ 1`.
          refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (s := -(u ^ 3 / 6000))
            (by linarith only [hr0]) ht1)
          linarith only [mul_le_mul_of_nonneg_left hA hu0,
            show t * -(u ^ 3 / 6000) = -(u * (u ^ 2 * t)) / 6000 by ring]
  -- Many steps: run the induction with the ratio `b = 1 - u / 5`.
  set b := 1 - u / 5 with hb
  have hu_pos : 0 < u := hu0.lt_of_ne fun h => by rw [← h] at hB; norm_num at hB
  have hb0 : 0 < b := by linarith only [hb, hu1]
  have hb1 : b < 1 := by linarith only [hb, hu_pos]
  -- `v = 1 - u ≤ (1 - u / 5)^5`, by Bernoulli's inequality.
  have hb5 : 1 - u ≤ b ^ 5 := by
    have h := one_add_mul_le_pow (a := -(u / 5)) (by linarith only [hu1]) 5
    rw [← sub_eq_add_neg, ← hb] at h
    cast_linarith [h]
  have hlogb : Real.log (1 / b) ≤ 1 / 4 := by
    linarith only [Real.log_le_sub_one_of_pos (div_pos one_pos hb0),
      (div_le_iff₀ hb0).2 (by linarith only [hb, hu1] : 1 ≤ 5 / 4 * b)]
  set M := ⌊u ^ 2 * t / 1000⌋₊
  have hMle : (M : ℝ) ≤ u ^ 2 * t / 1000 := Nat.floor_le (by positivity)
  have hMgt : u ^ 2 * t / 1000 < M + 1 := Nat.lt_floor_add_one _
  have hML : 1000 * (M * L) ≤ u ^ 2 * n :=
    calc 1000 * (M * L) ≤ 1000 * (u ^ 2 * t / 1000 * L) := by gcongr
      _ = u ^ 2 * n := by rw [← htL]; ring
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).1 <| by
    linarith only [hMle, div_le_self (Nat.cast_nonneg n) hL, ht0, mul_le_of_le_one_left ht0 hu2]
  have hpM := le_pow_of_step hb0 (by linarith only [hu, hb, hu0]) hp0 hnn hmono hstep hMn
    fun m hm hmM hbm => by
    -- A step that needs the error bound has `m ≥ 4`, because `p_m ≤ p_1 ≤ v ≤ b^5`.
    have h5 : b ^ (m + 1) ≤ b ^ 5 :=
      hbm.trans ((hanti hm).trans (hp1.trans (by linarith only [hu, hb5])))
    have hm4 : (4 : ℝ) ≤ m :=
      mod_cast Nat.le_of_succ_le_succ ((pow_le_pow_iff_right_of_lt_one₀ hb0 hb1).1 h5)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hmL : (m : ℝ) ≤ m * L := le_mul_of_one_le_right hm0 hL
    have hX : (m : ℝ) * L + (m + 1) * Real.log (1 / b) ≤ 21 / 16 * (m * L) := by
      linarith only [hm4, hmL, mul_le_mul_of_nonneg_left hlogb (by positivity : (0 : ℝ) ≤ m + 1)]
    have hmn : 1000 * (m * L) ≤ u ^ 2 * n := le_trans (by gcongr) hML
    have hum : u ^ 2 * m ≤ m * L := (mul_le_of_le_one_left hm0 hu2).trans hmL
    have hC2 : C ^ 2 ≤ 441 := (pow_le_pow_left₀ hC0 hC 2).trans_eq (by norm_num)
    have hbv : (b - v) ^ 2 * (n - m) = 16 / 25 * (u ^ 2 * n) - 16 / 25 * (u ^ 2 * m) := by
      simp only [b, u]; ring
    calc C ^ 2 * (m * L + (m + 1) * Real.log (1 / b))
        ≤ C ^ 2 * (21 / 16 * (m * L)) := mul_le_mul_of_nonneg_left hX (sq_nonneg C)
      _ ≤ 441 * (21 / 16 * (m * L)) := mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ ≤ (b - v) ^ 2 * (n - m) := by
          rw [hbv]
          linarith only [hmn, hum, (by positivity : (0 : ℝ) ≤ m * L)]
  -- The number of steps is at least `u² t / 1200`, since `u² t > 6000`.
  have hMx : u ^ 2 / 1200 * t ≤ M := by
    linarith only [hB, hMgt, div_mul_eq_mul_div (u ^ 2) 1200 t]
  have hbern : b ^ (u ^ 2 / 1200) ≤ 1 - u ^ 3 / 6000 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(u / 5)) (by linarith only [hu1])
      (by positivity : 0 ≤ u ^ 2 / 1200) (by linarith only [hu2])
    rw [← sub_eq_add_neg, ← hb] at h
    exact h.trans_eq (by ring)
  exact (hanti hMn).trans (hpM.trans (by real_log [hb1.le, hMx, hbern]))

/-- **Exponential bound for the answer-size-independent (`L = 0`) recursion**:
if `p_0 = 1`, `p` is nonnegative and nonincreasing, `v ∈ [0, 1]`, `C ≤ 20`, and every step
satisfies `p_{m+1} ≤ p_m (v + C √(ln (1 / p_m) / (n - m)))`, then
`p_n ≤ exp (-((1 - v)² n / 3200))`.

This is the `L = 0` counterpart of `le_rpow_of_step` used for projection games
(`CslibFrontier/Computability/PCP/ParallelRepetition/Projection.lean`). For `n = 0` both sides are
`1`; for `n = 1`, `p_1 ≤ v` follows from the first step; for `n ≥ 2`, either
`p_M ≤ exp (-((1 - v)² n / 3200))` at `M = ⌊n / 2⌋` already, or
`ln (1 / p_m) / (n - m) ≤ (1 - v)² / 1600` for every `m < M`, yielding
`p_M ≤ (1 - (1 - v) / 2)^M ≤ exp (-(1 - v) n / 6) ≤ exp (-((1 - v)² n / 3200))`. -/
theorem le_exp_of_step (hv : 0 ≤ v) (hv1 : v ≤ 1) (hC : C ≤ 20)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt (Real.log (1 / p m) / (n - m)))) :
    p n ≤ Real.exp (-((1 - v) ^ 2 * (n : ℝ) / 3200)) := by
  set u := 1 - v with hu
  have hu0 : 0 ≤ u := sub_nonneg.2 hv1
  have hu1 : u ≤ 1 := sub_le_self _ hv
  have hu2 : u ^ 2 ≤ u := by simpa only [sq] using mul_le_of_le_one_right hu0 hu1
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  rcases eq_or_lt_of_le hu0 with hu_eq | hupos
  · rw [← hu_eq]
    simpa using le_one_of_antitone hp0 hmono n
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [hp0]
    · have hp1 : p 1 ≤ v := by
        simpa [hp0] using hstep 0 Nat.zero_lt_one
      have hexp1 : 1 - u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
      have hexp2 : Real.exp (-u) ≤ Real.exp (-(u ^ 2 * ((1 : ℕ) : ℝ) / 3200)) :=
        Real.exp_le_exp.mpr (by cast_linarith [hu0, hu2])
      exact (hp1.trans_eq (by linarith only [hu])).trans (hexp1.trans hexp2)
  set M : ℕ := n / 2
  have hMn : M ≤ n := by omega
  have hM_ge : (n : ℝ) / 3 ≤ (M : ℝ) := by cast_linarith [show n ≤ 3 * M by omega]
  have hpn_le_pM : p n ≤ p M := hanti hMn
  by_cases hdone : p M ≤ Real.exp (-(u ^ 2 * (n : ℝ) / 3200))
  · exact hpn_le_pM.trans hdone
  push Not at hdone
  have hstep_half : ∀ m < M, p (m + 1) ≤ p m * (1 - u / 2) := by
    intro m hm
    have hpm_gt : Real.exp (-(u ^ 2 * (n : ℝ) / 3200)) < p m :=
      hdone.trans_le (hanti hm.le)
    have hpm_pos : 0 < p m := (Real.exp_pos _).trans hpm_gt
    have hlog_lt : Real.log (1 / p m) ≤ u ^ 2 * (n : ℝ) / 3200 := by real_log [hpm_gt]
    have hden : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) := by cast_linarith [show 2 * m ≤ n by omega]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfrac : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤ u ^ 2 / 1600 := by
      have h1 : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤
          (u ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) :=
        div_le_div₀ (by positivity) hlog_lt (by positivity) hden
      have h2 : (u ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) = u ^ 2 / 1600 := by
        field_simp [hn_pos.ne']
        ring
      linarith only [h1, h2]
    have hsqrt : Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ u / 40 := by
      have hsq : Real.sqrt (u ^ 2 / 1600) = u / 40 := by
        rw [show u ^ 2 / 1600 = (u / 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      exact hsq ▸ Real.sqrt_le_sqrt hfrac
    have herr : C * Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ u / 2 :=
      calc C * Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)))
          ≤ 20 * (u / 40) := mul_le_mul hC hsqrt (Real.sqrt_nonneg _) (by norm_num)
        _ = u / 2 := by ring
    exact (hstep m (by omega)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hu, herr]) (hnn m))
  have hpM_le : p M ≤ (1 - u / 2) ^ M := by
    have hind : ∀ m ≤ M, p m ≤ (1 - u / 2) ^ m := by
      intro m hm
      induction m with
      | zero => simp [hp0]
      | succ m ih =>
        calc p (m + 1) ≤ p m * (1 - u / 2) := hstep_half m hm
          _ ≤ (1 - u / 2) ^ m * (1 - u / 2) :=
              mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) (by linarith only [hu1])
          _ = (1 - u / 2) ^ (m + 1) := (pow_succ _ _).symm
    exact hind M le_rfl
  have hpow_exp : (1 - u / 2) ^ M ≤ Real.exp (-(u ^ 2 * (n : ℝ) / 3200)) := by
    refine Real.one_sub_pow_le_exp (by linarith only [hu1]) ?_
    have hM_mul : u / 2 * ((n : ℝ) / 3) ≤ u / 2 * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_ge (by positivity)
    have hu2n : u ^ 2 * (n : ℝ) ≤ u * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hu2 (Nat.cast_nonneg n)
    linarith only [hM_mul, hu2n, hu0, show (0 : ℝ) ≤ u * (n : ℝ) by positivity]
  exact hpn_le_pM.trans (hpM_le.trans hpow_exp)

/-- **Holenstein's `L = 0` recursion** ([Holenstein, Section 8, Lemma 8.6, p. 161][Holenstein2009]),
proved directly via `le_pow_of_step`: if `p 0 = 1`, `p` is nonnegative and nonincreasing, `v ≤ 1`,
`C ^ 2 ≤ 50`, and every step satisfies
`p (m + 1) ≤ p m * (v + C * √(ln (1 / p m) / (n - m)))`, then
`p n ≤ (1 - (1 - v) ^ 2 / 1000) ^ n`. No lower bound on `v` or sign assumption on `C` is needed:
`n = 0` gives `1 ≤ 1`, and `n > 0` forces `0 ≤ p 1 ≤ v`. -/
theorem noSignaling_le_pow_of_step (hv1 : v ≤ 1) (hC : C ^ 2 ≤ 50)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt (Real.log (1 / p m) / (n - m)))) :
    p n ≤ (1 - (1 - v) ^ 2 / 1000) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  have hp1 : p 1 ≤ v := by simpa [hp0] using hstep 0 hn
  have hv : 0 ≤ v := (hnn 1).trans hp1
  set u := 1 - v with hu
  have hu0 : 0 ≤ u := sub_nonneg.mpr hv1
  have hu1 : u ≤ 1 := sub_le_self _ hv
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  rcases le_or_gt (u * (n : ℝ)) 1000 with hsmall | hbig
  · have hbern := one_add_mul_le_pow (a := -(u ^ 2 / 1000)) (by linarith) n
    rw [← sub_eq_add_neg] at hbern
    have h1 : 1 - u ≤ 1 + (n : ℝ) * -(u ^ 2 / 1000) := by
      rw [show (n : ℝ) * -(u ^ 2 / 1000) = -(u * (u * (n : ℝ))) / 1000 by ring]
      nlinarith
    exact (hanti hn).trans (hp1.trans (by linarith))
  have hupos : 0 < u := hu0.lt_of_ne fun h => by
    rw [← h, zero_mul] at hbig
    norm_num at hbig
  set b := 1 - u / 2 with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hlogb : Real.log (1 / b) ≤ u :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hb0)).trans <| by
      linarith [(div_le_iff₀ hb0).mpr (by nlinarith : (1 : ℝ) ≤ (1 + u) * b)]
  set M := ⌊u * (n : ℝ) / 210⌋₊
  have hMle : (M : ℝ) ≤ u * (n : ℝ) / 210 := Nat.floor_le (by positivity)
  have hMgt : u * (n : ℝ) / 210 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hun : u * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) hu1
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).mp (by linarith)
  have hpM : p M ≤ b ^ M := le_pow_of_step (v := v) (C := C) (L := 0)
    hb0 (by linarith) hp0 hnn hmono (by simpa only [mul_zero, zero_add] using hstep) hMn
    fun m _ hmM _ => by
      have hm1 : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
      have hlog_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb0).mpr hb1.le)
      have h1 : ((m : ℝ) + 1) * Real.log (1 / b) ≤ (u * (n : ℝ) / 210) * u :=
        mul_le_mul (hm1.trans hMle) hlogb hlog_nn (by positivity)
      have h2 := mul_le_mul hC h1 (mul_nonneg (by positivity) hlog_nn) (by norm_num)
      have hbv : (b - v) ^ 2 = u ^ 2 / 4 := by
        simp only [b, u]
        ring
      rw [mul_zero, zero_add, hbv]
      nlinarith [show (0 : ℝ) ≤ u ^ 2 by positivity]
  have hbern : b ^ (u / 300) ≤ 1 - u ^ 2 / 1000 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(u / 2)) (by linarith)
      (by positivity : (0 : ℝ) ≤ u / 300) (by linarith : u / 300 ≤ 1)
    rw [← sub_eq_add_neg, ← hb] at h
    linarith [show u / 300 * -(u / 2) = -(u ^ 2 / 600) by ring,
      show (0 : ℝ) ≤ u ^ 2 by positivity]
  have hpow : b ^ M ≤ (1 - u ^ 2 / 1000) ^ n := by
    calc b ^ M = b ^ (M : ℝ) := (Real.rpow_natCast b M).symm
      _ ≤ b ^ (u / 300 * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (by linarith)
      _ = (b ^ (u / 300)) ^ n := by rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ (1 - u ^ 2 / 1000) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hbern n
  exact (hanti hMn).trans (hpM.trans hpow)

/-- Build a greedy coordinate chain `∅ = C₀ ⊂ C₁ ⊂ ⋯ ⊂ Cₙ = univ` for an antitone set function
`f : Finset (Fin n) → ℝ` satisfying a one-step insertion bound `f (insert j C) ≤ step C.card (f C)`,
producing a nonincreasing sequence `p : ℕ → ℝ` with `p 0 = f ∅`, `p n = f Finset.univ`, every
`p m` equal to `f C` for some `C`, and `p (m + 1) ≤ step m (p m)` for every `m < n`. -/
theorem exists_antitone_chain {n : ℕ} (f : Finset (Fin n) → ℝ) (step : ℕ → ℝ → ℝ)
    (hanti : ∀ ⦃C D : Finset (Fin n)⦄, C ⊆ D → f D ≤ f C)
    (hstep : ∀ C : Finset (Fin n), C.card < n →
      ∃ j ∉ C, f (insert j C) ≤ step C.card (f C)) :
    ∃ p : ℕ → ℝ, p 0 = f ∅ ∧ p n = f Finset.univ ∧
      (∀ m, ∃ C : Finset (Fin n), p m = f C) ∧
      (∀ m, p (m + 1) ≤ p m) ∧
      ∀ m < n, p (m + 1) ≤ step m (p m) := by
  classical
  let next (C : Finset (Fin n)) : Finset (Fin n) :=
    if hC : C.card < n then insert (hstep C hC).choose C else C
  let seq (m : ℕ) : Finset (Fin n) := next^[m] ∅
  have hseq (m : ℕ) : seq (m + 1) = next (seq m) := Function.iterate_succ_apply' next m ∅
  have hcard : ∀ m ≤ n, (seq m).card = m := by
    intro m hm
    induction m with
    | zero => simp [seq]
    | succ k ih =>
      have hk : (seq k).card < n := by
        rw [ih (by omega)]
        omega
      rw [hseq, show next (seq k) = insert (hstep (seq k) hk).choose (seq k) from dite_eq_left hk,
        Finset.card_insert_of_notMem (hstep (seq k) hk).choose_spec.1, ih (by omega)]
  have hseq_n : seq n = Finset.univ :=
    Finset.eq_univ_of_card (seq n) ((hcard n le_rfl).trans (Fintype.card_fin n).symm)
  refine ⟨fun m => f (seq m), rfl, congrArg f hseq_n, fun m => ⟨seq m, rfl⟩,
    fun m => ?_, fun m hm => ?_⟩
  · dsimp only
    rw [hseq]
    refine hanti ?_
    dsimp only [next]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl
  · have hcm : (seq m).card = m := hcard m hm.le
    have hlt : (seq m).card < n := hcm.symm ▸ hm
    dsimp only
    rw [hseq, show next (seq m) = insert (hstep (seq m) hlt).choose (seq m) from dite_eq_left hlt]
    simpa only [hcm] using (hstep (seq m) hlt).choose_spec.2

/-- **Holenstein-style 1/8-root induction**: if `p 0 = 1`, `p` is nonnegative and nonincreasing,
`0 ≤ L`, and every step satisfies
`p (m + 1) ≤ p m * (v + C * ((m * L + log (1 / p m)) / (n - m)) ^ (1 / 8))`,
then `p M ≤ b ^ M` whenever `C ^ 8 * (m * L + (m + 1) * log (1 / b)) ≤ (b - v) ^ 8 * (n - m)`
holds at every `0 < m < M` with `b ^ (m + 1) ≤ p m`. No sign assumption on `C` is needed: when
`C < 0`, nonnegativity of the radical gives `C * q ^ (1 / 8) ≤ 0 ≤ b - v` directly. -/
theorem le_pow_of_rpow_step {b : ℝ} (hb : 0 < b) (hvb : v ≤ b) (hL : 0 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8)))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → b ^ (m + 1) ≤ p m →
      C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) ≤
        (b - v) ^ 8 * ((n : ℝ) - m)) :
    p M ≤ b ^ M := by
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm => hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := hstep 0 hmn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0), mul_zero, one_mul] at h0
      simpa using h0.trans hvb
    have hnm : (0 : ℝ) < n - m := sub_pos.mpr (Nat.cast_lt.mpr hmn)
    have hpm_pos : 0 < p m := lt_of_lt_of_le (pow_pos hb _) hsmall
    have hlog_nn : 0 ≤ Real.log (1 / p m) :=
      Real.log_nonneg ((one_le_div hpm_pos).mpr (le_one_of_antitone hp0 hmono m))
    have hlog : Real.log (1 / p m) ≤ (m + 1 : ℝ) * Real.log (1 / b) := by real_log [hsmall]
    set q := ((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)
    have hq_nn : 0 ≤ q := div_nonneg (add_nonneg (by positivity) hlog_nn) hnm.le
    have herr : C * q ^ ((1 : ℝ) / 8) ≤ b - v := by
      rcases le_or_gt 0 C with hC0 | hC0
      · have hpow : (C * q ^ ((1 : ℝ) / 8)) ^ 8 ≤ (b - v) ^ 8 := by
          rw [mul_pow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)), ← Real.rpow_mul hq_nn]
          norm_num
          calc C ^ 8 * q
              ≤ C ^ 8 * (((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) / ((n : ℝ) - m)) := by
                dsimp only [q]
                gcongr
            _ = C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) / ((n : ℝ) - m) :=
                (mul_div_assoc _ _ _).symm
            _ ≤ (b - v) ^ 8 := (div_le_iff₀ hnm).mpr (hcond m hm (by omega) hsmall)
        exact (pow_le_pow_iff_left₀ (by positivity) (sub_nonneg.mpr hvb)
          (by norm_num : 8 ≠ 0)).mp hpow
      · exact (mul_nonpos_of_nonpos_of_nonneg hC0.le (Real.rpow_nonneg hq_nn _)).trans
          (sub_nonneg.mpr hvb)
    calc p (m + 1) ≤ p m * (v + C * q ^ ((1 : ℝ) / 8)) := hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- **Prefactor-free exponential bound from the 1/8-root recursion**:
if `1 ≤ C`, `1 ≤ L`, and `p` satisfies the 1/8-root coordinate step recurrence,
then `p n ≤ Real.exp (-((1 - v) ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L)))`.
No bounds on `v` are assumed: `n = 0` gives `1 ≤ 1`, `n > 0` forces `0 ≤ p 1 ≤ v`,
and `1 ≤ v` makes the exponent nonnegative since `9` is odd. -/
theorem le_exp_of_rpow_step (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8))) :
    p n ≤ Real.exp (-((1 - v) ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hp1 : p 1 ≤ v := by
    have h0 := hstep 0 hn
    simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
      Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0), mul_zero, one_mul] at h0
    exact h0
  have hv0 : 0 ≤ v := (hnn 1).trans hp1
  set u := 1 - v with hu
  rcases le_or_gt u 0 with hu_le | hu_pos
  · refine (le_one_of_antitone hp0 hmono n).trans (Real.one_le_exp ?_)
    have hnum : u ^ 9 * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide : Odd 9) hu_le) (Nat.cast_nonneg n)
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
  set t := u ^ 8 * (n : ℝ) / (8192 * C ^ 8 * L)
  rw [show -(u ^ 9 * (n : ℝ) / (8192 * C ^ 8 * L)) = -(u * t) by
    dsimp only [t]
    ring]
  by_cases ht1 : t ≤ 1
  · exact (antitone_nat_of_succ_le hmono hn).trans (hp1.trans
      ((by linarith [Real.add_one_le_exp (-u)] : v ≤ Real.exp (-u)).trans
        (Real.exp_le_exp.mpr (by nlinarith))))
  set b := 1 - u / 2 with hb
  set M := ⌊3 * t⌋₊
  have hu1 : u ≤ 1 := by linarith
  have hb_pos : 0 < b := by linarith
  have hlogb : Real.log (1 / b) ≤ L := by
    have h1 : 1 / b ≤ 1 + u := (div_le_iff₀ hb_pos).mpr (by nlinarith)
    exact ((Real.log_le_log (one_div_pos.mpr hb_pos)
      (h1.trans (by linarith [Real.add_one_le_exp u]))).trans_eq (Real.log_exp u)).trans
      (by linarith)
  have hM_le : (M : ℝ) ≤ 3 * t := Nat.floor_le (by positivity)
  have hM_ge : 2 * t ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (3 * t)]
  have h3t_le : 3 * t ≤ (n : ℝ) / 2 := by
    rw [show 3 * t = 3 * (u ^ 8 * (n : ℝ)) / (8192 * C ^ 8 * L) by ring,
      div_le_iff₀ (by positivity)]
    have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu_pos.le hu1
    have hKL : 8192 ≤ 8192 * C ^ 8 * L := by nlinarith [one_le_pow₀ hC (n := 8)]
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have hMn : M ≤ n := by exact_mod_cast (hM_le.trans (by linarith : 3 * t ≤ (n : ℝ)))
  have hpM : p M ≤ b ^ M := by
    refine le_pow_of_rpow_step hb_pos (by linarith) (by linarith) hp0 hnn hmono hstep hMn
      fun m hm hmM _ => ?_
    have hm_le : (m : ℝ) ≤ M := Nat.cast_le.mpr hmM.le
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have h1 : (m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b) ≤ 9 * t * L := by
      nlinarith [mul_le_mul_of_nonneg_left hlogb (show (0 : ℝ) ≤ m + 1 by positivity)]
    have hLHS : C ^ 8 * ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b)) ≤
        9 / 8192 * (u ^ 8 * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
        dsimp only [t]
        field_simp [show (C : ℝ) ≠ 0 by positivity, show L ≠ 0 by positivity])
    rw [show (b - v) ^ 8 = u ^ 8 / 256 by
      dsimp only [b, u]
      ring]
    nlinarith [show 0 ≤ u ^ 8 by positivity, show 0 ≤ u ^ 8 * (n : ℝ) by positivity]
  exact (antitone_nat_of_succ_le hmono hMn).trans
    (hpM.trans (Real.one_sub_pow_le_exp (by linarith) (by nlinarith)))

/-- **Holenstein-style fourth-root coordinate induction**: if `p 0 = 1`, `p` is nonnegative and
nonincreasing, `0 < lam ≤ 1`, and every step `m < n` satisfies
`p (m + 1) ≤ p m * (1 - ε + 3 * √(√δ) / √lam + √(δ / 2))` with
`δ = (m * L + log (1 / p m)) / (n - m)`, then `p M ≤ (1 - ε / 2) ^ M` for `M ≤ n` whenever the
error stays below `ε ^ 4 * lam ^ 2 / 4096` at every active step `0 < m < M`. No side bounds on `ε`
are assumed: `ε ≤ 0` gives `p M ≤ 1 ≤ (1 - ε / 2) ^ M`, `M = 0` gives `1 ≤ 1`, and `M > 0` forces
`0 ≤ p 1 ≤ 1 - ε`. -/
theorem le_pow_of_fourthRoot_step {ε lam L : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤ p m * (1 - ε +
      3 * Real.sqrt (Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m))) /
        Real.sqrt lam +
      Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m) / 2)))
    {M : ℕ} (hMn : M ≤ n)
    (hcond : ∀ m : ℕ, 0 < m → m < M → (1 - ε / 2) ^ (m + 1) ≤ p m →
      ((m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / (1 - ε / 2))) / ((n : ℝ) - m) ≤
        ε ^ 4 * lam ^ 2 / 4096) :
    p M ≤ (1 - ε / 2) ^ M := by
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact (le_one_of_antitone hp0 hmono M).trans (one_le_pow₀ (by linarith))
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [hp0]
  have hε1 : ε ≤ 1 := by
    have h0 := hstep 0 (lt_of_lt_of_le hM hMn)
    simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
      Real.sqrt_zero, mul_zero, one_mul] at h0
    linarith [hnn 1]
  set b : ℝ := 1 - ε / 2 with hb
  have hb_pos : 0 < b := by linarith
  clear hM
  induction M with
  | zero => simp [hp0]
  | succ m ih =>
    have hmn : m < n := by omega
    have IH := ih (by omega) fun k hk hkm => hcond k hk (by omega)
    by_cases hsmall : p m < b ^ (m + 1)
    · exact (hmono m).trans hsmall.le
    push Not at hsmall
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := hstep 0 hmn
      simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
        Real.sqrt_zero, mul_zero, one_mul] at h0
      simpa [b] using h0.trans (by linarith)
    have hnm : (0 : ℝ) < n - m := sub_pos.mpr (Nat.cast_lt.mpr hmn)
    have hlog : Real.log (1 / p m) ≤ (m + 1 : ℝ) * Real.log (1 / b) := by real_log [hsmall]
    let δ := ((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)
    have hδ_le : δ ≤ ε ^ 4 * lam ^ 2 / 4096 :=
      (div_le_div_of_nonneg_right (add_le_add_right hlog _) hnm.le).trans
        (hcond m hm (by omega) hsmall)
    have hrt4 : Real.sqrt (Real.sqrt δ) ≤ ε * Real.sqrt lam / 8 := by
      have h1 : Real.sqrt δ ≤ ε ^ 2 * lam / 64 := (Real.sqrt_le_sqrt hδ_le).trans_eq (by
        rw [show ε ^ 4 * lam ^ 2 / 4096 = (ε ^ 2 * lam / 64) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [show ε ^ 2 * lam / 64 = (ε / 8) ^ 2 * lam by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring)
    have ht1 : 3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam ≤ 3 * ε / 8 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam0)]
      linarith [mul_le_mul_of_nonneg_left hrt4 (by norm_num : (0 : ℝ) ≤ 3)]
    have ht2 : Real.sqrt (δ / 2) ≤ ε / 8 := by
      have hle : δ / 2 ≤ (ε / 8) ^ 2 := by
        have hε2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num : 2 ≤ 4)
        have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ε]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    calc p (m + 1) ≤ p m * (1 - ε + 3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam +
          Real.sqrt (δ / 2)) := hstep m hmn
      _ ≤ p m * b := mul_le_mul_of_nonneg_left (by linarith) (hnn m)
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_right IH hb_pos.le
      _ = b ^ (m + 1) := (pow_succ _ _).symm

/-- **Threshold-free exponential bound from the fourth-root coordinate step recurrence**: for all
`n : ℕ`, `0 ≤ lam ≤ 1`, and `1 ≤ L`,
`p n ≤ Real.exp (-(1 / 80000) * ε ^ 5 * lam ^ 2 * n / L)`. No side bounds on `ε` are assumed:
`n = 0` gives `1 ≤ 1`, `n > 0` forces `0 ≤ p 1 ≤ 1 - ε`, `ε ≤ 0` makes the exponent nonnegative
since `5` is odd, and `lam = 0` gives `exp 0 = 1`. -/
theorem le_exp_of_fourthRoot_step {ε lam L : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hL : 1 ≤ L)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤ p m * (1 - ε +
      3 * Real.sqrt (Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m))) /
        Real.sqrt lam +
      Real.sqrt (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m) / 2))) :
    p n ≤ Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * lam ^ 2 * (n : ℝ) / L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hp1 : p 1 ≤ 1 - ε := by
    have h0 := hstep 0 hn
    simp only [hp0, Nat.cast_zero, zero_mul, div_one, Real.log_one, add_zero, zero_div,
      Real.sqrt_zero, mul_zero, one_mul] at h0
    linarith
  have hε1 : ε ≤ 1 := by linarith [hnn 1]
  rcases le_or_gt ε 0 with hε0 | hε0
  · refine (le_one_of_antitone hp0 hmono n).trans (Real.one_le_exp ?_)
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (Odd.pow_nonpos (by decide : Odd 5) hε0)) (sq_nonneg lam)) (Nat.cast_nonneg n))
      (by positivity)
  rcases hlam0.eq_or_lt with rfl | hlam0
  · simpa using le_one_of_antitone hp0 hmono n
  set t : ℝ := ε ^ 4 * lam ^ 2 * (n : ℝ) / (80000 * L) with ht
  rw [show -(1 / 80000 : ℝ) * ε ^ 5 * lam ^ 2 * (n : ℝ) / L = -(ε * t) by
    rw [ht]
    ring]
  by_cases ht1 : t ≤ 1
  · exact (antitone_nat_of_succ_le hmono hn).trans (hp1.trans
      ((by linarith [Real.add_one_le_exp (-ε)] : 1 - ε ≤ Real.exp (-ε)).trans
        (Real.exp_le_exp.mpr (by nlinarith))))
  push Not at ht1
  set b : ℝ := 1 - ε / 2 with hb
  have hb_pos : 0 < b := by linarith
  have hlogb : Real.log (1 / b) ≤ L := by
    have h1 : 1 / b ≤ 1 + ε := (div_le_iff₀ hb_pos).mpr (by nlinarith)
    exact ((Real.log_le_log (one_div_pos.mpr hb_pos)
      (h1.trans (by linarith [Real.add_one_le_exp ε]))).trans_eq (Real.log_exp ε)).trans
      (by linarith)
  set M : ℕ := ⌊3 * t⌋₊ with hM
  have hM_le : (M : ℝ) ≤ 3 * t := Nat.floor_le (by positivity)
  have hM_ge : 2 * t ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (3 * t)]
  have h3t_le : 3 * t ≤ (n : ℝ) / 2 := by
    have hnum : ε ^ 4 * lam ^ 2 ≤ 1 := by
      nlinarith [pow_le_one₀ hε0.le hε1 (n := 4), pow_le_one₀ hlam0.le hlam1 (n := 2),
        pow_nonneg hε0.le 4]
    rw [show 3 * t = 3 * (ε ^ 4 * lam ^ 2) * (n : ℝ) / (80000 * L) by
        rw [ht]
        ring, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hMn : M ≤ n := by exact_mod_cast hM_le.trans (by linarith : 3 * t ≤ (n : ℝ))
  have hpM : p M ≤ b ^ M := le_pow_of_fourthRoot_step hlam0 hlam1 hp0 hnn hmono hstep hMn
    fun m hm hmM _ => by
      have hm_le : (m : ℝ) ≤ 3 * t := (Nat.cast_le.mpr hmM.le).trans hM_le
      have hnum : (m : ℝ) * L + (m + 1 : ℝ) * Real.log (1 / b) ≤ 9 * t * L := by
        nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm,
          mul_le_mul_of_nonneg_left hlogb (show (0 : ℝ) ≤ m + 1 by positivity)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc _ ≤ (9 * t * L) / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
        _ = 18 / 80000 * (ε ^ 4 * lam ^ 2) := by
            rw [ht]
            field_simp [hn_pos.ne', show L ≠ 0 by positivity]
            ring
        _ ≤ ε ^ 4 * lam ^ 2 / 4096 := by nlinarith [show 0 ≤ ε ^ 4 * lam ^ 2 by positivity]
  exact (antitone_nat_of_succ_le hmono hMn).trans
    (hpM.trans (Real.one_sub_pow_le_exp (by linarith) (by nlinarith)))

end Cslib.PCP.ParallelRepetition
