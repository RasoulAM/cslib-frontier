/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.BinomialTail

/-!
# Shannon's coding theorem for the binary symmetric channel: the strong converse

Above the capacity `1 - h₂(p)` of the binary symmetric channel `BSC_p`, where
`h₂(p) = Real.binEntropy p / Real.log 2` is the binary entropy in bits, the error probability of
every code tends to `1` exponentially fast: the **strong converse** of Shannon's noisy-channel
coding theorem for `BSC_p` [Guruswami, Rudra and Sudan, Theorem 6.3.1(2) and Remark
6.3.2][GuruswamiRudraSudan2019], due to Wolfowitz for discrete memoryless channels. The weak
converse (`CslibFrontier.Probability.BitString.BinarySymmetricChannel.Converse`) only bounds the
error
away from `0`.

The proof is the packing argument of [Guruswami, Rudra and Sudan, Section 6.3.1]
[GuruswamiRudraSudan2019], applied to the average error. For `p ≤ 1 / 2`, a noise pattern with at
least `a` flipped bits has probability at most `p ^ a (1 - p) ^ (n - a)`, and the decoding regions
`{y | D y = m}` partition the `2 ^ n` received words. So the average success probability of a code
with `|M|` messages is at most `T + 2 ^ n p ^ a (1 - p) ^ (n - a) / |M|`, where `T` is the
probability that fewer than `a` bits flip (`Cslib.BitString.one_sub_expect_decodingError_le`). With
`a = ⌈(p - γ) n⌉₊`, Hoeffding's inequality bounds `T` by `exp (-2 γ ^ 2 n)`, and
`p ^ a (1 - p) ^ (n - a) ≤ exp (-n (H(p) - γ log ((1 - p) / p)))` with `H(p)` in nats; for small
`γ > 0` both terms are exponentially small when `|M| ≥ 2 ^ (R n)` with `R > 1 - h₂(p)`. Crossover
probabilities `p > 1 / 2` reduce to `1 - p` by complementing the received word
(`Cslib.BitString.decodingError_symm`).

The source states the result for `0 ≤ p < 1 / 2` and the *maximal* error: some message is misdecoded
with probability more than `1 / 2`, or more than `1 - 2 ^ (-β n)` (Remark 6.3.2). The theorems here
bound the *average* error by `1 - 2 exp (-δ n)` for every `p ∈ [0, 1]` and every `n`, which implies
the maximal-error form. They take the rate strictly above capacity. The source's statement nominally
allows its slack `ε = 0`, a rate of exactly `1 - h₂(p)`, but its proof needs `ε > 0`, and that case
fails as stated: for `p = 0` and `k = n` the identity code never errs. The behaviour at capacity
depends on second-order terms and is not treated here. Together with
`Cslib.BitString.eventually_exists_code_decodingError_le` they determine the capacity of `BSC_p`
(`CslibFrontier.Probability.BitString.BinarySymmetricChannel.Capacity`). General discrete memoryless
channels and channels with feedback are not formalized here.

## Main results

* `Cslib.BitString.one_sub_expect_decodingError_le`: the packing bound on the average success
  probability.
* `Cslib.BitString.exists_pos_one_sub_two_mul_exp_le_expect_decodingError`: the strong converse,
  with average error at least `1 - 2 exp (-δ n)` for every length.
* `Cslib.BitString.eventually_one_sub_le_expect_decodingError`: the asymptotic form.
* `Cslib.BitString.eventually_exists_lt_decodingError`: the source's form, with some message
  misdecoded with probability more than any fixed `ε < 1`.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019], draft of
  26 August 2025
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators unitInterval

variable {ι : Type*} [Fintype ι] {M : Type*}

/-! ### The packing bound -/

private theorem le_one_sub_of_le_half {p : ℝ} (hp : p ≤ 1 / 2) : p ≤ 1 - p := by
  rw [le_sub_iff_add_le, ← add_halves (1 : ℝ)]
  exact add_le_add hp hp

/-- **The packing bound** behind the strong converse for `BSC_p`, `p ≤ 1 / 2`: for every code
`E : M → (ι → Bool)` with `|M|` messages, every decoder `D` and every `a : ℕ`, the average success
probability is at most `T + 2 ^ n p ^ a (1 - p) ^ (n - a) / |M|`, where `n = |ι|` and
`T = ∑_{k < a} C(n, k) p ^ k (1 - p) ^ (n - k)` is the probability that fewer than `a` bits flip.
A noise pattern of weight at least `a` has probability at most `p ^ a (1 - p) ^ (n - a)`, and the
decoding regions `{y | D y = m}` partition the `2 ^ n` received words. -/
theorem one_sub_expect_decodingError_le [Fintype M] [Nonempty M] (p : I) (hp : (p : ℝ) ≤ 1 / 2)
    (E : M → ι → Bool) (D : (ι → Bool) → M) (a : ℕ) :
    1 - 𝔼 m, decodingError p E D m ≤
      ∑ k ∈ range (Fintype.card ι + 1) with k < a,
          ((Fintype.card ι).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card ι - k) +
        2 ^ Fintype.card ι * ((p : ℝ) ^ a * (1 - p) ^ (Fintype.card ι - a)) / Fintype.card M := by
  classical
  have hp_le : (p : ℝ) ≤ 1 - p := le_one_sub_of_le_half hp
  set n := Fintype.card ι with hn
  set T := ∑ k ∈ range (n + 1) with k < a, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) with hT
  set q : ℝ := (p : ℝ) ^ a * (1 - p) ^ (n - a) with hq
  have hnn (k : ℕ) : 0 ≤ (p : ℝ) ^ k * (1 - p) ^ (n - k) :=
    mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _)
  have hT' : T = ∑ e : ι → Bool, bernoulliWeight p e * (if weight e < a then 1 else 0) := by
    rw [hT, sum_filter, ← bernoulliAverage,
      bernoulliAverage_comp_weight p (fun k => if k < a then 1 else 0)]
    simp only [mul_boole, ← hn]
  -- pointwise packing bound per message `m`
  have hmsg (m : M) : 1 - decodingError p E D m ≤
      T + q * ∑ e : ι → Bool, (if D (E m + e) = m then (1 : ℝ) else 0) := by
    conv_lhs => rw [← bernoulliAverage_const (ι := ι) p 1]
    rw [decodingError_eq_bernoulliAverage, ← bernoulliAverage_sub, bernoulliAverage,
      hT', mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases hD : D (E m + e) = m
    · by_cases hw : weight e < a
      · simpa only [hD, hw, ne_eq, not_true_eq_false, ite_true, ite_false, sub_zero, mul_one] using
          le_add_of_nonneg_right (hnn a)
      · simpa only [hD, hw, ne_eq, not_true_eq_false, ite_true, ite_false, sub_zero, mul_one,
          mul_zero, zero_add, bernoulliWeight_eq_pow_mul_pow, hq] using
          pow_mul_pow_sub_antitone p.property.1 hp_le (not_lt.mp hw) (weight_le e)
    · simp only [hD, ne_eq, not_false_eq_true, ite_true, ite_false, sub_self, mul_zero, add_zero]
      split_ifs <;> simp only [mul_one, mul_zero, le_rfl, bernoulliWeight_eq_pow_mul_pow, ← hn, hnn]
  -- the decoding regions partition the received words
  have hcount : ∑ m, ∑ e : ι → Bool, (if D (E m + e) = m then (1 : ℝ) else 0) = 2 ^ n := by
    trans ∑ m, ∑ y : ι → Bool, (if D y = m then (1 : ℝ) else 0)
    · exact sum_congr rfl fun m _ => Fintype.sum_equiv (Equiv.addLeft (E m)) _ _ fun _ => rfl
    · rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← hn]
  -- average over messages
  have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  rw [← expect_const (univ_nonempty (α := M)) (1 : ℝ), ← expect_sub_distrib,
    Fintype.expect_eq_sum_div_card, div_le_iff₀ hM, add_mul, div_mul_cancel₀ _ hM.ne',
    mul_comm T, mul_comm (2 ^ n : ℝ)]
  refine (sum_le_sum fun m _ => hmsg m).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, hcount, sum_const, card_univ, nsmul_eq_mul]

/-! ### The exponent -/

/-- The likelihood of a noise pattern of weight `a = ⌈(p - γ) n⌉₊` is at most
`exp (-n (H(p) - γ L))`, where `H(p) = Real.binEntropy p` is in nats and
`L = log (1 - p) - log p ≥ 0`. -/
private theorem pow_mul_pow_ceil_le {p γ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hγ : 0 ≤ γ) (n : ℕ) :
    p ^ ⌈(p - γ) * n⌉₊ * (1 - p) ^ (n - ⌈(p - γ) * n⌉₊) ≤
      Real.exp (-(n * (Real.binEntropy p - γ * (Real.log (1 - p) - Real.log p)))) := by
  rcases eq_or_lt_of_le hp0 with rfl | hpos
  · have h0 : (0 - γ) * n ≤ 0 := by
      rw [zero_sub, neg_mul, neg_nonpos]
      exact mul_nonneg hγ n.cast_nonneg
    simp only [Nat.ceil_eq_zero.mpr h0, pow_zero, one_mul, sub_zero, one_pow,
      Real.binEntropy_zero, Real.log_one, Real.log_zero, sub_self, mul_zero, neg_zero,
      Real.exp_zero, le_rfl]
  set a := ⌈(p - γ) * n⌉₊
  have hp_le : p ≤ 1 - p := le_one_sub_of_le_half hp
  have hq : 0 < 1 - p := hpos.trans_le hp_le
  have han : a ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left n.cast_nonneg
    ((sub_le_self p hγ).trans (hp_le.trans (sub_le_self 1 hpos.le))))
  have hgap : -(n * (Real.binEntropy p - γ * (Real.log (1 - p) - Real.log p))) -
      Real.log (p ^ a * (1 - p) ^ (n - a)) =
      ((a : ℝ) - (p - γ) * n) * (Real.log (1 - p) - Real.log p) := by
    rw [Real.log_mul (pow_pos hpos _).ne' (pow_pos hq _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub han, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog]
    ring
  rw [← Real.exp_log (mul_pos (pow_pos hpos _) (pow_pos hq _)), Real.exp_le_exp, ← sub_nonneg,
    hgap]
  exact mul_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) (sub_nonneg.mpr (Real.log_le_log hpos hp_le))

/-- Fewer than `⌈(p - γ) n⌉₊` of the `n` bits flip with probability at most `exp (-2 γ ^ 2 n)`, by
Hoeffding's inequality. -/
private theorem sum_filter_lt_ceil_le {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (n : ℕ) :
    ∑ k ∈ range (n + 1) with k < ⌈(p - γ) * n⌉₊, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      Real.exp (-(2 * γ ^ 2 * n)) := by
  have hterm (k : ℕ) := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose k))
    (pow_nonneg hp0 k)) (pow_nonneg (sub_nonneg.mpr hp1) (n - k))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero] using
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hterm k).trans_eq
        (sum_choose_mul_pow_eq_one 0 p)
  · refine (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
        le_sub_comm.mp <| by
          simpa only [sub_mul, mul_comm p n] using (Nat.lt_ceil.mp (mem_filter.mp hk).2).le⟩)
      fun k _ _ => hterm k).trans
      ((sum_filter_le_mul_sub_choose_mul_pow_le n hn hp0 hp1
        (mul_nonneg hγ n.cast_nonneg)).trans_eq (congrArg Real.exp ?_))
    rw [mul_pow, sq (n : ℝ), ← mul_assoc, ← mul_assoc,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'), neg_mul, neg_mul]

/-! ### The strong converse -/

/-- For `p ≤ 1 / 2` and `R` above capacity, the packing bound is exponentially small: there is
`δ > 0` such that for every length `n` and every `K ≥ 2 ^ (R n)` some cutoff `a` makes
`T + 2 ^ n p ^ a (1 - p) ^ (n - a) / K ≤ 2 exp (-δ n)`. -/
private theorem exists_pos_bound (p : I) (hp : (p : ℝ) ≤ 1 / 2) {R : ℝ}
    (hR : 1 - Real.binEntropy p / Real.log 2 < R) :
    ∃ δ > 0, ∀ (n : ℕ) (K : ℝ), 0 < K → R * n ≤ Real.logb 2 K → ∃ a : ℕ,
      ∑ k ∈ range (n + 1) with k < a, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) +
        2 ^ n * ((p : ℝ) ^ a * (1 - p) ^ (n - a)) / K ≤ 2 * Real.exp (-(δ * n)) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  let L : ℝ := Real.log (1 - p) - Real.log p
  have hL0 : 0 ≤ L := hp0.eq_or_lt.elim
    (fun h => by simp only [L, ← h, sub_zero, Real.log_one, Real.log_zero, sub_zero, le_rfl])
    (fun h => sub_nonneg.mpr (Real.log_le_log h (le_one_sub_of_le_half hp)))
  let g : ℝ := R * Real.log 2 + Real.binEntropy p - Real.log 2
  have hg0 : 0 < g := by
    have h := mul_lt_mul_of_pos_right hR hL2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hL2.ne'] at h
    exact sub_pos.mpr (sub_lt_iff_lt_add.mp h)
  let γ : ℝ := g / (2 * (L + 1))
  have hL1 : 0 < L + 1 := add_pos_of_nonneg_of_pos hL0 one_pos
  have hγ0 : 0 < γ := div_pos hg0 (mul_pos two_pos hL1)
  have hγL : γ * L ≤ g / 2 := calc
    γ * L ≤ γ * (L + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hγ0.le
    _ = g / 2 := by
      dsimp only [γ]
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hL1.ne']
  let δ : ℝ := min (2 * γ ^ 2) (g / 2)
  refine ⟨δ, lt_min (mul_pos two_pos (sq_pos_of_pos hγ0)) (half_pos hg0),
    fun n K hK hRK => ⟨⌈((p : ℝ) - γ) * n⌉₊, ?_⟩⟩
  set a := ⌈((p : ℝ) - γ) * n⌉₊
  have hT := sum_filter_lt_ceil_le hp0 p.property.2 hγ0.le n
  have hsecond : 2 ^ n * ((p : ℝ) ^ a * (1 - p) ^ (n - a)) / K ≤ Real.exp (-(g / 2 * n)) := by
    have h2K : (2 : ℝ) ^ n / K ≤ Real.exp ((n : ℝ) * Real.log 2 - R * n * Real.log 2) := by
      rw [← Real.exp_log (pow_pos two_pos n), Real.log_pow, ← Real.exp_log hK, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (sub_le_sub_left ((le_div_iff₀ hL2).mp hRK) _)
    rw [mul_div_right_comm]
    refine (mul_le_mul h2K (pow_mul_pow_ceil_le hp0 hp hγ0.le n)
      (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
    have hgap : -(g / 2 * n) - ((n : ℝ) * Real.log 2 - R * n * Real.log 2 +
        -(n * (Real.binEntropy p - γ * L))) = n * (g / 2 - γ * L) := by
      dsimp only [g]
      ring
    rw [hgap]
    exact mul_nonneg n.cast_nonneg (sub_nonneg.mpr hγL)
  have hδ {c : ℝ} (hc : δ ≤ c) : Real.exp (-(c * n)) ≤ Real.exp (-(δ * n)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc n.cast_nonneg))
  exact (add_le_add (hT.trans (hδ (min_le_left _ _)))
    (hsecond.trans (hδ (min_le_right _ _)))).trans_eq (two_mul _).symm

/-- **The strong converse of Shannon's noisy-channel coding theorem for the binary symmetric
channel**, with an exponential rate: for every `p ∈ [0, 1]` and every rate `R` above the capacity
`1 - h₂(p)`, there is `δ > 0` such that every code `E : M → (ι → Bool)` with
`log₂ |M| ≥ R n` messages of length `n = |ι|` has average error probability at least
`1 - 2 exp (-δ n)`, for every decoder `D` and every `n`.

This strengthens [Guruswami, Rudra and Sudan, Theorem 6.3.1(2) and Remark
6.3.2][GuruswamiRudraSudan2019], which take `0 ≤ p < 1 / 2` and bound the *maximal* error
below by `1 - 2 ^ (-β n)` for large `n`: here the *average* error is bounded, for every crossover
probability. -/
theorem exists_pos_one_sub_two_mul_exp_le_expect_decodingError (p : I) {R : ℝ}
    (hR : 1 - Real.binEntropy p / Real.log 2 < R) :
    ∃ δ > 0, ∀ {ι : Type*} [Fintype ι] {M : Type*} [Fintype M] [Nonempty M]
      (E : M → ι → Bool) (D : (ι → Bool) → M),
      R * Fintype.card ι ≤ Real.logb 2 (Fintype.card M) →
        1 - 2 * Real.exp (-(δ * Fintype.card ι)) ≤ 𝔼 m, decodingError p E D m := by
  wlog hp : (p : ℝ) ≤ 1 / 2 generalizing p
  · have hσ : (σ p : ℝ) ≤ 1 / 2 := by
      rw [unitInterval.coe_symm_eq, sub_le_iff_le_add]
      exact (add_halves (1 : ℝ)).symm.trans_le (add_le_add_right (le_of_not_ge hp) (1 / 2))
    obtain ⟨δ, hδ, h⟩ := this (σ p) (by rwa [unitInterval.coe_symm_eq, Real.binEntropy_one_sub]) hσ
    refine ⟨δ, hδ, fun {ι} _ {M} _ _ E D hM => ?_⟩
    simpa only [decodingError_symm] using h E (fun y => D fun i => !y i) hM
  obtain ⟨δ, hδ, h⟩ := exists_pos_bound p hp hR
  refine ⟨δ, hδ, fun {ι} _ {M} _ _ E D hM => ?_⟩
  obtain ⟨a, ha⟩ := h (Fintype.card ι) (Fintype.card M) (Nat.cast_pos.mpr Fintype.card_pos) hM
  exact sub_le_comm.mp ((one_sub_expect_decodingError_le p hp E D a).trans ha)

open Filter in
/-- **The strong converse for `BSC_p`**, asymptotic form: for every `p ∈ [0, 1]`, every rate
`R > 1 - h₂(p)` and every `ε > 0`, for all sufficiently large `n` every code with at least
`2 ^ (R n)` messages of length `n` has average error probability at least `1 - ε`, for every
decoder. -/
theorem eventually_one_sub_le_expect_decodingError (p : I) {R : ℝ}
    (hR : 1 - Real.binEntropy p / Real.log 2 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {M : Type*} [Fintype M] [Nonempty M] (E : M → BitString n)
      (D : BitString n → M), R * n ≤ Real.logb 2 (Fintype.card M) →
        1 - ε ≤ 𝔼 m, decodingError p E D m := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_one_sub_two_mul_exp_le_expect_decodingError p hR
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(δ * n))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)).const_mul 2
  filter_upwards [hlim.eventually (eventually_le_nhds hε)] with n hn M _ _ E D hM
  exact (sub_le_sub_left hn 1).trans
    (by simpa only [Fintype.card_fin] using h E D (by rwa [Fintype.card_fin]))

open Filter in
/-- **The strong converse for `BSC_p`** in the form of
[Guruswami, Rudra and Sudan, Theorem 6.3.1(2)][GuruswamiRudraSudan2019]: if `R > 1 - h₂(p)`,
then for all sufficiently large `n`, every encoder `E : {0, 1} ^ k → {0, 1} ^ n` with
`k ≥ R n` and every decoder `D` misdecode some message `m` with probability greater than `ε`, for
any fixed error level `ε < 1`. The source fixes the error level `1 / 2` and takes `0 ≤ p < 1 / 2`;
its rate slack, also called `ε` there, corresponds to `R - (1 - h₂(p)) > 0` here. The source
nominally allows slack `0`, but its proof needs a positive slack, and that case fails as stated
(`p = 0`, `k = n`, the identity code). -/
theorem eventually_exists_lt_decodingError (p : I) {R : ℝ}
    (hR : 1 - Real.binEntropy p / Real.log 2 < R) {ε : ℝ} (hε : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ), R * n ≤ k → ∀ (E : BitString k → BitString n)
      (D : BitString n → BitString k), ∃ m, ε < decodingError p E D m := by
  have hε' : 0 < (1 - ε) / 2 := half_pos (sub_pos.mpr hε)
  have hlt : ε < 1 - (1 - ε) / 2 := sub_pos.mp (by rwa [sub_right_comm, sub_half])
  filter_upwards [eventually_one_sub_le_expect_decodingError p hR hε'] with n hn k hk E D
  obtain ⟨m, -, hm⟩ := exists_lt_of_lt_expect univ_nonempty
    (hlt.trans_le (hn E D (by rwa [BitString.logb_card])))
  exact ⟨m, hm⟩

end Cslib.BitString
