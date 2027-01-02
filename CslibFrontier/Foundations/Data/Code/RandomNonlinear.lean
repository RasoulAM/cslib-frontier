/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Data.Nat.Choose.Cast

/-!
# Distance of random general codes

[GuruswamiRudraSudan2025], Exercise 4.5. A uniform encoder independently chooses one word
for each message. Distinct messages with equal images count as a pair at distance zero.
We count unordered close pairs. Even for overlapping pairs, resampling one unshared
coordinate shows that their indicators have zero covariance.
-/

namespace Cslib.Code

open Finset Real Filter
open scoped BigOperators Topology

variable {q n M : ℕ}

private noncomputable def prob (q n r : ℕ) : ℝ :=
  (∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j : ℕ) / (q : ℝ) ^ n

private noncomputable def hit (r : ℕ) (e : Fin M × Fin M)
    (C : Fin M → Fin n → Fin q) : ℝ :=
  if hammingDist (C e.1) (C e.2) ≤ r then 1 else 0

private theorem hit_mul [NeZero q] (r : ℕ) {i j : Fin M} (hij : i ≠ j)
    (g : (Fin M → Fin n → Fin q) → ℝ)
    (hg : ∀ C x, g (Function.update C j x) = g C) :
    (𝔼 C, hit r (i, j) C * g C) = prob q n r * 𝔼 C, g C := by
  rw [← Fintype.expect_expect_update _ j, mul_expect]
  refine expect_congr rfl fun C _ => ?_
  simp only [hg, hit, Function.update_self, Function.update_of_ne hij, ← expect_mul]
  rw [Fintype.expect_eq_sum_div_card, sum_boole,
    card_filter_hammingDist_le_eq_sum_choose_mul_pow (q := q) (fun _ => Fintype.card_fin _),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rfl

private theorem hit_mean [NeZero q] (r : ℕ) {e : Fin M × Fin M} (he : e.1 < e.2) :
    (𝔼 C : Fin M → Fin n → Fin q, hit r e C) = prob q n r := by
  simpa using hit_mul (q := q) (n := n) r he.ne (fun _ => 1) (fun _ _ => rfl)

private theorem hit_joint [NeZero q] (r : ℕ) {e f : Fin M × Fin M} (he : e.1 < e.2)
    (hf : f.1 < f.2) (h : e ≠ f) :
    (𝔼 C : Fin M → Fin n → Fin q, hit r e C * hit r f C) = prob q n r * prob q n r := by
  rcases show e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∨ e.1 ≠ f.1 ∧ e.1 ≠ f.2 by
    by_contra! h'
    exact h (Prod.ext (by omega) (by omega)) with ha | ha
  · rw [hit_mul r he.ne (hit r f) (by
      intro C x
      simp [hit, Function.update_of_ne ha.1.symm, Function.update_of_ne ha.2.symm]),
      hit_mean r hf]
  · have hswap : (hit (n := n) (q := q) r e) = hit r (e.2, e.1) := by
      funext C
      simp only [hit, hammingDist_comm (C e.1)]
    rw [hswap, hit_mul r he.ne' (hit r f) (by
      intro C x
      simp [hit, Function.update_of_ne ha.1.symm, Function.update_of_ne ha.2.symm]),
      hit_mean r hf]

private def pairs (M : ℕ) := {e ∈ (univ : Finset (Fin M)) ×ˢ (univ : Finset (Fin M)) | e.1 < e.2}

private theorem lt_of_pair {e : Fin M × Fin M} (he : e ∈ pairs M) : e.1 < e.2 :=
  (mem_filter.mp he).2

private noncomputable def closeCount (r : ℕ) (C : Fin M → Fin n → Fin q) : ℝ :=
  ∑ e ∈ pairs M, hit r e C

private noncomputable def meanPairs (M q n r : ℕ) : ℝ := M.choose 2 * prob q n r

private theorem mean_closeCount [NeZero q] (r : ℕ) :
    (𝔼 C : Fin M → Fin n → Fin q, closeCount r C) = meanPairs M q n r := by
  unfold closeCount
  rw [expect_sum_comm, sum_congr rfl fun e he => hit_mean (q := q) (n := n) r (lt_of_pair he)]
  rw [sum_const, nsmul_eq_mul, pairs, card_product_filter_lt, card_univ, Fintype.card_fin]
  rfl

private theorem variance_closeCount [NeZero q] (r : ℕ) :
    (𝔼 C : Fin M → Fin n → Fin q, (closeCount r C - meanPairs M q n r) ^ 2) ≤
      meanPairs M q n r := by
  rw [← mean_closeCount]
  unfold closeCount
  rw [expect_sum_comm]
  simp only [← sum_sub_distrib, sq, sum_mul_sum, expect_sum_comm]
  refine sum_le_sum fun e he => ?_
  have he' := lt_of_pair he
  rw [sum_eq_single_of_mem e he]
  · rw [Fintype.expect_sub_expect_mul_sub_expect]
    have hid : ∀ C : Fin M → Fin n → Fin q, hit r e C * hit r e C = hit r e C := by
      intro C
      unfold hit
      split <;> norm_num
    simp only [hid]
    exact sub_le_self _ (mul_self_nonneg _)
  · intro f hf hne
    have hf' := lt_of_pair hf
    rw [Fintype.expect_sub_expect_mul_sub_expect, hit_joint r he' hf' hne.symm,
      hit_mean r he', hit_mean r hf', sub_self]

private theorem no_close_le [NeZero q] {r : ℕ} (hp : 0 < meanPairs M q n r) :
    (𝔼 C : Fin M → Fin n → Fin q, if closeCount r C = 0 then (1 : ℝ) else 0) ≤
      (meanPairs M q n r)⁻¹ := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [expect_mul, sq, inv_mul_cancel_left₀ hp.ne']
  refine le_trans (expect_le_expect fun C _ => ?_) (variance_closeCount r)
  split
  · next h => simp [h, sq]
  · rw [zero_mul]
    exact sq_nonneg _

private theorem scale_exp {k : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (x : ℝ) :
    (q : ℝ) ^ k * (q : ℝ) ^ k * (exp (n * x) / (q : ℝ) ^ n) =
      exp (n * ((2 * (k / (n : ℝ)) - 1) * log q + x)) := by
  have hq' : 0 < (q : ℝ) := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← exp_log hq', ← exp_natCast_mul, ← exp_natCast_mul, log_exp, ← exp_add, ← exp_sub,
    ← exp_add]
  congr 1
  field_simp
  ring

variable {k : ℕ → ℕ} {R δ ε : ℝ}

private theorem small_mean (hq : 2 ≤ q)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R))
    (hd : δ ∈ Set.Icc 0 (1 - 1 / (q : ℝ)))
    (hgap : (2 * R - 1) * log q + qaryEntropy q δ < 0) :
    Tendsto (fun n => meanPairs (q ^ k n) q n ⌊δ * n⌋₊) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (((hk.const_mul 2).sub_const 1).mul_const (log q)).add_const (qaryEntropy q δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp (ht.atTop_mul_neg hgap h)) ?_ ?_
  · exact Eventually.of_forall fun n => by unfold meanPairs prob; positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [← scale_exp hq hn, meanPairs, Nat.cast_choose_two, Nat.cast_pow, prob]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · nlinarith [show 0 ≤ (q : ℝ) ^ k n by positivity]
  · exact div_le_div_of_nonneg_right (sum_choose_mul_pow_le_exp_mul_qaryEntropy hq
      hd.1 hd.2 (Nat.floor_le (mul_nonneg hd.1 (Nat.cast_nonneg n)))) (by positivity)

private theorem lower_mean (hq : 2 ≤ q) {m r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ≤ n) :
    exp (n * ((2 * (m / (n : ℝ)) - 1) * log q + qaryEntropy q (r / (n : ℝ)) -
      log (n + 1) / n)) / 4 ≤ meanPairs (q ^ m) q n r := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hM := hq'.trans (le_self_pow₀ (by linarith : 1 ≤ (q : ℝ)) hm.ne')
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _ hn', exp_sub, exp_log (by positivity), ← scale_exp hq hn,
    meanPairs, Nat.cast_choose_two, Nat.cast_pow, prob]
  rw [show ∀ a b c d : ℝ, a * (b / c) / d / 4 = (a / 4) * (b / d / c) from
    fun a b c d => by ring]
  apply mul_le_mul _ _ (by positivity) (by nlinarith)
  · nlinarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm _ ((n : ℝ) + 1)]
    exact exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow hq hr

private theorem large_mean (hq : 2 ≤ q) (hR : 0 < R)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R))
    (hd : δ ∈ Set.Icc 0 1)
    (hgap : 0 < (2 * R - 1) * log q + qaryEntropy q δ) :
    Tendsto (fun n => meanPairs (q ^ k n) q n ⌊δ * n⌋₊) atTop atTop := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hf := (tendsto_nat_floor_mul_div_atTop hd.1).comp ht
  have hl : Tendsto (fun n : ℕ => log (n + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1
      one_ne_zero).comp (tendsto_atTop_add_const_right _ 1 ht)
  have h := ((((hk.const_mul 2).sub_const 1).mul_const (log q)).add
    ((qaryEntropy_continuous (q := q)).tendsto δ |>.comp hf)).sub hl
  rw [sub_zero] at h
  refine tendsto_atTop_mono' _ ?_ ((tendsto_exp_atTop.comp
    (ht.atTop_mul_pos hgap h)).atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_gt_atTop 0, hk.eventually (lt_mem_nhds hR)] with n hn hkn
  have hm : 0 < k n := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hkn
  apply lower_mean hq hm hn
  exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hd.2)

public section

/-- [GuruswamiRudraSudan2025], Exercise 4.5(1), p. 88. For a uniform random encoder
of limiting rate `R`, the probability of a message pair at relative distance at most
`H_q⁻¹(1-2R-ε)` tends to zero. This includes collisions and the endpoint where the
threshold is zero. We require the inverse entropy argument to be in its domain. -/
theorem tendsto_randomCode_exists_close (hq : 2 ≤ q)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R))
    (hε : 0 < ε) (hs : 0 ≤ 1 - 2 * R - ε) :
    Tendsto (fun n => 𝔼 C : Fin (q ^ k n) → Fin n → Fin q,
      if ∃ i j, i < j ∧ (hammingDist (C i) (C j) : ℝ) / n ≤
        invQaryEntropy q (1 - 2 * R - ε) then (1 : ℝ) else 0) atTop (𝓝 0) := by
  have : NeZero q := ⟨by omega⟩
  have hR : 0 ≤ R := ge_of_tendsto hk (Eventually.of_forall fun n => by positivity)
  obtain ⟨hd, heq⟩ := (invQaryEntropy_eq_iff hq ⟨hs, by linarith⟩).mp rfl
  have hlog := log_pos (show 1 < (q : ℝ) by exact_mod_cast (show 1 < q from hq))
  rw [div_eq_iff hlog.ne'] at heq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (small_mean hq hk hd (by nlinarith [mul_pos hε hlog])) ?_ ?_
  · exact Eventually.of_forall fun n => expect_nonneg fun C _ => by split <;> norm_num
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mean_closeCount]
  refine expect_le_expect fun C _ => ?_
  have hnn : ∀ e, 0 ≤ hit ⌊invQaryEntropy q (1 - 2 * R - ε) * n⌋₊ e C := by
    intro e
    unfold hit
    split <;> norm_num
  split
  · next h =>
    obtain ⟨i, j, hij, hdij⟩ := h
    have hle := Nat.le_floor ((div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hdij)
    exact le_trans (by simp [hit, hle]) (single_le_sum (fun e _ => hnn e)
      (show (i, j) ∈ pairs _ by simp [pairs, hij]))
  · exact sum_nonneg fun e _ => hnn e

/-- [GuruswamiRudraSudan2025], Exercise 4.5(2), p. 88. The probability that every pair
of distinct messages has relative distance above `H_q⁻¹(1-2R)+ε` tends to zero.
At rate one half this says that the relative distance tends to zero in probability. -/
theorem tendsto_randomCode_forall_far (hq : 2 ≤ q) (hR : 0 < R)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 R))
    (hε : 0 < ε) (hs : 0 ≤ 1 - 2 * R) :
    Tendsto (fun n => 𝔼 C : Fin (q ^ k n) → Fin n → Fin q,
      if ∀ i j, i < j → invQaryEntropy q (1 - 2 * R) + ε <
        (hammingDist (C i) (C j) : ℝ) / n then (1 : ℝ) else 0) atTop (𝓝 0) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hd, heq⟩ := (invQaryEntropy_eq_iff hq ⟨hs, by linarith⟩).mp rfl
  have hlog := log_pos (show 1 < (q : ℝ) by exact_mod_cast (show 1 < q from hq))
  rw [div_eq_iff hlog.ne'] at heq
  let δ := min (invQaryEntropy q (1 - 2 * R) + ε) (1 - 1 / (q : ℝ))
  have hlt : invQaryEntropy q (1 - 2 * R) < δ := by
    refine lt_min (lt_add_of_pos_right _ hε) (hd.2.lt_of_ne ?_)
    intro he
    rw [he, qaryEntropy_one_sub_one_div hq] at heq
    nlinarith [mul_pos hR hlog]
  have hδ : δ ∈ Set.Icc 0 (1 - 1 / (q : ℝ)) := ⟨hd.1.trans hlt.le, min_le_right _ _⟩
  have hg := qaryEntropy_strictMonoOn hq hd hδ hlt
  have ht := large_mean hq hR hk ⟨hδ.1, hδ.2.trans (sub_le_self _ (by positivity))⟩
    (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ht.inv_tendsto_atTop ?_ ?_
  · exact Eventually.of_forall fun n => expect_nonneg fun C _ => by split <;> norm_num
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with n hn hp
  refine le_trans (expect_le_expect fun C _ => ?_) (no_close_le hp)
  split
  · next h =>
    have hz : closeCount ⌊δ * n⌋₊ C = 0 := by
      refine sum_eq_zero fun e he => ite_eq_right ?_
      intro hle
      apply (h _ _ (lt_of_pair he)).not_ge
      apply le_trans _ (min_le_left _ (1 - 1 / (q : ℝ)))
      rw [div_le_iff₀ (by positivity)]
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg hδ.1 (Nat.cast_nonneg n)))
    rw [ite_eq_left hz]
  · split <;> norm_num

end

-- Binary messages at rate one quarter. At the boundary ε = 1/2 even collisions disappear.
private example :
    Tendsto (fun n : ℕ => 𝔼 C : Fin (2 ^ ⌊(1 / 4 : ℝ) * n⌋₊) → Fin n → Fin 2,
      if ∃ i j, i < j ∧ (hammingDist (C i) (C j) : ℝ) / n ≤ 0 then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  have h := tendsto_randomCode_exists_close (q := 2) (R := 1 / 4) (ε := 1 / 2)
    (k := fun n => ⌊(1 / 4 : ℝ) * n⌋₊) le_rfl
    ((tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp
      tendsto_natCast_atTop_atTop) (by norm_num) (by norm_num)
  rwa [(invQaryEntropy_eq_iff (q := 2) le_rfl
    (show (1 - 2 * (1 / 4 : ℝ) - 1 / 2) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (θ := 0)).mpr (by norm_num [Set.mem_Icc])] at h

-- Binary rate one half with a positive distance threshold.
private example :
    Tendsto (fun n : ℕ => 𝔼 C : Fin (2 ^ ⌊(1 / 2 : ℝ) * n⌋₊) → Fin n → Fin 2,
      if ∀ i j, i < j → 1 / 8 < (hammingDist (C i) (C j) : ℝ) / n then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  have h := tendsto_randomCode_forall_far (q := 2) (R := 1 / 2) (ε := 1 / 8)
    (k := fun n => ⌊(1 / 2 : ℝ) * n⌋₊) le_rfl (by norm_num)
    ((tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      tendsto_natCast_atTop_atTop) (by norm_num) (by norm_num)
  rwa [(invQaryEntropy_eq_iff (q := 2) le_rfl
    (show (1 - 2 * (1 / 2 : ℝ)) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (θ := 0)).mpr (by norm_num [Set.mem_Icc]), zero_add] at h

end Cslib.Code
