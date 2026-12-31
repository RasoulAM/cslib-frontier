/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Geometric
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.PSeries

/-!
# Infinite discrete entropy

The geometric law has finite entropy, whereas the law with weights `1/(n log² n)` for
`n ≥ 2` has infinite entropy. Cauchy condensation shows that the weights sum to a finite
value but their products with `log n` do not. Dropping an extra fair bit explains the
finiteness hypothesis in `extendedEntropy_map_eq_iff`. The unrestricted equality criterion in
[PolyanskiyWu2025], Theorem 1.4(f) (p. 12), fails for infinite entropy. Observing that
bit refutes the analogous equality criterion for conditioning in part (d) (p. 11).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- The entropy in bits of the number of failures before a success, including the
deterministic case. The continuation probability is `r`, so the success probability is `1-r`.
This is [PolyanskiyWu2025], prepublication 2024-08-16, Example 1.2 (p. 10), using
symmetry of binary entropy and converting the natural logarithm to bits. -/
theorem extendedEntropy_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    extendedEntropy (geometric r h0 h1) =
      ENNReal.ofReal (Real.binEntropy r / Real.log 2 / (1 - r)) := by
  let p := geometric r h0 h1
  rcases h0.eq_or_lt with hr | hr
  · subst r
    rw [Real.binEntropy_zero, zero_div, zero_div, ENNReal.ofReal_zero, extendedEntropy_eq_zero_iff]
    have hp : p 0 = 1 := by simp [p, geometric_apply]
    rw [(p.apply_eq_one_iff _).mp hp]
    exact Set.subsingleton_singleton
  have hm : Summable fun n : ℕ => (p n).toReal * (n : ℝ) := by
    by_contra h
    have he := geometric_tsum_expect h0 h1
    exact (div_pos hr (sub_pos.mpr h1)).ne' (he.symm.trans (tsum_eq_zero_of_not_summable h))
  have hs := ((summable_toReal p).hasSum.mul_right (-Real.logb 2 (1 - r))).add
    (hm.hasSum.mul_right (-Real.logb 2 r))
  have hterm (n : ℕ) : (p n).toReal * (-Real.logb 2 (1 - r)) +
      (p n).toReal * n * (-Real.logb 2 r) = (p n).toReal * surprisal p n := by
    rw [surprisal, geometric_apply_toReal, Real.logb_mul (sub_pos.mpr h1).ne'
      (pow_pos hr n).ne', Real.logb_pow]
    ring
  simp only [hterm, tsum_toReal] at hs
  rw [extendedEntropy_eq_tsum]
  have he : (∑' n, (p n).toReal * surprisal p n) = Real.binEntropy r / Real.log 2 / (1 - r) := by
    rw [hs.tsum_eq, geometric_tsum_expect, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
    field_simp [(sub_pos.mpr h1).ne', (Real.log_pos one_lt_two).ne']
    ring
  rw [← he, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p n)) hs.summable]
  simp only [p, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

open Filter

private theorem summable_logWeight_iff (d : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) * Real.log n ^ d)⁻¹) ↔ 1 < d := by
  have hn (n : ℕ) : 0 ≤ Real.log n := by
    cases n with
    | zero => simp
    | succ n => exact Real.log_nonneg (by simp)
  rw [← summable_condensed_iff_of_eventually_nonneg]
  · have he (k : ℕ) :
        (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * Real.log (↑(2 ^ k : ℕ)) ^ d)⁻¹ =
          ((k : ℝ) ^ d)⁻¹ * (Real.log 2 ^ d)⁻¹ := by
      push_cast
      rw [Real.log_pow, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul, mul_inv]
    simp_rw [he]
    rw [summable_mul_right_iff (by positivity), Real.summable_nat_pow_inv]
  · exact Eventually.of_forall fun n => inv_nonneg.mpr
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hn n) _))
  · filter_upwards [eventually_ge_atTop 2] with n h
    have hn' : 1 < (n : ℝ) := by exact_mod_cast h
    have hl := Real.log_pos hn'
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> exact Nat.le_succ _

private theorem logTail_entropy (p : PMF ℕ) {c : ℝ} (hc : 0 < c)
    (hp : ∀ n : ℕ, (p n).toReal = c * ((n : ℝ) * Real.log n ^ 2)⁻¹) :
    extendedEntropy p = ⊤ := by
  by_contra hf
  rw [extendedEntropy_eq_tsum] at hf
  have hs := (ENNReal.summable_toReal hf).mul_right (Real.log 2 / c)
  apply (by decide : ¬ 1 < (1 : ℕ))
  apply (summable_logWeight_iff 1).mp
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max c 1)]
    with n hn hlog
  change max c 1 ≤ Real.log n at hlog
  obtain ⟨hlog, hone⟩ := max_le_iff.mp hlog
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hbound : (p n).toReal ≤ (n : ℝ)⁻¹ := by
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    exact hlog.trans (le_self_pow₀ hone (by decide))
  have hpos : 0 < (p n).toReal := by
    rw [hp]
    positivity
  have hsur : Real.log n ≤ -Real.log (p n).toReal := by
    simpa using neg_le_neg (Real.log_le_log hpos hbound)
  rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (surprisal_nonneg _ _), surprisal, Real.logb, ← neg_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsur h2.le) hpos.le) (by positivity))
  rw [hp]
  field_simp
  exact le_rfl

/-- The law of [PolyanskiyWu2025], prepublication 2024-08-16, Example 1.3 (p. 10).
The normalizing constant is positive. The masses at 0 and 1 vanish because the real
inverse of zero is zero, so precisely the integers from 2 onward have positive mass. -/
theorem exists_logTail_extendedEntropy_eq_top :
    ∃ (p : PMF ℕ) (c : ℝ), 0 < c ∧
      (∀ n : ℕ, (p n).toReal = c * ((n : ℝ) * Real.log n ^ 2)⁻¹) ∧
      extendedEntropy p = ⊤ := by
  let w (n : ℕ) := ((n : ℝ) * Real.log n ^ 2)⁻¹
  have hs : Summable w := (summable_logWeight_iff 2).2 (by decide)
  have hw (n) : 0 ≤ w n := by
    unfold w
    positivity
  have hz : 0 < ∑' n, w n := hs.tsum_pos hw 2 (by
    unfold w
    push_cast
    positivity)
  let p := PMF.normalize (fun n => ENNReal.ofReal (w n))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg hw hs]
      exact (ENNReal.ofReal_pos.mpr hz).ne')
    hs.tsum_ofReal_ne_top
  have hp (n : ℕ) : (p n).toReal = (∑' i, w i)⁻¹ * w n := by
    rw [PMF.normalize_apply, ← ENNReal.ofReal_tsum_of_nonneg hw hs, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal (hw n), mul_comm]
  exact ⟨p, _, inv_pos.mpr hz, hp, logTail_entropy p (inv_pos.mpr hz) hp⟩

/-- The first coordinate can retain all the entropy while forgetting a supported bit.
Thus equality alone does not characterize lossless observations at infinity. -/
theorem exists_extendedEntropy_map_eq_not_injOn :
    ∃ p : PMF (ℕ × Bool), extendedEntropy (p.map Prod.fst) = extendedEntropy p ∧
      ¬ Set.InjOn Prod.fst p.support := by
  obtain ⟨q, _, _, _, hq⟩ := exists_logTail_extendedEntropy_eq_top
  let p := q.bind fun n => (PMF.uniformOfFintype Bool).map (n, ·)
  have hm : p.map Prod.fst = q := map_fst_bind_pair _ _
  refine ⟨p, (extendedEntropy_map_le p Prod.fst).antisymm ?_, ?_⟩
  · rw [hm, hq]
    exact le_top
  obtain ⟨n, hn⟩ := q.support_nonempty
  have hs (b : Bool) : (n, b) ∈ p.support := by
    exact (PMF.mem_support_bind_iff ..).2 ⟨n, hn, (PMF.mem_support_map_iff ..).2
      ⟨b, by simp, rfl⟩⟩
  intro hi
  exact Bool.false_ne_true (congrArg Prod.snd (hi (hs false) (hs true) rfl))

/-- Revealing a supported bit of a pair with infinite entropy can leave infinite conditional
entropy even though the observation and pair are dependent. This refutes the unrestricted
equality criterion in [PolyanskiyWu2025], Theorem 1.4(d), p. 11. -/
theorem exists_extendedConditionalEntropy_eq_not_independent :
    ∃ p : PMF (Bool × ℕ × Bool),
      extendedConditionalEntropy p = extendedEntropy (p.map Prod.snd) ∧
        p ≠ (p.map Prod.fst).bind fun a => (p.map Prod.snd).map (a, ·) := by
  obtain ⟨q, he, hn⟩ := exists_extendedEntropy_map_eq_not_injOn
  have hq : extendedEntropy q = ⊤ := by
    by_contra hf
    exact hn ((extendedEntropy_map_eq_iff q Prod.fst (he ▸ hf)).mp he)
  let p := q.map fun x => (x.2, x)
  have hs : p.map Prod.snd = q := by
    unfold p
    rw [PMF.map_comp]
    exact PMF.map_id q
  have hp : extendedEntropy p = ⊤ :=
    top_unique (by simpa only [hs, hq] using extendedEntropy_map_le p Prod.snd)
  refine ⟨p, (extendedConditionalEntropy_eq_iff p).mpr (Or.inl ?_), ?_⟩
  · rw [extendedEntropy_chain_rule p, extendedEntropy_eq_ofReal, ENNReal.add_eq_top] at hp
    exact hp.resolve_left ENNReal.ofReal_ne_top
  intro hi
  apply hn
  intro x hx y hy hxy
  have hmem : (x.2, y) ∈ p.support := by
    have hx' : x.2 ∈ (p.map Prod.fst).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨(x.2, x),
        (PMF.mem_support_map_iff ..).mpr ⟨x, hx, rfl⟩, rfl⟩
    rw [hi]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨x.2, hx',
      (PMF.mem_support_map_iff ..).mpr ⟨y, by rwa [hs], rfl⟩⟩
  obtain ⟨z, _, hz⟩ := (PMF.mem_support_map_iff ..).mp hmem
  exact Prod.ext hxy ((congrArg Prod.fst hz).symm.trans (congrArg Prod.snd (congrArg Prod.snd hz)))

end Cslib.Probability.PMF
