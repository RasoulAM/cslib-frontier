/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative comparison bounds for real power sums

Elementary, measure-free two-sided mean-value comparison bounds for finite and infinite real power
sums `∑ (i + 1)^p`:

* `Cslib.ForMathlib.Real.sum_range_rpow_neg_one_add_le`: finite tail upper bound
  `∑_{k < K} (D + 1 + k)^{-(1 + α)} ≤ α⁻¹ * D^{-α}` for `α > 0` and `D ≥ 1`.
* `Cslib.ForMathlib.Real.summable_rpow_neg_one_add_and_tsum_bounds`: summability and exact
  two-sided tail bounds `α⁻¹ * (D + 1)^{-α} ≤ ∑'_{k=0}^∞ (D + 1 + k)^{-(1 + α)} ≤ α⁻¹ * D^{-α}`
  with approximation gap at most `D^{-(α + 1)}`.
* `Cslib.ForMathlib.Real.summable_succ_rpow_neg_one_add`: `∑'_{i=0}^∞ (i + 1)^{-(1 + α)} ≤ 1 + α⁻¹`.
* `Cslib.ForMathlib.Real.sum_range_rpow_le`: prefix upper bound
  `∑_{i < n} (i + 1)^p ≤ (1 + (p + 1)⁻¹) * n^{p + 1}` for every `p > -1` and `n : ℕ`.
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.ForMathlib.Real

/-- Mean-value comparison on `[m, m + 1]` for `t ↦ t ^ p` (`p ≤ 0`, `p ≠ -1`, `m ≥ 1`):
`(m + 1)^p ≤ (p + 1)⁻¹ * ((m + 1)^{p + 1} - m^{p + 1}) ≤ m^p`. -/
private theorem rpow_step_bounds {p : ℝ} (hp : p ≤ 0) (hp1 : p ≠ -1) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ p ≤
        (p + 1)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (p + 1) - (m : ℝ) ^ (p + 1)) ∧
      (p + 1)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (p + 1) - (m : ℝ) ^ (p + 1)) ≤
        (m : ℝ) ^ p := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp1_ne : p + 1 ≠ 0 := fun h => hp1 (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => t ^ (p + 1)) (Icc (m : ℝ) ((m : ℝ) + 1)) :=
    fun t ht => (continuousAt_id.rpow_const (Or.inl (hm_r.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun x : ℝ => x ^ (p + 1)) ((p + 1) * t ^ p) t := fun t ht => by
    have hd := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (hm_r.trans ht.1).ne')
    rwa [add_sub_cancel_right] at hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (p + 1))
    (fun t : ℝ => (p + 1) * t ^ p) (lt_add_one (m : ℝ)) hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  have hceq : (p + 1)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (p + 1) - (m : ℝ) ^ (p + 1)) = c ^ p := by
    rw [Nat.cast_succ, ← hslope, inv_mul_cancel_left₀ hp1_ne]
  rw [hceq, Nat.cast_succ]
  exact ⟨Real.rpow_le_rpow_of_nonpos (hm_r.trans hc.1) hc.2.le hp,
    Real.rpow_le_rpow_of_nonpos hm_r hc.1.le hp⟩

private theorem rpow_neg_one_add_step_bounds {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤
        α⁻¹ * ((m : ℝ) ^ (-α) - ((m + 1 : ℕ) : ℝ) ^ (-α)) ∧
      α⁻¹ * ((m : ℝ) ^ (-α) - ((m + 1 : ℕ) : ℝ) ^ (-α)) ≤
        (m : ℝ) ^ (-(1 + α)) := by
  have h := rpow_step_bounds (p := -(1 + α)) (by linarith) (by linarith) hm
  have heq : (-(1 + α) + 1)⁻¹ *
      (((m + 1 : ℕ) : ℝ) ^ (-(1 + α) + 1) - (m : ℝ) ^ (-(1 + α) + 1)) =
      α⁻¹ * ((m : ℝ) ^ (-α) - ((m + 1 : ℕ) : ℝ) ^ (-α)) := by
    rw [show -(1 + α) + 1 = -α by ring, inv_neg]
    ring
  rwa [heq] at h

/-- Finite-range upper bound `∑_{k < K} (D + 1 + k)^{-(1 + α)} ≤ α⁻¹ * D^{-α}` for `α > 0`
and `D ≥ 1`. -/
theorem sum_range_rpow_neg_one_add_le {α : ℝ} (hα : 0 < α) {D : ℕ} (hD : 1 ≤ D) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((D + 1 + k : ℕ) : ℝ) ^ (-(1 + α)) ≤ α⁻¹ * (D : ℝ) ^ (-α) := by
  let f : ℕ → ℝ := fun k => ((D + k : ℕ) : ℝ) ^ (-α)
  calc ∑ k ∈ Finset.range K, ((D + 1 + k : ℕ) : ℝ) ^ (-(1 + α))
      ≤ ∑ k ∈ Finset.range K, α⁻¹ * (f k - f (k + 1)) :=
        Finset.sum_le_sum fun k _ => by
          simpa only [f, show D + k + 1 = D + 1 + k by omega,
            show D + (k + 1) = D + 1 + k by omega] using
            (rpow_neg_one_add_step_bounds hα (m := D + k) (by omega)).1
    _ = α⁻¹ * (f 0 - f K) := by rw [← Finset.mul_sum, Finset.sum_range_sub' f K]
    _ ≤ α⁻¹ * f 0 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (inv_nonneg.mpr hα.le)
    _ = α⁻¹ * (D : ℝ) ^ (-α) := by simp [f]

/-- **Exact two-sided power-law tail bounds**: for every `α > 0` and `D ≥ 1`,
`α⁻¹ * (D + 1)^{-α} ≤ ∑'_{k=0}^∞ (D + 1 + k)^{-(1 + α)} ≤ α⁻¹ * D^{-α}` with approximation gap at
most `D^{-(α + 1)}`. -/
theorem summable_rpow_neg_one_add_and_tsum_bounds {α : ℝ} (hα : 0 < α) {D : ℕ} (hD : 1 ≤ D) :
    let tail : ℕ → ℝ := fun k => ((D + 1 + k : ℕ) : ℝ) ^ (-(1 + α))
    Summable tail ∧
      α⁻¹ * ((D + 1 : ℕ) : ℝ) ^ (-α) ≤ ∑' k, tail k ∧
      ∑' k, tail k ≤ α⁻¹ * (D : ℝ) ^ (-α) ∧
      0 ≤ α⁻¹ * (D : ℝ) ^ (-α) - ∑' k, tail k ∧
      α⁻¹ * (D : ℝ) ^ (-α) - ∑' k, tail k ≤ (D : ℝ) ^ (-(α + 1)) := by
  intro tail
  have hsum : Summable tail :=
    summable_of_sum_range_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (sum_range_rpow_neg_one_add_le hα hD)
  have hup : ∑' k, tail k ≤ α⁻¹ * (D : ℝ) ^ (-α) :=
    le_of_tendsto hsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall (sum_range_rpow_neg_one_add_le hα hD))
  have hlo : α⁻¹ * ((D + 1 : ℕ) : ℝ) ^ (-α) ≤ ∑' k, tail k := by
    let g : ℕ → ℝ := fun k => ((D + 1 + k : ℕ) : ℝ) ^ (-α)
    have hK : ∀ K : ℕ, α⁻¹ * (g 0 - g K) ≤ ∑ k ∈ Finset.range K, tail k := fun K => by
      rw [← Finset.sum_range_sub' g K, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        simpa only [g, tail, Nat.add_assoc] using
          (rpow_neg_one_add_step_bounds hα (m := D + 1 + k) (by omega)).2
    have hg_lim : Tendsto g atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun k => Nat.le_add_left k (D + 1)) tendsto_id))
    have hlhs : Tendsto (fun K : ℕ => α⁻¹ * (g 0 - g K)) atTop (𝓝 (α⁻¹ * g 0)) := by
      simpa using (tendsto_const_nhds.sub hg_lim).const_mul α⁻¹
    simpa [g] using le_of_tendsto_of_tendsto hlhs hsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall hK)
  have hgap : α⁻¹ * (D : ℝ) ^ (-α) - ∑' k, tail k ≤ (D : ℝ) ^ (-(α + 1)) := by
    have hstep := (rpow_neg_one_add_step_bounds hα hD).2
    rw [show -(1 + α) = -(α + 1) by ring] at hstep
    linarith
  exact ⟨hsum, hlo, hup, sub_nonneg.mpr hup, hgap⟩

/-- For every `α > 0`, `i ↦ (i + 1)^{-(1 + α)}` is summable with
`∑' i, (i + 1)^{-(1 + α)} ≤ 1 + α⁻¹`. -/
theorem summable_succ_rpow_neg_one_add {α : ℝ} (hα : 0 < α) :
    Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))) ∧
      ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ 1 + α⁻¹ := by
  have h := summable_rpow_neg_one_add_and_tsum_bounds hα (D := 1) le_rfl
  have htail_eq : (fun k : ℕ => ((1 + 1 + k : ℕ) : ℝ) ^ (-(1 + α))) =
      (fun k : ℕ => ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 + α))) := by
    funext k
    congr 2
    omega
  have hsum_tail : Summable (fun k : ℕ => ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
    htail_eq ▸ h.1
  have hsum : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
    (summable_nat_add_iff (f := fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))) 1).mp hsum_tail
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add]
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 + α)) = 1 := by simp
  have hup : ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ α⁻¹ := by
    rw [← htail_eq]
    simpa using h.2.2.1
  rw [h0]
  linarith

/-- Prefix power-sum upper bound: for every `p > -1` and `n : ℕ`,
`∑_{i < n} (i + 1)^p ≤ (1 + (p + 1)⁻¹) * n^{p + 1}`. -/
theorem sum_range_rpow_le {p : ℝ} (hp : -1 < p) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ p ≤
      (1 + (p + 1)⁻¹) * (n : ℝ) ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  cases n with
  | zero => simp [Real.zero_rpow hp1.ne']
  | succ m =>
    have hn_r : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rcases le_total 0 p with hp0 | hp0
    · calc ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ) ^ p
          ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) ^ p :=
            Finset.sum_le_sum fun i hi => Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast Finset.mem_range.mp hi) hp0
        _ = ((m + 1 : ℕ) : ℝ) ^ (p + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              show ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ p =
                ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ p by rw [Real.rpow_one],
              ← Real.rpow_add hn_r, add_comm (1 : ℝ) p]
        _ ≤ (1 + (p + 1)⁻¹) * ((m + 1 : ℕ) : ℝ) ^ (p + 1) := by
            have : (1 : ℝ) ≤ 1 + (p + 1)⁻¹ := by linarith [inv_pos.mpr hp1]
            nlinarith [Real.rpow_pos_of_pos hn_r (p + 1)]
    · rw [Finset.sum_range_succ']
      have h0 : ((0 + 1 : ℕ) : ℝ) ^ p = 1 := by simp
      let f : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) ^ (p + 1)
      have htail : ∑ k ∈ Finset.range m, ((k + 1 + 1 : ℕ) : ℝ) ^ p ≤
          (p + 1)⁻¹ * (f m - f 0) := by
        rw [← Finset.sum_range_sub f m, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          (rpow_step_bounds hp0 (by linarith) (m := k + 1) (by omega)).1
      have hf0 : f 0 = 1 := by simp [f]
      have hfm1 : 1 ≤ f m := Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) hp1.le
      rw [hf0] at htail
      have h1 : (p + 1)⁻¹ * (f m - 1) ≤ (p + 1)⁻¹ * f m :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hp1.le)
      change (∑ k ∈ Finset.range m, ((k + 1 + 1 : ℕ) : ℝ) ^ p) + ((0 + 1 : ℕ) : ℝ) ^ p ≤
        (1 + (p + 1)⁻¹) * f m
      rw [h0]
      linarith

/-- Non-vacuity witness: for `α = 1` and `D = 1`, `1/2 ≤ ∑'_{k=0}^∞ (2 + k)^{-2} ≤ 1`. -/
private example :
    (1 / 2 : ℝ) ≤ ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) ∧
      ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
  have h := summable_rpow_neg_one_add_and_tsum_bounds (α := 1) one_pos (D := 1) le_rfl
  constructor
  · simpa [show -(1 + (1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg_one] using h.2.1
  · simpa [show -(1 + (1 : ℝ)) = -(2 : ℝ) by ring] using h.2.2.1

end Cslib.ForMathlib.Real
