/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.Basic
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.Characterization
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.FunctionalForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth market-clearing mechanisms and the power-elasticity family

This module re-exports the smooth market-clearing mechanism definitions
(`MarketClearing.Basic`), separable functional form (`MarketClearing.FunctionalForm`), and the
Johari–Tsitsiklis characterization theorem (`MarketClearing.Characterization`, [Johari2007],
Theorem 21.10; [JohariTsitsiklis2009]), and formalizes the power-elasticity demand family
`D_c(p, θ) = θ * p ^ (-1 / c)` (`c ≥ 1`, [Johari2007], Example 21.9 and Exercises 21.1–21.2):
we prove `D_c ∈ 𝒟` (`isRegularMarketClearing_powerElasticity`), derive its explicit first-order
Nash conditions (`isMarketNashEquilibrium_powerElasticity_iff_kkt`), and establish its exact
worst-case efficiency ratio `ρ(D_c) = G(c) = (2 * √c + 1) / (√c + 1) ^ 2`
(`efficiencyRatio_powerElasticity`).

## Main definitions

* `Cslib.GameTheory.powerElasticityMechanism`: power-elasticity demand family `θ * p ^ (-1 / c)`
  ([Johari2007], Example 21.9).

## Main results

* `Cslib.GameTheory.isSmoothMarketClearing_powerElasticity`,
  `Cslib.GameTheory.isRegularMarketClearing_powerElasticity`,
  `Cslib.GameTheory.clearingPrice_powerElasticity`: smoothness for `c > 0`, membership in `𝒟` for
  `c ≥ 1`, and clearing price of `θ * p ^ (-1 / c)` ([Johari2007], Example 21.9, pp. 553–554).
* `Cslib.GameTheory.isMarketNashEquilibrium_powerElasticity_iff_kkt`: explicit first-order Nash
  equilibrium conditions (21.31)–(21.32) for `powerElasticityMechanism c` ([Johari2007],
  Exercise 21.1(a), p. 567).
* `Cslib.GameTheory.pointwise_powerElasticity_bound`,
  `Cslib.GameTheory.IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`,
  `Cslib.GameTheory.efficiencyRatio_powerElasticity`: pointwise efficiency inequality and exact
  worst-case efficiency `ρ(D_c) = G(c)` of `D_c(p, θ) = θ * p ^ (-1 / c)` for `c ≥ 1`
  ([Johari2007], Exercises 21.1–21.2, pp. 567–568).

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Set

namespace Cslib.GameTheory

/-! ### Power-elasticity mechanisms `D(p, θ) = θ * p ^ (-1 / c)` (Example 21.9, Ex. 21.1–21.2) -/

/-- The power-elasticity market-clearing mechanism `D(p, θ) = θ * p ^ (-1 / c)` ([Johari2007],
§21.3, Example 21.9). At `c = 1` this recovers Kelly's proportional sharing demand `θ / p`. -/
noncomputable def powerElasticityMechanism (c p θ : ℝ) : ℝ :=
  θ * p ^ (-1 / c)

@[simp]
theorem powerElasticityMechanism_apply (c p θ : ℝ) :
    powerElasticityMechanism c p θ = θ * p ^ (-1 / c) := by
  unfold powerElasticityMechanism
  rfl

section PowerElasticity

/-- Algebraic minimization of `F(y; c) = (1 - y)^2 / (1 + (c - 1) y) + y` on `[0, 1]`
([Johari2007], Eq. (21.37), p. 557). -/
private theorem elasticityEfficiencyBound_le_F {c y : ℝ} (hc : 1 ≤ c) (hy0 : 0 ≤ y) :
    elasticityEfficiencyBound c ≤ (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hden1 : 0 < 1 + (c - 1) * y := by
    have := mul_nonneg (sub_nonneg.2 hc) hy0
    linarith
  rw [div_add _ _ _ hden1.ne', div_le_div_iff₀ (by positivity) hden1, ← hs_sq]
  have hdiff : ((1 - y) ^ 2 + y * (1 + (s ^ 2 - 1) * y)) * (s + 1) ^ 2 -
      (2 * s + 1) * (1 + (s ^ 2 - 1) * y) = s ^ 2 * ((s + 1) * y - 1) ^ 2 := by ring
  linarith [mul_nonneg (sq_nonneg s) (sq_nonneg ((s + 1) * y - 1))]

private theorem existsUnique_clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : 0 < c) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    (0 < ((∑ i, θ i) / C) ^ c ∧
        ∑ i, powerElasticityMechanism c (((∑ i, θ i) / C) ^ c) (θ i) = C) ∧
      ∀ p, 0 < p ∧ ∑ i, powerElasticityMechanism c p (θ i) = C →
        p = ((∑ i, θ i) / C) ^ c := by
  have hW_pos : 0 < ∑ i, θ i :=
    let ⟨i, hi⟩ := hne
    Finset.sum_pos' (fun j _ => hθ j) ⟨i, Finset.mem_univ _, (hθ i).lt_of_ne' hi⟩
  refine ⟨⟨Real.rpow_pos_of_pos (div_pos hW_pos hC) c, ?_⟩, fun p ⟨hp, hsum⟩ => ?_⟩
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul]
    rw [← Real.rpow_mul (div_pos hW_pos hC).le, show c * (-1 / c) = -1 by field_simp [hc.ne'],
      Real.rpow_neg_one]
    field_simp [hW_pos.ne', hC.ne']
  · simp only [powerElasticityMechanism_apply, ← Finset.sum_mul] at hsum
    have hp_rpow : p ^ (-1 / c) = ((∑ i, θ i) / C)⁻¹ := by
      rw [inv_div]
      field_simp [hW_pos.ne'] at hsum ⊢
      linarith
    have h1 := congrArg (· ^ (-c)) hp_rpow
    rw [← Real.rpow_mul hp.le, show -1 / c * -c = 1 by field_simp [hc.ne'], Real.rpow_one,
      Real.inv_rpow (div_pos hW_pos hC).le, Real.rpow_neg (div_pos hW_pos hC).le, inv_inv] at h1
    exact h1

/-- Every `powerElasticityMechanism c` (`c > 0`) is a smooth market-clearing mechanism
(`IsSmoothMarketClearing`). -/
theorem isSmoothMarketClearing_powerElasticity {c : ℝ} (hc : 0 < c) :
    IsSmoothMarketClearing (powerElasticityMechanism c) := by
  refine ⟨?_, fun p hp θ hθ => mul_nonneg hθ (Real.rpow_nonneg hp.le _), ?_⟩
  · rintro ⟨p, θ⟩ ⟨hp, _⟩
    have hp_pos : 0 < p := hp
    exact (differentiableAt_snd.mul (differentiableAt_fst.rpow_const (p := -1 / c)
      (Or.inl hp_pos.ne'))).differentiableWithinAt
  · intro R _ C hC θ hθ hne
    obtain ⟨hpStar, hu⟩ := existsUnique_clearingPrice_powerElasticity hc hC hθ hne
    exact ⟨((∑ r, θ r) / C) ^ c, hpStar, hu⟩

/-- Clearing price of `powerElasticityMechanism c` (`c > 0`):
`clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c` ([Johari2007],
Example 21.9, with the inverse exponent `c` of `B(p) = p ^ (1 / c)`). -/
theorem clearingPrice_powerElasticity {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    clearingPrice (powerElasticityMechanism c) C θ = ((∑ i, θ i) / C) ^ c := by
  rw [(isSmoothMarketClearing_powerElasticity hc).clearingPrice_eq_iff hcard hC hθ hne]
  exact (existsUnique_clearingPrice_powerElasticity hc hC hθ hne).1

/-- **Example 21.9** ([Johari2007], §21.3, p. 553): for every `c ≥ 1`,
`powerElasticityMechanism c` (`D(p, θ) = θ * p ^ (-1 / c)`) belongs to `𝒟`
(`IsRegularMarketClearing`). -/
theorem isRegularMarketClearing_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    IsRegularMarketClearing (powerElasticityMechanism c) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hpay {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C) (u : ℝ → ℝ) {θ : Fin R → ℝ}
      (hθ : ∀ s, 0 ≤ θ s) (hne : ∃ s, θ s ≠ 0) (r : Fin R) :
      marketPayoff (powerElasticityMechanism c) ⟨C, fun _ => u⟩ θ r =
        u (C * θ r / ∑ s, θ s) - C ^ (1 - c) * (θ r * (∑ s, θ s) ^ (c - 1)) := by
    have hW_pos : 0 < ∑ s, θ s :=
      let ⟨s, hs⟩ := hne
      Finset.sum_pos' (fun i _ => hθ i) ⟨s, Finset.mem_univ _, (hθ s).lt_of_ne' hs⟩
    have hp := clearingPrice_powerElasticity hc_pos (by simpa using hR) hC hθ hne
    have halloc : marketAllocation (powerElasticityMechanism c) C θ r = C * θ r / ∑ s, θ s := by
      rw [marketAllocation_apply, hp, powerElasticityMechanism_apply,
        ← Real.rpow_mul (div_pos hW_pos hC).le,
        show c * (-1 / c) = -1 by field_simp [hc_pos.ne'], Real.rpow_neg_one]
      field_simp [hW_pos.ne', hC.ne']
    rw [marketPayoff_apply, halloc, hp]
    congr 1
    rw [Real.div_rpow hW_pos.le hC.le, sub_eq_add_neg, Real.rpow_add hC, Real.rpow_one,
      Real.rpow_neg hC.le, sub_eq_add_neg, Real.rpow_add hW_pos, Real.rpow_neg_one]
    field_simp [(Real.rpow_pos_of_pos hC c).ne', hW_pos.ne']
  refine ⟨isSmoothMarketClearing_powerElasticity hc_pos, ?_, ?_, fun p hp d hd =>
    ⟨d * p ^ (1 / c), mul_nonneg hd (Real.rpow_nonneg hp.le _), by
      rw [powerElasticityMechanism_apply, mul_assoc, ← Real.rpow_add hp,
        show 1 / c + -1 / c = 0 by ring, Real.rpow_zero, mul_one]⟩⟩
  · intro R hR C hC u _ r θ hzero
    refine ((concaveOn_const (u C) (convex_Ioi 0)).sub
      (((convexOn_rpow hc).subset Ioi_subset_Ici_self (convex_Ioi 0)).smul
        (Real.rpow_nonneg hC.le (1 - c)))).congr fun t (ht_pos : 0 < t) => ?_
    have hupd_eq : Function.update θ r t = Pi.single r t := by
      funext s
      by_cases hs : s = r <;> simp [hs, hzero]
    rw [hupd_eq, hpay hR hC u (fun s => by by_cases hs : s = r <;> simp [hs, ht_pos.le])
      ⟨r, by simp [ht_pos.ne']⟩ r, Pi.single_eq_same, Fintype.sum_pi_single',
      mul_div_cancel_right₀ _ ht_pos.ne', mul_comm t,
      ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    rfl
  · intro R hR C hC u hu r θ hθ ⟨s₀, hs₀_ne, hs₀_nz⟩
    set S := ∑ s ∈ Finset.univ.erase r, θ s
    have hS_pos : 0 < S :=
      (hθ s₀).lt_of_ne' hs₀_nz |>.trans_le <|
        Finset.single_le_sum (fun s _ => hθ s) (Finset.mem_erase.2 ⟨hs₀_ne, Finset.mem_univ _⟩)
    let shift : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ S
    have hshift_Ici : Ici (0 : ℝ) ⊆ shift ⁻¹' Ici 0 := fun t ht => by
      change 0 ≤ t + S
      linarith [mem_Ici.1 ht]
    have hprop_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => C * t / (t + S)) :=
      (KellyGame.strictConcaveOn_propAlloc hC hS_pos).concaveOn
    have hg_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ => t * (t + S) ^ (c - 1)) := by
      rcases le_or_gt c 2 with hc2 | hc2
      · refine ((((convexOn_rpow hc).comp_affineMap shift).subset hshift_Ici (convex_Ici 0)).sub
          ((((Real.concaveOn_rpow (p := c - 1) (by linarith) (by linarith)).comp_affineMap
            shift).subset hshift_Ici (convex_Ici 0)).smul hS_pos.le)).congr fun t (ht : 0 ≤ t) => ?_
        change (t + S) ^ c - S * (t + S) ^ (c - 1) = t * (t + S) ^ (c - 1)
        rw [show (t + S) ^ c = (t + S) ^ (c - 1) * (t + S) by
          rw [← Real.rpow_add_one (by linarith), sub_add_cancel]]
        ring
      · refine (convexOn_id (convex_Ici 0)).mul
          (((convexOn_rpow (by linarith : 1 ≤ c - 1)).comp_affineMap shift).subset
            hshift_Ici (convex_Ici 0))
          (fun _ ht => ht) (fun _ ht => Real.rpow_nonneg (by linarith [mem_Ici.1 ht]) _)
          (monotoneOn_id.monovaryOn fun x hx y hy hxy =>
            Real.rpow_le_rpow (by linarith [mem_Ici.1 hx]) (by linarith) (by linarith))
    have huf_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => u (C * t / (t + S))) :=
      ⟨convex_Ici 0, fun x hx y hy a b ha hb hab =>
        have hfx : 0 ≤ C * x / (x + S) :=
          div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.1 hx])
        have hfy : 0 ≤ C * y / (y + S) :=
          div_nonneg (mul_nonneg hC.le hy) (by linarith [mem_Ici.1 hy])
        (hu.concaveOn.2 hfx hfy ha hb hab).trans <| hu.strictMonoOn.monotoneOn
          (add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy))
          (div_nonneg (mul_nonneg hC.le (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
            (by simp only [smul_eq_mul]; nlinarith [mem_Ici.1 hx, mem_Ici.1 hy]))
          (hprop_conc.2 hx hy ha hb hab)⟩
    refine (huf_conc.sub (hg_conv.smul (Real.rpow_nonneg hC.le (1 - c)))).congr
      fun t (ht0 : 0 ≤ t) => ?_
    have hupd0 : ∀ s, 0 ≤ Function.update θ r t s := le_update_iff.2 ⟨ht0, fun s _ => hθ s⟩
    have hsum_t : ∑ s, Function.update θ r t s = t + S :=
      Finset.sum_apply_update_of_mem (Finset.mem_univ r) (fun _ z => z) θ t
    rw [hpay hR hC u hupd0 ⟨s₀, by simp [Function.update_of_ne hs₀_ne, hs₀_nz]⟩ r,
      Function.update_self, hsum_t]
    rfl

private theorem invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    invPriceScale (powerElasticityMechanism c) μ = μ ^ c := by
  have hB : priceScale (powerElasticityMechanism c) (μ ^ c) = μ := by
    rw [priceScale, powerElasticityMechanism_apply, one_mul, ← Real.rpow_mul hμ.le,
      show c * (-1 / c) = -1 by field_simp [(zero_lt_one.trans_le hc).ne'],
      Real.rpow_neg_one, inv_inv]
  simpa only [hB] using (isRegularMarketClearing_powerElasticity hc).invPriceScale_priceScale
    (Real.rpow_pos_of_pos hμ c)

private theorem deriv_invPriceScale_powerElasticity {c μ : ℝ} (hc : 1 ≤ c) (hμ : 0 < μ) :
    deriv (invPriceScale (powerElasticityMechanism c)) μ = c * μ ^ (c - 1) := by
  have heq : EqOn (invPriceScale (powerElasticityMechanism c)) (fun y => y ^ c) (Ioi 0) :=
    fun y hy => invPriceScale_powerElasticity hc hy
  exact ((Real.hasDerivAt_rpow_const (Or.inl hμ.ne')).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (Ioi_mem_nhds hμ))).deriv

/-- Pointwise bound for Exercise 21.2(b) ([Johari2007], p. 567): for admissible nonnegative `u`,
`c ≥ 1`, and `d, x ∈ [0, C]`,
`G(c) * u x ≤ u d + u'(d) * ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d)`. -/
theorem pointwise_powerElasticity_bound {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    (hu0 : 0 ≤ u 0) {c C d x : ℝ} (hc : 1 ≤ c) (hC : 0 < C)
    (hd : d ∈ Icc 0 C) (hx : x ∈ Icc 0 C) :
    elasticityEfficiencyBound c * u x ≤
      u d + derivWithin u (Ici 0) d *
        ((1 - d / C) / (1 + (c - 1) * (d / C))) * (x - d) := by
  set γ := (1 - d / C) / (1 + (c - 1) * (d / C))
  have hdC_nonneg : 0 ≤ d / C := div_nonneg hd.1 hC.le
  have hden_ge : 1 ≤ 1 + (c - 1) * (d / C) := by nlinarith
  have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.2 ((div_le_one hC).2 hd.2)) (by linarith)
  have hγ_le_one : γ ≤ 1 := (div_le_one (by linarith)).2 (by nlinarith)
  have hux_nonneg : 0 ≤ u x := hu0.trans (hu.strictMonoOn.monotoneOn le_rfl hx.1 hx.1)
  have hG_le_one : elasticityEfficiencyBound c ≤ 1 :=
    (elasticityEfficiencyBound_le_three_fourths hc).trans (by norm_num)
  have htan := hu.le_add_derivWithin hd.1 hx.1
  rcases le_or_gt x d with hxd | hdx
  · nlinarith [hu.derivWithin_pos hd.1, mul_le_of_le_one_left hux_nonneg hG_le_one,
      mul_nonneg (mul_nonneg (hu.derivWithin_pos hd.1).le (sub_nonneg.2 hγ_le_one))
        (sub_nonneg.2 hxd)]
  · have hx_pos : 0 < x := hd.1.trans_lt hdx
    set y := d / x
    have hy0 : 0 ≤ y := div_nonneg hd.1 hx_pos.le
    have hy_lt1 : y < 1 := (div_lt_one hx_pos).2 hdx
    have hdC_le_y : d / C ≤ y := div_le_div_of_nonneg_left hd.1 hx_pos hx.2
    set w := (1 - y) / (1 + (c - 1) * y)
    have hden_y : 0 < 1 + (c - 1) * y := by nlinarith
    have hw_le_one : w ≤ 1 := (div_le_one hden_y).2 (by nlinarith)
    have hw_le_γ : w ≤ γ := by
      rw [div_le_div_iff₀ hden_y (by linarith)]
      nlinarith
    have hud_ge : y * u x ≤ u d := by
      have hc0 := hu.concaveOn.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hx.1
        (sub_nonneg.2 hy_lt1.le) hy0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, y, div_mul_cancel₀ _ hx_pos.ne'] at hc0
      nlinarith
    have hF_eq : (1 - w) * y + w = (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
      dsimp only [w]
      field_simp [hden_y.ne']
      ring
    have hG_le : elasticityEfficiencyBound c * u x ≤ ((1 - w) * y + w) * u x :=
      mul_le_mul_of_nonneg_right (hF_eq ▸ elasticityEfficiencyBound_le_F hc hy0) hux_nonneg
    nlinarith [hu.strictMonoOn hd.1 hx.1 hdx,
      mul_le_mul_of_nonneg_left hud_ge (sub_nonneg.2 hw_le_one)]

/-- **First-order Nash equilibrium conditions for `powerElasticityMechanism c`** ([Johari2007],
Exercise 21.1(a), p. 567, specializing Eqs. (21.31)–(21.32) on p. 556 to `Λ(μ) = μ^c` and
`μ Λ'(μ) = c μ^c`): for `c ≥ 1`, `2 ≤ Fintype.card ι`, positive capacity, and admissible utilities,
`θ` is a Nash equilibrium iff `θ ≥ 0`, every user faces positive competing bids, and with
`μ = (∑ j, θ j) / C` and `d = G.allocation θ`,
`U_i'(d_i) (1 - d_i / C) ≤ μ^c (1 + (c - 1) (d_i / C))` for all `i`, with equality whenever
`d_i > 0` (at `d_i = 0`, this reduces to `U_i'(0) ≤ μ^c`, Eq. (21.32)). -/
theorem isMarketNashEquilibrium_powerElasticity_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        ((∑ j, θ j) / G.capacity) ^ c * (1 + (c - 1) * (G.allocation θ i / G.capacity))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [(isRegularMarketClearing_powerElasticity hc).isMarketNashEquilibrium_iff_kkt hcard hC hU]
  refine and_congr_right fun hθ0 => and_congr_right fun her => ?_
  set μ := (∑ j, θ j) / G.capacity
  have hμ_pos : 0 < μ := div_pos ((her (Classical.arbitrary ι)).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ0 j)) hC
  have hrhs_eq (y : ℝ) :
      invPriceScale (powerElasticityMechanism c) μ * (1 - y / G.capacity) +
        μ * deriv (invPriceScale (powerElasticityMechanism c)) μ * (y / G.capacity) =
      μ ^ c * (1 + (c - 1) * (y / G.capacity)) := by
    rw [invPriceScale_powerElasticity hc hμ_pos, deriv_invPriceScale_powerElasticity hc hμ_pos,
      show μ * (c * μ ^ (c - 1)) = c * μ ^ c by
        rw [mul_left_comm, mul_comm μ, ← Real.rpow_add_one hμ_pos.ne', sub_add_cancel]]
    ring
  simp only [hrhs_eq]

/-- **Instance-wise welfare guarantee of `powerElasticityMechanism c`** ([Johari2007],
Exercises 21.1 and 21.2(a, b), p. 567): for every `c ≥ 1`, `2 ≤ Fintype.card ι`, positive
capacity, and nonnegative admissible utilities, every Nash equilibrium `θ` of
`powerElasticityMechanism c` achieves at least `elasticityEfficiencyBound c` times the aggregate
welfare of any feasible allocation `x`. -/
theorem IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c) {G : KellyGame ι}
    {θ : ι → ℝ} (hne : IsMarketNashEquilibrium (powerElasticityMechanism c) G θ)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) (hU0 : ∀ i, 0 ≤ G.utility i 0)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    elasticityEfficiencyBound c * G.welfare x ≤
      G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hθ0, herase, hle, heq⟩ :=
    (isMarketNashEquilibrium_powerElasticity_iff_kkt hc hcard hC hU).1 hne
  rw [(isRegularMarketClearing_powerElasticity hc).marketAllocation_eq_kellyAllocation
    hcard hC hθ0 hne.exists_ne_zero]
  set C := G.capacity
  set d := G.allocation θ
  have hW_pos : 0 < ∑ j, θ j := (herase (Classical.arbitrary ι)).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ0 j)
  have hsum_d : ∑ i, d i = C := G.sum_allocation_eq_capacity hW_pos.ne'
  have hd_feas : G.IsFeasibleAllocation d := G.isFeasibleAllocation_allocation hC.le hθ0
  have hden_pos : ∀ i, 0 < 1 + (c - 1) * (d i / C) := fun i => by
    nlinarith [div_nonneg (hd_feas.1 i) hC.le]
  have hvi : ∑ i, derivWithin (G.utility i) (Ici 0) (d i) *
      ((1 - d i / C) / (1 + (c - 1) * (d i / C))) * (x i - d i) ≤ 0 :=
    KellyGame.simplex_variational_of_kkt (Real.rpow_nonneg (div_pos hW_pos hC).le c) hsum_d
      (fun i => by
        rw [← mul_div_assoc, div_le_iff₀ (hden_pos i)]
        linarith [hle i])
      (fun i hi_pos => by
        rw [← mul_div_assoc, div_eq_iff (hden_pos i).ne']
        linarith [heq i hi_pos])
      hx
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    pointwise_powerElasticity_bound (hU i) (hU0 i) hc hC
      ⟨hd_feas.1 i, G.isFeasibleAllocation_le_capacity hd_feas i⟩
      ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_pt
  change elasticityEfficiencyBound c * ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (d i)
  linarith

/-- **Exact worst-case efficiency of `powerElasticityMechanism c`** ([Johari2007], Exercise 21.2(c),
pp. 567–568): for every `c ≥ 1`, `efficiencyRatio (powerElasticityMechanism c) = G(c)`. -/
theorem efficiencyRatio_powerElasticity {c : ℝ} (hc : 1 ≤ c) :
    efficiencyRatio (powerElasticityMechanism c) = elasticityEfficiencyBound c := by
  have hreg := isRegularMarketClearing_powerElasticity hc
  refine le_antisymm ?_ (hreg.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne =>
    hne.elasticityEfficiencyBound_mul_welfare_le hc (by simpa using hR) hC hU hU0 hd.1)
  have h1 := hreg.efficiencyRatio_le_elasticityEfficiencyBound (μ := 1) zero_lt_one
  rw [invPriceScale_powerElasticity hc zero_lt_one,
    deriv_invPriceScale_powerElasticity hc zero_lt_one] at h1
  simpa only [Real.one_rpow, one_mul, mul_one, div_one] using h1

end PowerElasticity

end Cslib.GameTheory
