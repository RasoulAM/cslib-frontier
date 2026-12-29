/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import CslibFrontier.Probability.HypothesisTesting.TradeOff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gaussian hypothesis-testing trade-off functions

For `μ ≥ 0`, the **Gaussian trade-off function** `G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` (with boundary values
`G_μ(0) = 1` and `G_μ(1) = 0`, [DongRothSu2022, eq. (6), p. 8]) is the exact Neyman–Pearson
trade-off function between unit-variance Gaussians `𝒩(0, 1)` and `𝒩(μ, 1)`.

This module develops the pure-probability theory of `gaussianTradeOff`:

* **Exact Neyman–Pearson characterization:** `tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α =
  gaussianTradeOff μ α` for `0 ≤ μ` and `α ∈ [0, 1]` (`tradeOff_gaussianReal_std`,
  [DongRothSu2022, eq. (6), p. 8 & p. 35]), and for general equal-variance Gaussians
  `tradeOff (gaussianReal m₁ v) (gaussianReal m₂ v) α = gaussianTradeOff (|m₁ - m₂| / √v) α`
  (`tradeOff_gaussianReal`).
* **Algebraic & regularity properties:** `gaussianTradeOff μ` is a symmetric trade-off function
  (`isSymmetricTradeOff_gaussianTradeOff`), antitone in `μ` (`gaussianTradeOff_anti_left`),
  involutive (`gaussianTradeOff_involutive`), and additive under group composition
  `G_{μ₁} ˆ◦ G_{μ₂} = G_{μ₁ + μ₂}` (`gaussianTradeOff_comp`, `gaussianTradeOff_group`,
  [DongRothSu2022, Proof of Theorem 2.14, p. 39]).
* **Exact convex conjugate:** for `0 < μ` and any `ε : ℝ`,
  `1 + G_μ*(-e^ε) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2) = gaussianDelta μ ε`
  (`one_add_tradeOffConj_gaussianTradeOff`, [DongRothSu2022, Corollary 2.13, pp. 11 & 36–37]).
* **Gaussian tensor product & adaptive composition:** by rotational invariance of `𝒩(0, I₂)`,
  `T(𝒩(0, 1) × 𝒩(0, 1), 𝒩(μ₁, 1) × 𝒩(μ₂, 1)) = G_{√(μ₁² + μ₂²)}` (`tradeOff_prod_gaussianReal`,
  [DongRothSu2022, Proposition D.1(5), pp. 50–51]), extending to finite products
  (`tradeOff_pi_gaussianTradeOff_ge`, `tradeOff_pi_gaussianReal`) and adaptive Markov-kernel
  composition (`tradeOff_compProd_gaussianTradeOff_ge`,
  [DongRothSu2022, Appendix C & Corollary 3.3, pp. 15 & 47–51]).

## Main definitions

* `Cslib.Probability.gaussianTradeOff`: `G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` on `(0, 1)`, `1` on `α ≤ 0`,
  `0` on `α ≥ 1`.
* `Cslib.Probability.gaussianDelta`: exact `μ`-GDP privacy profile
  `Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)`.

## References

* [DongRothSu2022]
-/

public section

open MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Cslib.Probability

local notation "Φ" => cdf (gaussianReal 0 1)

/-! ### Definition and elementary properties of `gaussianTradeOff` -/

/-- The **Gaussian trade-off function** `G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` on `(0, 1)`, extended by `1`
for `α ≤ 0` and `0` for `α ≥ 1` ([DongRothSu2022, eq. (6), p. 8]). -/
@[expose] noncomputable def gaussianTradeOff (μ α : ℝ) : ℝ :=
  if α ≤ 0 then 1
  else if 1 ≤ α then 0
  else Φ (gaussianQuantile (1 - α) - μ)

theorem gaussianTradeOff_zero (μ : ℝ) : gaussianTradeOff μ 0 = 1 := by
  simp [gaussianTradeOff]

theorem gaussianTradeOff_one (μ : ℝ) : gaussianTradeOff μ 1 = 0 := by
  simp [gaussianTradeOff]

theorem gaussianTradeOff_apply_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeOff μ α = Φ (gaussianQuantile (1 - α) - μ) := by
  have h1 : ¬ α ≤ 0 := not_le.mpr hα.1
  have h2 : ¬ 1 ≤ α := not_le.mpr hα.2
  simp [gaussianTradeOff, h1, h2]

/-- At `μ = 0`, `G_0(α) = 1 - α` on `[0, 1]`. -/
theorem gaussianTradeOff_zero_left {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff 0 α = 1 - α := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · simp [gaussianTradeOff]
  rcases hα.2.eq_or_lt with rfl | hα1
  · simp [gaussianTradeOff]
  rw [gaussianTradeOff_apply_of_mem_Ioo 0 ⟨hα0, hα1⟩, sub_zero]
  exact cdf_gaussianQuantile ⟨by linarith, by linarith⟩

/-- `gaussianTradeOff μ α` is non-increasing in `μ`. -/
theorem gaussianTradeOff_anti_left {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (α : ℝ) :
    gaussianTradeOff μ₂ α ≤ gaussianTradeOff μ₁ α := by
  unfold gaussianTradeOff
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)

/-- `gaussianTradeOff μ` takes values in `[0, 1]`. -/
theorem gaussianTradeOff_nonneg (μ α : ℝ) : 0 ≤ gaussianTradeOff μ α := by
  unfold gaussianTradeOff
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact cdf_nonneg _ _

theorem gaussianTradeOff_le_one (μ α : ℝ) : gaussianTradeOff μ α ≤ 1 := by
  unfold gaussianTradeOff
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact cdf_le_one _ _

theorem gaussianTradeOff_le_one_sub {μ : ℝ} (hμ : 0 ≤ μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff μ α ≤ 1 - α :=
  (gaussianTradeOff_anti_left hμ α).trans_eq (gaussianTradeOff_zero_left hα)

/-- `gaussianTradeOff μ` is antitone on `[0, 1]`. -/
theorem gaussianTradeOff_antitoneOn (μ : ℝ) : AntitoneOn (gaussianTradeOff μ) (Icc (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rcases hα₁.1.eq_or_lt with rfl | hα₁0
  · rw [gaussianTradeOff_zero]
    exact gaussianTradeOff_le_one μ α₂
  rcases hα₂.2.eq_or_lt with rfl | hα₂1
  · rw [gaussianTradeOff_one]
    exact gaussianTradeOff_nonneg μ α₁
  have h1 : α₁ ∈ Ioo (0 : ℝ) 1 := ⟨hα₁0, hle.trans_lt hα₂1⟩
  have h2 : α₂ ∈ Ioo (0 : ℝ) 1 := ⟨hα₁0.trans_le hle, hα₂1⟩
  rw [gaussianTradeOff_apply_of_mem_Ioo μ h1, gaussianTradeOff_apply_of_mem_Ioo μ h2]
  refine (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ?_
  have hq := strictMonoOn_gaussianQuantile.monotoneOn
    ⟨by linarith [h2.2], by linarith [h2.1]⟩ ⟨by linarith [h1.2], by linarith [h1.1]⟩
    (by linarith : 1 - α₂ ≤ 1 - α₁)
  linarith

/-- `gaussianTradeOff μ` maps `(0, 1)` into `(0, 1)`. -/
theorem gaussianTradeOff_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeOff μ α ∈ Ioo (0 : ℝ) 1 := by
  rw [gaussianTradeOff_apply_of_mem_Ioo μ hα]
  exact ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _,
    cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _⟩

/-- `gaussianTradeOff μ` is an exact involution on `[0, 1]`: `G_μ(G_μ(α)) = α`. -/
theorem gaussianTradeOff_involutive (μ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff μ (gaussianTradeOff μ α) = α := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · rw [gaussianTradeOff_zero, gaussianTradeOff_one]
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [gaussianTradeOff_one, gaussianTradeOff_zero]
  have hmem : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
  rw [gaussianTradeOff_apply_of_mem_Ioo μ (gaussianTradeOff_mem_Ioo μ hmem),
    gaussianTradeOff_apply_of_mem_Ioo μ hmem]
  have hneg : 1 - Φ (gaussianQuantile (1 - α) - μ) = Φ (μ - gaussianQuantile (1 - α)) := by
    have h := cdf_gaussianReal_neg one_ne_zero (gaussianQuantile (1 - α) - μ)
    rw [show -(gaussianQuantile (1 - α) - μ) = μ - gaussianQuantile (1 - α) by ring] at h
    exact h.symm
  rw [hneg, gaussianQuantile_cdf, show μ - gaussianQuantile (1 - α) - μ = -gaussianQuantile (1 - α)
    by ring, cdf_gaussianReal_neg one_ne_zero,
    cdf_gaussianQuantile ⟨by linarith, by linarith⟩]
  ring

/-- Group-privacy composition identity `G_{μ₁} ˆ◦ G_{μ₂} = G_{μ₁ + μ₂}` on `[0, 1]`
([DongRothSu2022, Proof of Theorem 2.14, p. 39]). -/
theorem gaussianTradeOff_comp (μ₁ μ₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffComp (gaussianTradeOff μ₁) (gaussianTradeOff μ₂) α =
      gaussianTradeOff (μ₁ + μ₂) α := by
  unfold tradeOffComp
  rcases hα.1.eq_or_lt with rfl | hα0
  · rw [gaussianTradeOff_zero, sub_self, gaussianTradeOff_zero, gaussianTradeOff_zero]
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [gaussianTradeOff_one, sub_zero, gaussianTradeOff_one, gaussianTradeOff_one]
  have hmem : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have hg := gaussianTradeOff_mem_Ioo μ₂ hmem
  rw [gaussianTradeOff_apply_of_mem_Ioo μ₁ ⟨by linarith [hg.2], by linarith [hg.1]⟩,
    sub_sub_cancel, gaussianTradeOff_apply_of_mem_Ioo μ₂ hmem,
    gaussianTradeOff_apply_of_mem_Ioo (μ₁ + μ₂) hmem, gaussianQuantile_cdf]
  ring_nf

/-- Iterative `k`-fold group composition of `G_μ` equals `G_{k · μ}` on `[0, 1]`
([DongRothSu2022, Theorem 2.14, p. 12]). -/
theorem gaussianTradeOff_group (μ : ℝ) (k : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffGroup (gaussianTradeOff μ) k α = gaussianTradeOff (k * μ) α := by
  induction k with
  | zero =>
    rw [tradeOffGroup_zero, Nat.cast_zero, zero_mul, gaussianTradeOff_zero_left hα]
  | succ k ih =>
    rw [tradeOffGroup_succ, tradeOffComp, ih]
    have hcomp := gaussianTradeOff_comp μ (k * μ) hα
    rw [tradeOffComp] at hcomp
    rw [hcomp]
    push_cast
    ring_nf

/-! ### Exact Neyman–Pearson characterization of Gaussian trade-off functions -/

private theorem gaussianReal_real_Iic (m t : ℝ) :
    (gaussianReal m 1).real (Iic t) = Φ (t - m) := by
  have hm : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hm, map_measureReal_apply (by fun_prop) measurableSet_Iic, cdf_eq_real]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro hx <;> linarith

private theorem gaussianReal_real_Ioi (m t : ℝ) :
    (gaussianReal m 1).real (Ioi t) = 1 - Φ (t - m) := by
  have hc : Ioi t = (Iic t)ᶜ := compl_Iic.symm
  rw [hc, probReal_compl_eq_one_sub measurableSet_Iic, gaussianReal_real_Iic]

private theorem gaussianPDFReal_shift_eq (μ x : ℝ) :
    gaussianPDFReal μ 1 x = Real.exp (μ * x - μ ^ 2 / 2) * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- **Exact Neyman–Pearson trade-off function of standard vs. shifted Gaussians**
([DongRothSu2022, eq. (6), p. 8 & Appendix A, p. 35]): for `0 ≤ μ` and `α ∈ [0, 1]`,
`T(𝒩(0, 1), 𝒩(μ, 1))(α) = G_μ(α)`. -/
theorem tradeOff_gaussianReal_std {μ : ℝ} (hμ : 0 ≤ μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α = gaussianTradeOff μ α := by
  rcases hμ.eq_or_lt with rfl | hμpos
  · rw [tradeOff_self _ hα, gaussianTradeOff_zero_left hα]
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [tradeOff_one, gaussianTradeOff_one]
  rcases hα.1.eq_or_lt with rfl | hα0
  · rw [gaussianTradeOff_zero]
    refine le_antisymm (tradeOff_le_one _ _ _) ?_
    rw [le_tradeOff_iff _ _ le_rfl]
    intro φ hφm hφ0 hφ1 hP
    have hP0 : ∫ ω, φ ω ∂(gaussianReal 0 1) = 0 := le_antisymm hP (integral_nonneg hφ0)
    have hint : Integrable φ (gaussianReal 0 1) :=
      Integrable.of_mem_Icc 0 1 hφm.aemeasurable (Eventually.of_forall fun ω => ⟨hφ0 ω, hφ1 ω⟩)
    have hae0 : φ =ᵐ[gaussianReal 0 1] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hφ0) hint).mp hP0
    have hac : gaussianReal μ 1 ≪ gaussianReal 0 1 := by
      rw [gaussianReal_eq_withDensity_div μ one_ne_zero]
      exact withDensity_absolutelyContinuous _ _
    have haeμ : φ =ᵐ[gaussianReal μ 1] 0 := hac.ae_eq hae0
    rw [integral_congr_ae haeμ]
    simp
  let t := gaussianQuantile (1 - α)
  let c := Real.exp (μ * t - μ ^ 2 / 2)
  let ψ : ℝ → ℝ := (Ioi t).indicator (fun _ => 1)
  have hψm : Measurable ψ := measurable_const.indicator measurableSet_Ioi
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have hPψ : ∫ x, ψ x ∂(gaussianReal 0 1) = α := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      gaussianReal_real_Ioi, sub_zero, cdf_gaussianQuantile ⟨by linarith, by linarith⟩]
    ring
  have hQψ : 1 - ∫ x, ψ x ∂(gaussianReal μ 1) = gaussianTradeOff μ α := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      gaussianReal_real_Ioi, sub_sub_cancel, gaussianTradeOff_apply_of_mem_Ioo μ ⟨hα0, hα1⟩]
  have hhi : ∀ x, c * gaussianPDFReal 0 1 x < gaussianPDFReal μ 1 x → ψ x = 1 := by
    intro x hx
    rw [gaussianPDFReal_shift_eq μ x] at hx
    have hlt : c < Real.exp (μ * x - μ ^ 2 / 2) :=
      lt_of_mul_lt_mul_right hx (gaussianPDFReal_pos 0 1 x one_ne_zero).le
    have htx : t < x := by
      have hexp := Real.exp_lt_exp.mp hlt
      nlinarith
    simp [ψ, htx]
  have hlo : ∀ x, gaussianPDFReal μ 1 x < c * gaussianPDFReal 0 1 x → ψ x = 0 := by
    intro x hx
    rw [gaussianPDFReal_shift_eq μ x] at hx
    have hlt : Real.exp (μ * x - μ ^ 2 / 2) < c :=
      lt_of_mul_lt_mul_right hx (gaussianPDFReal_pos 0 1 x one_ne_zero).le
    have hxt : x < t := by
      have hexp := Real.exp_lt_exp.mp hlt
      nlinarith
    simp [ψ, not_lt.mpr hxt.le]
  have hnp := tradeOff_eq_of_neymanPearson (ν := volume)
    (P := gaussianReal 0 1) (Q := gaussianReal μ 1)
    (continuous_gaussianPDFReal 0 1).measurable (continuous_gaussianPDFReal μ 1).measurable
    (fun x => gaussianPDFReal_nonneg 0 1 x) (fun x => gaussianPDFReal_nonneg μ 1 x)
    (gaussianReal_of_var_ne_zero 0 one_ne_zero) (gaussianReal_of_var_ne_zero μ one_ne_zero)
    (Real.exp_pos _).le hψm hψ0 hψ1 hhi hlo
  rw [hPψ, hQψ] at hnp
  exact hnp

/-- Affine reduction for equal-variance Gaussians:
`T(𝒩(m₁, v), 𝒩(m₂, v))(α) = G_{|m₁ - m₂| / √v}(α)` for `v ≠ 0` and `α ∈ [0, 1]`
([DongRothSu2022, Proof of Theorem 2.7, p. 9]). -/
theorem tradeOff_gaussianReal (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianReal m₁ v) (gaussianReal m₂ v) α =
      gaussianTradeOff (|m₁ - m₂| / √(v : ℝ)) α := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hσinv : (√(v : ℝ))⁻¹ ≠ 0 := inv_ne_zero hσ.ne'
  have hmap_affine : ∀ (s : ℝ) (hs : s ^ 2 = 1) (m : ℝ),
      (gaussianReal m v).map (fun x => s * (x - m₁) / √(v : ℝ)) =
        gaussianReal (s * (m - m₁) / √(v : ℝ)) 1 := by
    intro s hs m
    have hcomp : (fun x : ℝ => s * (x - m₁) / √(v : ℝ)) =
        (fun y => (s / √(v : ℝ)) * y) ∘ (fun x => x + (-m₁)) := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
      rw [div_pow, hs, Real.sq_sqrt hvpos.le, one_div_mul_cancel hvpos.ne']
  have hsign : ∀ (s : ℝ), s ^ 2 = 1 → 0 ≤ s * (m₂ - m₁) →
      tradeOff (gaussianReal m₁ v) (gaussianReal m₂ v) α =
        gaussianTradeOff (s * (m₂ - m₁) / √(v : ℝ)) α := by
    intro s hs hnn
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := fun x => s * (x - m₁) / √(v : ℝ)
        invFun := fun y => m₁ + s * √(v : ℝ) * y
        left_inv := fun x => by
          dsimp only
          have h : m₁ + s * √(v : ℝ) * (s * (x - m₁) / √(v : ℝ)) = m₁ + s ^ 2 * (x - m₁) := by
            field_simp
          rw [h, hs]
          ring
        right_inv := fun y => by
          dsimp only
          have h : s * (m₁ + s * √(v : ℝ) * y - m₁) / √(v : ℝ) = s ^ 2 * y := by
            field_simp
            ring
          rw [h, hs]
          ring
        measurable_toFun := by
          change Measurable fun x : ℝ => s * (x - m₁) / √(v : ℝ)
          fun_prop
        measurable_invFun := by
          change Measurable fun y : ℝ => m₁ + s * √(v : ℝ) * y
          fun_prop }
    rw [← tradeOff_map_equiv (gaussianReal m₁ v) (gaussianReal m₂ v) e hα.1]
    have h1 := hmap_affine s hs m₁
    rw [sub_self, mul_zero, zero_div] at h1
    change tradeOff ((gaussianReal m₁ v).map fun x => s * (x - m₁) / √(v : ℝ))
      ((gaussianReal m₂ v).map fun x => s * (x - m₁) / √(v : ℝ)) α = _
    rw [h1, hmap_affine s hs m₂, tradeOff_gaussianReal_std (div_nonneg hnn hσ.le) hα]
  rcases le_total m₁ m₂ with hle | hle
  · rw [hsign 1 (by norm_num) (by linarith), one_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [hsign (-1) (by norm_num) (by linarith),
      show (-1) * (m₂ - m₁) = m₁ - m₂ by ring, abs_of_nonneg (sub_nonneg.mpr hle)]

/-! ### Continuity and symmetric trade-off structure of `gaussianTradeOff` -/

/-- `gaussianTradeOff μ` is continuous on `[0, 1]`. -/
theorem continuousOn_gaussianTradeOff (μ : ℝ) :
    ContinuousOn (gaussianTradeOff μ) (Icc (0 : ℝ) 1) := by
  intro α hα
  have hsub_cont : Continuous fun x : ℝ => 1 - x := continuous_const.sub continuous_id
  rcases hα.1.eq_or_lt with rfl | hα0
  · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici,
      ContinuousWithinAt, gaussianTradeOff_zero, ← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    have hsub : Tendsto (fun x : ℝ => 1 - x) (nhdsWithin 0 (Ioo 0 1)) (nhdsWithin 1 (Iio 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun x hx => by
          change 1 - x < 1
          linarith [hx.1])
      simpa only [sub_zero] using
        (hsub_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo 0 1))
    exact ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
      (tendsto_atTop_add_const_right _ (-μ)
        (tendsto_gaussianQuantile_nhdsLT_one.comp hsub))).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (gaussianTradeOff_apply_of_mem_Ioo μ hx).symm)
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic,
      ContinuousWithinAt, gaussianTradeOff_one, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    have hsub : Tendsto (fun x : ℝ => 1 - x) (nhdsWithin 1 (Ioo 0 1)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun x hx => by
          change 0 < 1 - x
          linarith [hx.2])
      simpa only [sub_self] using
        (hsub_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioo 0 1))
    exact ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (tendsto_atBot_add_const_right _ (-μ)
        (tendsto_gaussianQuantile_nhdsGT_zero.comp hsub))).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (gaussianTradeOff_apply_of_mem_Ioo μ hx).symm)
  · have hq : ContinuousAt (fun x : ℝ => gaussianQuantile (1 - x)) α :=
      (continuousAt_gaussianQuantile ⟨by linarith, by linarith⟩).comp hsub_cont.continuousAt
    have hcomp : ContinuousAt (fun x => Φ (gaussianQuantile (1 - x) - μ)) α :=
      ((continuous_cdf_gaussianReal 0 one_ne_zero).continuousAt).comp (hq.sub continuousAt_const)
    have hEq : gaussianTradeOff μ =ᶠ[nhds α] fun x => Φ (gaussianQuantile (1 - x) - μ) :=
      mem_of_superset (Ioo_mem_nhds hα0 hα1) fun x hx => gaussianTradeOff_apply_of_mem_Ioo μ hx
    exact (hcomp.congr hEq.symm).continuousWithinAt

/-- For `0 ≤ μ`, `gaussianTradeOff μ` is a symmetric trade-off function
([DongRothSu2022, §2.2, p. 8]). -/
theorem isSymmetricTradeOff_gaussianTradeOff {μ : ℝ} (hμ : 0 ≤ μ) :
    IsSymmetricTradeOff (gaussianTradeOff μ) := by
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (gaussianTradeOff μ) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    rw [← tradeOff_gaussianReal_std hμ hxy, ← tradeOff_gaussianReal_std hμ hx,
      ← tradeOff_gaussianReal_std hμ hy]
    exact (tradeOff_convexOn (gaussianReal 0 1) (gaussianReal μ 1)).2 hx.1 hy.1 ha hb hab
  have htf : IsTradeOffFunction (gaussianTradeOff μ) :=
    ⟨hconv, continuousOn_gaussianTradeOff μ, gaussianTradeOff_antitoneOn μ,
      fun α hα => ⟨gaussianTradeOff_nonneg μ α, gaussianTradeOff_le_one_sub hμ hα⟩⟩
  exact htf.isSymmetric_of_involutive fun α hα => gaussianTradeOff_involutive μ hα

/-! ### Exact convex conjugate and `gaussianDelta` -/

/-- The exact `(ε, δ)`-DP privacy profile of `μ`-GDP for `0 < μ`
([DongRothSu2022, Corollary 2.13, p. 11]):
`δ(ε) = Φ(-ε / μ + μ / 2) - e^ε · Φ(-ε / μ - μ / 2)`.
Intended for `0 < μ` (at `μ = 0`, division by zero gives `(1 - e^ε) / 2`, whereas `0`-GDP has
`δ = 0`; see `one_add_tradeOffConj_gaussianTradeOff`). -/
@[expose] noncomputable def gaussianDelta (μ ε : ℝ) : ℝ :=
  Φ (-ε / μ + μ / 2) - Real.exp ε * Φ (-ε / μ - μ / 2)

/-- **Exact convex conjugate of `G_μ`** ([DongRothSu2022, Proof of Corollary 2.13, pp. 36–37]):
for `0 < μ` and any `ε : ℝ`, `1 + G_μ*(-e^ε) = Φ(-ε/μ + μ/2) - e^ε · Φ(-ε/μ - μ/2)`. -/
theorem one_add_tradeOffConj_gaussianTradeOff {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    1 + tradeOffConj (gaussianTradeOff μ) (-Real.exp ε) = gaussianDelta μ ε := by
  let h : ℝ → ℝ := fun t => -Real.exp ε * (1 - Φ t) - Φ (t - μ)
  let t₀ : ℝ := ε / μ + μ / 2
  have hderiv : ∀ t, HasDerivAt h
      ((Real.exp ε - Real.exp (μ * t - μ ^ 2 / 2)) * gaussianPDFReal 0 1 t) t := by
    intro t
    have h1 := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1).const_mul (-Real.exp ε)
    have h2 := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t - μ)).comp t
      ((hasDerivAt_id t).sub_const μ)
    rw [mul_one] at h2
    have hshift : gaussianPDFReal 0 1 (t - μ) =
        Real.exp (μ * t - μ ^ 2 / 2) * gaussianPDFReal 0 1 t := by
      rw [show gaussianPDFReal 0 1 (t - μ) = gaussianPDFReal μ 1 t by simp [gaussianPDFReal_def],
        gaussianPDFReal_shift_eq]
    convert h1.sub h2 using 1
    · funext y
      rfl
    · rw [hshift]
      ring
  have hmax : ∀ t, h t ≤ h t₀ := by
    intro t
    rcases le_total t t₀ with hle | hle
    · refine monotoneOn_of_deriv_nonneg (convex_Iic t₀)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        hle le_rfl hle
      rw [(hderiv x).deriv]
      refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (gaussianPDFReal_nonneg 0 1 x)
      have hmul := mul_le_mul_of_nonneg_left (interior_subset hx : x ≤ ε / μ + μ / 2) hμ.le
      rw [mul_add, mul_div_cancel₀ _ hμ.ne'] at hmul
      linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        le_rfl hle hle
      rw [(hderiv x).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr ?_))
        (gaussianPDFReal_nonneg 0 1 x)
      have hmul := mul_le_mul_of_nonneg_left (interior_subset hx : ε / μ + μ / 2 ≤ x) hμ.le
      rw [mul_add, mul_div_cancel₀ _ hμ.ne'] at hmul
      linarith
  have htf := (isSymmetricTradeOff_gaussianTradeOff hμ.le).1
  have hconj : tradeOffConj (gaussianTradeOff μ) (-Real.exp ε) = h t₀ := by
    refine le_antisymm ((tradeOffConj_le_iff htf _ _).mpr fun α hα => ?_) ?_
    · rcases hα.1.eq_or_lt with rfl | hα0
      · rw [mul_zero, zero_sub, gaussianTradeOff_zero]
        refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall hmax)
        simpa [h, sub_eq_add_neg] using
          (((tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1).const_mul (-Real.exp ε)).sub
            ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
              (tendsto_atTop_add_const_right _ (-μ) tendsto_id))
      rcases hα.2.eq_or_lt with rfl | hα1
      · rw [mul_one, gaussianTradeOff_one, sub_zero]
        refine le_of_tendsto (x := atBot) ?_ (Eventually.of_forall hmax)
        simpa [h, sub_eq_add_neg] using
          (((tendsto_cdf_atBot (gaussianReal 0 1)).const_sub 1).const_mul (-Real.exp ε)).sub
            ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
              (tendsto_atBot_add_const_right _ (-μ) tendsto_id))
      · have heq : -Real.exp ε * α - gaussianTradeOff μ α = h (gaussianQuantile (1 - α)) := by
          rw [gaussianTradeOff_apply_of_mem_Ioo μ ⟨hα0, hα1⟩]
          dsimp only [h]
          rw [cdf_gaussianQuantile ⟨by linarith, by linarith⟩, sub_sub_cancel]
        exact heq.trans_le (hmax _)
    · have hΦ0 : 0 < Φ t₀ := cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t₀
      have hΦ1 : Φ t₀ < 1 := cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t₀
      have hα₀ : 1 - Φ t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hval : -Real.exp ε * (1 - Φ t₀) - gaussianTradeOff μ (1 - Φ t₀) = h t₀ := by
        rw [gaussianTradeOff_apply_of_mem_Ioo μ hα₀]
        simp only [h, sub_sub_cancel, gaussianQuantile_cdf]
      rw [← hval]
      exact le_tradeOffConj htf (-Real.exp ε) ⟨hα₀.1.le, hα₀.2.le⟩
  rw [hconj]
  have h1 : 1 - Φ t₀ = Φ (-ε / μ - μ / 2) := by
    rw [← cdf_gaussianReal_neg one_ne_zero]
    congr 1
    dsimp only [t₀]
    ring
  have h2 : 1 - Φ (t₀ - μ) = Φ (-ε / μ + μ / 2) := by
    rw [← cdf_gaussianReal_neg one_ne_zero]
    congr 1
    dsimp only [t₀]
    ring
  simp only [h, gaussianDelta]
  rw [h1]
  linarith [h2]

/-- `gaussianDelta μ ε` is nonnegative for `0 < μ` and any `ε : ℝ`. -/
theorem gaussianDelta_nonneg {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : 0 ≤ gaussianDelta μ ε := by
  rw [← one_add_tradeOffConj_gaussianTradeOff hμ ε]
  have h := le_tradeOffConj (isSymmetricTradeOff_gaussianTradeOff hμ.le).1 (-Real.exp ε)
    ⟨le_rfl, zero_le_one⟩
  rw [mul_zero, zero_sub, gaussianTradeOff_zero] at h
  linarith

/-- `gaussianDelta μ ε` is strictly less than `1` for any `μ, ε : ℝ`. -/
theorem gaussianDelta_lt_one (μ ε : ℝ) : gaussianDelta μ ε < 1 := by
  have h1 : Φ (-ε / μ + μ / 2) < 1 :=
    cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _
  have h2 : 0 ≤ Real.exp ε * Φ (-ε / μ - μ / 2) :=
    mul_nonneg (Real.exp_pos ε).le (cdf_nonneg _ _)
  simp only [gaussianDelta]
  linarith

/-! ### Rotational invariance and Gaussian tensor-product composition -/

/-- **Gaussian tensor-product identity** ([DongRothSu2022, Proposition D.1(5), pp. 50–51]):
`T(𝒩(0, 1) × 𝒩(0, 1), 𝒩(μ₁, 1) × 𝒩(μ₂, 1))(α) = G_{√(μ₁² + μ₂²)}(α)` for `α ∈ [0, 1]`. -/
theorem tradeOff_prod_gaussianReal (μ₁ μ₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) α =
      gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α := by
  set r := √(μ₁ ^ 2 + μ₂ ^ 2) with hr_def
  rcases (Real.sqrt_nonneg (μ₁ ^ 2 + μ₂ ^ 2)).eq_or_lt with hr0 | hrpos
  · have hsum0 : μ₁ ^ 2 + μ₂ ^ 2 = 0 := by
      have hsq : r ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
      rw [hr_def, ← hr0] at hsq
      linarith
    have hμ₁ : μ₁ = 0 := by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂]
    have hμ₂ : μ₂ = 0 := by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂]
    rw [hμ₁, hμ₂, tradeOff_self _ hα, hr_def, ← hr0, gaussianTradeOff_zero_left hα]
  · let c := μ₁ / r
    let s := μ₂ / r
    have hrpos' : 0 < r := hrpos
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hr2 : r ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
      simp only [c, s, div_pow, ← add_div, ← hr2]
      exact div_self (pow_ne_zero 2 hrpos'.ne')
    let rot : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (c * p.1 + s * p.2, -s * p.1 + c * p.2)
        invFun := fun q => (c * q.1 - s * q.2, s * q.1 + c * q.2)
        left_inv := fun p => by
          ext
          · dsimp only
            linear_combination p.1 * hcs
          · dsimp only
            linear_combination p.2 * hcs
        right_inv := fun q => by
          ext
          · dsimp only
            linear_combination q.1 * hcs
          · dsimp only
            linear_combination q.2 * hcs
        measurable_toFun := by
          change Measurable fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2)
          fun_prop
        measurable_invFun := by
          change Measurable fun q : ℝ × ℝ => (c * q.1 - s * q.2, s * q.1 + c * q.2)
          fun_prop }
    rw [← tradeOff_map_equiv _ _ rot hα.1]
    have h0 := gaussianReal_prod_map_rot hcs 0 0
    have hμ := gaussianReal_prod_map_rot hcs μ₁ μ₂
    have hμ_r : c * μ₁ + s * μ₂ = r := by
      have hr2 : r ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [c, s]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hr2, sq,
        mul_div_cancel_right₀ r hrpos'.ne']
    have hμ_0 : -s * μ₁ + c * μ₂ = 0 := by
      simp only [c, s]
      ring
    simp only [mul_zero, add_zero] at h0
    rw [hμ_r, hμ_0] at hμ
    change tradeOff (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2))
      (((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)).map
        fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2)) α = _
    rw [h0, hμ, tradeOff_prod_self_right _ _ _ hα.1, tradeOff_gaussianReal_std hrpos.le hα]

/-! ### Adaptive and product composition for Gaussian trade-off functions -/

private theorem integral_ite_cdf_lt (m : ℝ) {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) :
    ∫ z, (if 1 - g < Φ z then (1 : ℝ) else 0) ∂(gaussianReal m 1) =
      1 - gaussianTradeOff m g := by
  have heq : (fun z : ℝ => if 1 - g < Φ z then (1 : ℝ) else 0) =
      {z : ℝ | 1 - g < Φ z}.indicator (fun _ => 1) := by
    funext z
    simp [Set.indicator]
  rw [heq]
  rcases hg.1.eq_or_lt with rfl | hg0
  · have hemp : {z : ℝ | 1 - 0 < Φ z} = ∅ := by
      ext z
      simp only [sub_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact cdf_le_one _ _
    rw [hemp]
    simp [gaussianTradeOff_zero]
  rcases hg.2.eq_or_lt with rfl | hg1
  · have huniv : {z : ℝ | 1 - 1 < Φ z} = univ := by
      ext z
      simp only [sub_self, mem_ofPred_eq, mem_univ, iff_true]
      exact cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) z
    rw [huniv]
    simp [gaussianTradeOff_one]
  · have hset : {z : ℝ | 1 - g < Φ z} = Ioi (gaussianQuantile (1 - g)) := by
      ext z
      simp only [mem_ofPred_eq, mem_Ioi]
      have hq : 1 - g = Φ (gaussianQuantile (1 - g)) :=
        (cdf_gaussianQuantile ⟨by linarith, by linarith⟩).symm
      conv_lhs => rw [hq]
      exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
    rw [hset, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      gaussianReal_real_Ioi, gaussianTradeOff_apply_of_mem_Ioo m ⟨hg0, hg1⟩]

/-- One-step kernel comparison against a constant Gaussian pair
([DongRothSu2022, Lemma C.1 & Lemma C.3, pp. 47–50] specialized to `G_μ`): if every fiber
`(K x, L x)` has trade-off at least `G_μ`, then `T(P ⊗ₘ K, Q ⊗ₘ L) ≥ T(P × 𝒩(0,1), Q × 𝒩(μ,1))`. -/
theorem tradeOff_prod_gaussianReal_le_compProd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel Ω₁ Ω₂) [IsMarkovKernel K] [IsMarkovKernel L] {μ : ℝ}
    (hKL : ∀ x, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ α ≤ tradeOff (K x) (L x) α)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (P.prod (gaussianReal 0 1)) (Q.prod (gaussianReal μ 1)) α ≤
      tradeOff (P.compProd K) (Q.compProd L) α := by
  rw [le_tradeOff_iff (P.compProd K) (Q.compProd L) hα.1]
  intro φ₁ h₁m h₁0 h₁1 hP₁
  have hmeas_sec : ∀ (M : Kernel Ω₁ Ω₂) [IsMarkovKernel M],
      Measurable fun x => ∫ y, φ₁ (x, y) ∂(M x) := fun M _ => by
    have heq : (fun x => ∫ y, φ₁ (x, y) ∂(M x)) =
        fun x => (∫⁻ y, ENNReal.ofReal (φ₁ (x, y)) ∂(M x)).toReal := funext fun x =>
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => h₁0 (x, y))
        (h₁m.comp measurable_prodMk_left).aestronglyMeasurable
    rw [heq]
    exact h₁m.ennreal_ofReal.lintegral_kernel_prod_right'.ennreal_toReal
  have hsec_le : ∀ (M : Kernel Ω₁ Ω₂) [IsMarkovKernel M] (x : Ω₁),
      ∫ y, φ₁ (x, y) ∂(M x) ≤ 1 := fun M _ x =>
    (integral_mono (Integrable.of_mem_Icc 0 1 (h₁m.comp measurable_prodMk_left).aemeasurable
      (Eventually.of_forall fun y => ⟨h₁0 (x, y), h₁1 (x, y)⟩)) (integrable_const 1)
      fun y => h₁1 (x, y)).trans_eq (by simp)
  let g : Ω₁ → ℝ := fun x => ∫ y, φ₁ (x, y) ∂(K x)
  have hg0 : ∀ x, 0 ≤ g x := fun x => integral_nonneg fun y => h₁0 (x, y)
  have hg1 : ∀ x, g x ≤ 1 := hsec_le K
  let φ₂ : Ω₁ × ℝ → ℝ := fun p => if 1 - g p.1 < Φ p.2 then 1 else 0
  have h₂m : Measurable φ₂ := measurable_const.ite
    (measurableSet_lt (measurable_const.sub ((hmeas_sec K).comp measurable_fst))
      ((continuous_cdf_gaussianReal 0 one_ne_zero).measurable.comp measurable_snd))
    measurable_const
  have h₂0 : ∀ p, 0 ≤ φ₂ p := fun p => by
    dsimp only [φ₂]
    split_ifs <;> norm_num
  have h₂1 : ∀ p, φ₂ p ≤ 1 := fun p => by
    dsimp only [φ₂]
    split_ifs <;> norm_num
  have hP₂ : ∫ p, φ₂ p ∂(P.prod (gaussianReal 0 1)) = ∫ p, φ₁ p ∂(P.compProd K) := by
    rw [integral_prod _ (Integrable.of_mem_Icc 0 1 h₂m.aemeasurable
          (Eventually.of_forall fun p => ⟨h₂0 p, h₂1 p⟩)),
      Measure.integral_compProd (Integrable.of_mem_Icc 0 1 h₁m.aemeasurable
          (Eventually.of_forall fun p => ⟨h₁0 p, h₁1 p⟩))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [φ₂]
    rw [integral_ite_cdf_lt 0 ⟨hg0 x, hg1 x⟩, gaussianTradeOff_zero_left ⟨hg0 x, hg1 x⟩]
    ring
  have hint₂Q : Integrable φ₂ (Q.prod (gaussianReal μ 1)) :=
    Integrable.of_mem_Icc 0 1 h₂m.aemeasurable (Eventually.of_forall fun p => ⟨h₂0 p, h₂1 p⟩)
  have hQ₂ : 1 - ∫ p, φ₂ p ∂(Q.prod (gaussianReal μ 1)) ≤ 1 - ∫ p, φ₁ p ∂(Q.compProd L) := by
    rw [integral_prod _ hint₂Q, Measure.integral_compProd (Integrable.of_mem_Icc 0 1
      h₁m.aemeasurable (Eventually.of_forall fun p => ⟨h₁0 p, h₁1 p⟩))]
    have hintL : Integrable (fun x => ∫ y, φ₁ (x, y) ∂(L x)) Q :=
      Integrable.of_mem_Icc 0 1 (hmeas_sec L).aemeasurable
        (Eventually.of_forall fun x => ⟨integral_nonneg fun y => h₁0 (x, y), hsec_le L x⟩)
    have hle : ∫ x, (∫ y, φ₁ (x, y) ∂(L x)) ∂Q ≤ ∫ x, (∫ z, φ₂ (x, z) ∂(gaussianReal μ 1)) ∂Q := by
      refine integral_mono hintL hint₂Q.integral_prod_left fun x => ?_
      dsimp only [φ₂]
      rw [integral_ite_cdf_lt μ ⟨hg0 x, hg1 x⟩]
      have hstep := (hKL x (g x) ⟨hg0 x, hg1 x⟩).trans
        (tradeOff_le_of_test (K x) (L x) (h₁m.comp measurable_prodMk_left)
          (fun y => h₁0 (x, y)) (fun y => h₁1 (x, y)) le_rfl)
      dsimp only [Function.comp_apply] at hstep
      linarith
    linarith
  exact (tradeOff_le_of_test (P.prod (gaussianReal 0 1)) (Q.prod (gaussianReal μ 1))
    h₂m h₂0 h₂1 (hP₂.trans_le hP₁)).trans hQ₂

/-- **Adaptive two-step Gaussian trade-off composition**
([DongRothSu2022, Corollary 3.3 & Appendix C, pp. 15, 47–51]): if `T(P, Q) ≥ G_{μ₁}` and
`T(K x, L x) ≥ G_{μ₂}` for every `x`, then `T(P ⊗ₘ K, Q ⊗ₘ L) ≥ G_{√(μ₁² + μ₂²)}`. -/
theorem tradeOff_compProd_gaussianTradeOff_ge {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : Kernel Ω₁ Ω₂) [IsMarkovKernel K] [IsMarkovKernel L] {μ₁ μ₂ : ℝ}
    (hPQ : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ₁ α ≤ tradeOff P Q α)
    (hKL : ∀ x, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ₂ α ≤ tradeOff (K x) (L x) α)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α ≤
      tradeOff (P.compProd K) (Q.compProd L) α := by
  have h1 := tradeOff_prod_gaussianReal_le_compProd P Q K L hKL hα
  have hswap : tradeOff (P.prod (gaussianReal 0 1)) (Q.prod (gaussianReal μ₂ 1)) α =
      tradeOff ((gaussianReal 0 1).prod P) ((gaussianReal μ₂ 1).prod Q) α := by
    have h := tradeOff_map_equiv (P.prod (gaussianReal 0 1)) (Q.prod (gaussianReal μ₂ 1))
      MeasurableEquiv.prodComm hα.1
    change tradeOff ((P.prod (gaussianReal 0 1)).map Prod.swap)
      ((Q.prod (gaussianReal μ₂ 1)).map Prod.swap) α = _ at h
    rw [Measure.prod_swap, Measure.prod_swap] at h
    exact h.symm
  have h2 := tradeOff_prod_gaussianReal_le_compProd (gaussianReal 0 1) (gaussianReal μ₂ 1)
    (Kernel.const ℝ P) (Kernel.const ℝ Q) (fun _ => hPQ) hα
  rw [Measure.compProd_const, Measure.compProd_const] at h2
  have hswap2 : tradeOff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₂ 1).prod (gaussianReal μ₁ 1)) α =
      gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α := by
    rw [tradeOff_prod_gaussianReal μ₂ μ₁ hα, add_comm]
  linarith

/-- **Non-adaptive product composition for Gaussian trade-off functions**:
if `T(P₁, Q₁) ≥ G_{μ₁}` and `T(P₂, Q₂) ≥ G_{μ₂}`, then
`T(P₁ × P₂, Q₁ × Q₂) ≥ G_{√(μ₁² + μ₂²)}`. -/
theorem tradeOff_prod_gaussianTradeOff_ge {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ Q₁ : Measure Ω₁) (P₂ Q₂ : Measure Ω₂)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] {μ₁ μ₂ : ℝ}
    (h1 : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ₁ α ≤ tradeOff P₁ Q₁ α)
    (h2 : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff μ₂ α ≤ tradeOff P₂ Q₂ α)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α ≤ tradeOff (P₁.prod P₂) (Q₁.prod Q₂) α := by
  have h := tradeOff_compProd_gaussianTradeOff_ge P₁ Q₁ (Kernel.const Ω₁ P₂) (Kernel.const Ω₁ Q₂)
    h1 (fun _ => h2) hα
  simpa only [Measure.compProd_const] using h

private theorem tradeOff_pi_fin_gaussianTradeOff_ge :
    ∀ {n : ℕ} {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
      {P Q : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
      {μ : Fin n → ℝ},
      (∀ i, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff (μ i) α ≤ tradeOff (P i) (Q i) α) →
      ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) 1 →
        gaussianTradeOff √(∑ i : Fin n, μ i ^ 2) α ≤ tradeOff (Measure.pi P) (Measure.pi Q) α
  | 0, _, _, P, Q, _, _, _, _, α, hα => by
    have heq : Q = P := funext fun i => Fin.elim0 i
    rw [heq, tradeOff_self _ hα]
    simp [gaussianTradeOff_zero_left hα]
  | n + 1, Y, _, P, Q, _, _, μ, hPQ, α, hα => by
    let e := MeasurableEquiv.piFinSuccAbove Y 0
    rw [← tradeOff_map_equiv _ _ e hα.1]
    change _ ≤ tradeOff ((Measure.pi P).map e) ((Measure.pi Q).map e) α
    rw [(measurePreserving_piFinSuccAbove P 0).map_eq,
      (measurePreserving_piFinSuccAbove Q 0).map_eq]
    have htail : ∀ β ∈ Icc (0 : ℝ) 1,
        gaussianTradeOff √(∑ i : Fin n, μ (Fin.succAbove 0 i) ^ 2) β ≤
          tradeOff (Measure.pi fun i : Fin n => P (Fin.succAbove 0 i))
            (Measure.pi fun i : Fin n => Q (Fin.succAbove 0 i)) β := fun β hβ =>
      tradeOff_pi_fin_gaussianTradeOff_ge (fun i : Fin n => hPQ (Fin.succAbove 0 i)) hβ
    have hprod := tradeOff_prod_gaussianTradeOff_ge (P 0) (Q 0)
      (Measure.pi fun i : Fin n => P (Fin.succAbove 0 i))
      (Measure.pi fun i : Fin n => Q (Fin.succAbove 0 i)) (hPQ 0) htail hα
    have hsq : μ 0 ^ 2 + √(∑ i : Fin n, μ (Fin.succAbove 0 i) ^ 2) ^ 2 =
        ∑ i : Fin (n + 1), μ i ^ 2 := by
      simp only [Fin.succAbove_zero]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_succ]
    rwa [hsq] at hprod

/-- **Finite product lower bound for Gaussian trade-off functions**
([DongRothSu2022, Corollary 3.3 & Appendix C, pp. 15, 47–51]): if `T(P i, Q i) ≥ G_{μ i}` for each
coordinate `i` of a finite type `ι`, then `T(Measure.pi P, Measure.pi Q) ≥ G_{√(∑ i, (μ i)²)}`. -/
theorem tradeOff_pi_gaussianTradeOff_ge {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {P Q : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {μ : ι → ℝ}
    (hPQ : ∀ i, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeOff (μ i) α ≤ tradeOff (P i) (Q i) α)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeOff √(∑ i : ι, μ i ^ 2) α ≤ tradeOff (Measure.pi P) (Measure.pi Q) α := by
  let e := Fintype.equivFin ι
  let me : ((i : ι) → Y i) ≃ᵐ ((j : Fin (Fintype.card ι)) → Y (e.symm j)) :=
    (MeasurableEquiv.piCongrLeft Y e.symm).symm
  rw [← tradeOff_map_equiv _ _ me hα.1]
  change _ ≤ tradeOff ((Measure.pi P).map me) ((Measure.pi Q).map me) α
  rw [(measurePreserving_piCongrLeft P e.symm).symm.map_eq,
    (measurePreserving_piCongrLeft Q e.symm).symm.map_eq,
    ← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
  exact tradeOff_pi_fin_gaussianTradeOff_ge (fun j => hPQ (e.symm j)) hα

/-- **Finite-product Gaussian tensor-product identity**
([DongRothSu2022, Proposition D.1(5), p. 50]): for any finite index type `ι`,
`T(𝒩(0, I_ι), 𝒩(μ, I_ι))(α) = G_{√(∑ i, (μ i)²)}(α)` on `[0, 1]`. -/
theorem tradeOff_pi_gaussianReal {ι : Type*} [Fintype ι] (μ : ι → ℝ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun i : ι => gaussianReal (μ i) 1) α =
      gaussianTradeOff √(∑ i : ι, μ i ^ 2) α := by
  refine le_antisymm ?_ ?_
  · set r := √(∑ i : ι, μ i ^ 2) with hr_def
    have hsum_nn : 0 ≤ ∑ i : ι, μ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hdot : ∑ i : ι, μ i ^ 2 = r ^ 2 := (Real.sq_sqrt hsum_nn).symm
    rcases (Real.sqrt_nonneg (∑ i : ι, μ i ^ 2)).eq_or_lt with hr0 | hrpos
    · have hsum0 : ∑ i : ι, μ i ^ 2 = 0 := (Real.sqrt_eq_zero hsum_nn).mp hr0.symm
      have hμ0 : ∀ i, μ i = 0 := fun i => sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (μ j))).mp hsum0 i
          (Finset.mem_univ i)
      rw [show (fun i : ι => gaussianReal (μ i) 1) = fun _ => gaussianReal 0 1 from
        funext fun i => by rw [hμ0 i], tradeOff_self _ hα, hr_def, ← hr0,
        gaussianTradeOff_zero_left hα]
    · let g : (ι → ℝ) → ℝ := fun y => (μ ⬝ᵥ y) / r
      have hg : Measurable g := by
        unfold g dotProduct
        fun_prop
      have hmap0 : (Measure.pi fun _ : ι => gaussianReal 0 1).map g = gaussianReal 0 1 := by
        have hcomp : g = (fun z => r⁻¹ * z) ∘ (μ ⬝ᵥ ·) := funext fun y => div_eq_inv_mul _ _
        have hdotm : Measurable fun y : ι → ℝ => μ ⬝ᵥ y := by
          unfold dotProduct
          fun_prop
        rw [hcomp, ← Measure.map_map (by fun_prop) hdotm,
          pi_gaussianReal_map_dotProduct, gaussianReal_map_const_mul, mul_zero]
        congr 1
        ext
        simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk, coe_nnNorm, NNReal.coe_one]
        rw [← sqrt_dotProduct_self_eq_norm, show μ ⬝ᵥ μ = r ^ 2 by simpa only [dotProduct, ← sq],
          Real.sq_sqrt (sq_nonneg r), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      have hshift : (Measure.pi fun i : ι => gaussianReal (μ i) 1) =
          (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun y i => y i + μ i) := by
        rw [Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun i y => y + μ i)
          (fun _ => (measurable_id.add measurable_const).aemeasurable)]
        congr 1
        funext i
        rw [gaussianReal_map_add_const, zero_add]
      have hmapμ : (Measure.pi fun i : ι => gaussianReal (μ i) 1).map g = gaussianReal r 1 := by
        have hadd_m : Measurable fun (y : ι → ℝ) (i : ι) => y i + μ i :=
          measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add measurable_const
        have hcomp : g ∘ (fun y i => y i + μ i) = (· + r) ∘ g := funext fun y => by
          simp only [Function.comp_apply, g, dotProduct, mul_add, Finset.sum_add_distrib, add_div]
          rw [show ∑ i : ι, μ i * μ i = r ^ 2 by simpa only [← sq], sq,
            mul_div_cancel_right₀ r hrpos.ne']
        rw [hshift, Measure.map_map hg hadd_m, hcomp, ← Measure.map_map (by fun_prop) hg,
          hmap0, gaussianReal_map_add_const, zero_add]
      have hdpi := tradeOff_map_ge (Measure.pi fun _ : ι => gaussianReal 0 1)
        (Measure.pi fun i : ι => gaussianReal (μ i) 1) hg hα.1
      rwa [hmap0, hmapμ, tradeOff_gaussianReal_std hrpos.le hα] at hdpi
  · have hge := tradeOff_pi_gaussianTradeOff_ge
      (P := fun _ : ι => gaussianReal 0 1) (Q := fun i : ι => gaussianReal (μ i) 1)
      (μ := fun i => |μ i|)
      (fun i β hβ => by simpa using (tradeOff_gaussianReal 0 (μ i) one_ne_zero hβ).ge) hα
    simpa only [sq_abs] using hge

/-! ### Non-vacuous concrete witnesses -/

/-- Concrete evaluation at `μ = 1, α = 1/2`:
`T(𝒩(0, 1), 𝒩(1, 1))(1/2) = G_1(1/2) = Φ(-1) ∈ (0, 1/2)` (strictly below `1 - 1/2 = 1/2`). -/
private example :
    tradeOff (gaussianReal 0 1) (gaussianReal 1 1) (1 / 2) = Φ (-1) ∧
      0 < Φ (-1) ∧ Φ (-1) < 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [tradeOff_gaussianReal_std zero_le_one hmem, gaussianTradeOff_apply_of_mem_Ioo 1 hioo]
  have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [hhalf, gaussianQuantile_half, zero_sub]
  have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero (neg_one_lt_zero (R := ℝ))
  rw [cdf_gaussianReal_zero_zero one_ne_zero] at hlt
  refine ⟨rfl, cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _, ?_⟩
  linarith

/-- Concrete 2-fold tensor product witness with `μ = (3, 4)`:
`T(𝒩(0, I₂), 𝒩((3, 4), I₂)) = G_5` on `[0, 1]`. -/
private example {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 3 1).prod (gaussianReal 4 1)) α = gaussianTradeOff 5 α := by
  rw [tradeOff_prod_gaussianReal 3 4 hα]
  congr 1
  have h : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Empty-product (`Fin 0`) boundary contract and `μ = 0` boundary check on `gaussianDelta`:
`T(𝒩(0, I₀), 𝒩(μ, I₀))(α) = 1 - α`, and `gaussianDelta 0 1 < 0` (witnessing why `0 < μ` is
required for `gaussianDelta_nonneg` and `one_add_tradeOffConj_gaussianTradeOff`). -/
private example (μ : Fin 0 → ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (Measure.pi fun _ : Fin 0 => gaussianReal 0 1)
      (Measure.pi fun i : Fin 0 => gaussianReal (μ i) 1) α = 1 - α ∧
      gaussianDelta 0 1 < 0 := by
  refine ⟨?_, ?_⟩
  · rw [tradeOff_pi_gaussianReal μ hα]
    simp [gaussianTradeOff_zero_left hα]
  · simp only [gaussianDelta, div_zero, zero_div, add_zero, sub_zero,
      cdf_gaussianReal_zero_zero one_ne_zero]
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith

end Cslib.Probability
