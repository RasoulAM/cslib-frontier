/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Uniform sphere measure and Gaussian polar decomposition

For ambient dimension `d`, defines the uniform probability measure `sphereMeasure d` on the unit
sphere in `EuclideanSpace ℝ (Fin d)` as the pushforward of `stdGaussian` under radial
normalization `x ↦ ‖x‖⁻¹ • x`. Using Mathlib's `stdGaussian_map` and polar decomposition
`Measure.measurePreserving_homeomorphUnitSphereProd`, we establish:

* `O(d)`-invariance of `sphereMeasure d` (`sphereMeasure_map_linearIsometryEquiv`) and an explicit
  Householder reflection sending `e₀` to any unit vector (`exists_linearIsometryEquiv_e0`).
* Exact polar factorization of `stdGaussian` into independent radius and uniform direction
  (`stdGaussian_polar_factor`, `integral_stdGaussian_normalize_norm`).

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.normalizeVec`: radial normalization `x ↦ ‖x‖⁻¹ • x`.
* `Cslib.ForMathlib.ProbabilityTheory.sphereMeasure`: uniform probability measure on the unit
  sphere in `EuclideanSpace ℝ (Fin d)`.
-/

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- The uniform probability measure on the unit sphere in `EuclideanSpace ℝ (Fin d)`, defined as
the pushforward of the standard Gaussian measure under radial normalization. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec

theorem sphereMeasure_eq_map_normalizeVec (d : ℕ) :
    sphereMeasure d = (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec := by
  rw [sphereMeasure]

theorem measurable_normalizeVec (d : ℕ) : Measurable (@normalizeVec d) :=
  continuous_norm.measurable.inv.smul measurable_id

instance isProbabilityMeasure_sphereMeasure (d : ℕ) : IsProbabilityMeasure (sphereMeasure d) :=
  ⟨by rw [sphereMeasure, Measure.map_apply (measurable_normalizeVec d) .univ, preimage_univ,
    measure_univ]⟩

theorem stdGaussian_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    rw [← norm_ne_zero_iff]
    simp [e0]
  simpa using (measure_mono (s := {0}) (t := {x | ⟪e0, x⟫ ∈ ({0} : Set ℝ)}) (by simp)).trans
    (stdGaussian_inner_mem_le he0 (measurableSet_singleton 0))

theorem ae_ne_zero_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  simpa [ae_iff] using stdGaussian_singleton_zero_eq_zero hd

theorem ae_norm_eq_one_sphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂sphereMeasure d, ‖x‖ = 1 := by
  rw [sphereMeasure, ae_map_iff (measurable_normalizeVec d).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_ne_zero_stdGaussian hd] with x hx
  simp [normalizeVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- `sphereMeasure d` is invariant under every linear isometry equivalence (`O(d)`-invariance). -/
theorem sphereMeasure_map_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (sphereMeasure d).map U = sphereMeasure d := by
  rw [sphereMeasure, Measure.map_map U.continuous.measurable (measurable_normalizeVec d),
    show ⇑U ∘ normalizeVec = normalizeVec ∘ ⇑U from
      funext fun x => by simp [normalizeVec, map_smul, U.norm_map],
    ← Measure.map_map (measurable_normalizeVec d) U.continuous.measurable, stdGaussian_map U]

/-- Explicit Householder reflection sending `e₀` to any unit vector `x`. -/
theorem exists_linearIsometryEquiv_e0 {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ 1) = x := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  exact ⟨Submodule.reflection (ℝ ∙ (e0 - x))ᗮ, Submodule.reflection_sub (by simp [e0, hx])⟩

/-! ### Gaussian polar decomposition -/

/-- Polar factorization of `stdGaussian` on `EuclideanSpace ℝ (Fin (m + 1))`: radius `‖x‖` and
direction `normalizeVec x` are independent, and the radial law is proportional to
`r ^ m * exp (-r ^ 2 / 2)` on `(0, ∞)`. -/
theorem stdGaussian_polar_factor (m : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (‖x‖, normalizeVec x)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm).prod (sphereMeasure (m + 1)) ∧
    ∃ c : ℝ≥0∞, (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      c • (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have : Nontrivial E := ⟨⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 0⟩⟩
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r ^ 2 / 2))
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow m
  let νR : Measure (Set.Ioi (0 : ℝ)) := μR.withDensity (fun r => ρ r.val)
  let φ : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → E :=
    Subtype.val ∘ (homeomorphUnitSphereProd E).symm
  have hφ_meas : Measurable φ :=
    measurable_subtypeVal.comp (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hφ_norm (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : ‖φ p‖ = p.2.val := by
    simp [φ, homeomorphUnitSphereProd, norm_smul, abs_of_pos p.2.property.out]
  have hφ_dir (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : normalizeVec (φ p) = p.1.val := by
    simp [φ, homeomorphUnitSphereProd, normalizeVec, norm_smul, abs_of_pos p.2.property.out,
      smul_smul, inv_mul_cancel₀ p.2.property.out.ne']
  have hφ_vol : (μS.prod μR).map φ = volume := by
    have hmp := (show Module.finrank ℝ E - 1 = m by simp [E]) ▸
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hsymm : (μS.prod μR).map (homeomorphUnitSphereProd E).symm = volume.comap Subtype.val :=
      (hmp.symm (homeomorphUnitSphereProd E).toMeasurableEquiv).map_eq
    rw [show φ = Subtype.val ∘ (homeomorphUnitSphereProd E).symm from rfl,
      ← Measure.map_map measurable_subtypeVal
        (homeomorphUnitSphereProd E).symm.continuous.measurable,
      hsymm, (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).map_comap,
      Subtype.range_coe, restrict_compl_singleton]
  have hstd : stdGaussian E = (μS.prod νR).map φ := by
    rw [show μS.prod νR = (μS.prod μR).withDensity (fun p => ρ p.2.val) from
        prod_withDensity_right (by fun_prop), stdGaussian_eq_withDensity (E := E)]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
      ← hφ_vol, setLIntegral_map (f := fun x : E =>
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2) / √(2 * π) ^ Module.finrank ℝ E))
        hs (by fun_prop) hφ_meas]
    exact setLIntegral_congr_fun (hφ_meas hs) fun p _ => by
      simp only [ρ, hφ_norm p, E, finrank_euclideanSpace_fin, div_eq_inv_mul, inv_pow]
  have hcS0 : μS Set.univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure E)))
  have hprod_one : μS Set.univ * νR Set.univ = 1 := by
    simpa [hstd, Measure.map_apply hφ_meas .univ, ← univ_prod_univ, Measure.prod_prod] using
      (measure_univ : (stdGaussian E) Set.univ = 1)
  have : IsFiniteMeasure νR := ⟨lt_top_iff_ne_top.mpr fun h => by simp [h, hcS0] at hprod_one⟩
  have hm : Measurable (fun x : E => (‖x‖, normalizeVec x)) :=
    continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))
  have hjoint : (stdGaussian E).map (fun x => (‖x‖, normalizeVec x)) =
      (νR.map Subtype.val).prod (μS.map Subtype.val) := by
    rw [hstd, Measure.map_map hm hφ_meas,
      Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal, ← Measure.prod_swap,
      Measure.map_map (hm.comp hφ_meas) measurable_swap]
    congr 1
    ext p <;> simp [hφ_norm, hφ_dir]
  have hrad : (stdGaussian E).map norm = μS Set.univ • νR.map Subtype.val := by
    have := congr_arg (Measure.map Prod.fst) hjoint
    rwa [Measure.map_map measurable_fst hm, Measure.map_fst_prod,
      Measure.map_apply measurable_subtypeVal .univ, Set.preimage_univ] at this
  have hsph : sphereMeasure (m + 1) = νR Set.univ • μS.map Subtype.val := by
    have := congr_arg (Measure.map Prod.snd) hjoint
    rwa [Measure.map_map measurable_snd hm, Measure.map_snd_prod,
      Measure.map_apply measurable_subtypeVal .univ, Set.preimage_univ] at this
  refine ⟨by rw [hjoint, hrad, hsph, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        hprod_one, one_smul],
      μS Set.univ * ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1)), ?_⟩
  rw [hrad]
  ext s hs
  have hmc := (MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).map_comap
    (volume : Measure ℝ)
  rw [Subtype.range_coe] at hmc
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply measurable_subtypeVal hs,
    withDensity_apply _ hs, ← hmc, setLIntegral_map hs (by fun_prop) measurable_subtypeVal,
    show νR = (volume.comap Subtype.val).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) * ρ r.val) from
        (withDensity_mul _ (by fun_prop) (by fun_prop)).symm,
    withDensity_apply _ (measurable_subtypeVal hs), mul_assoc,
    ← lintegral_const_mul (ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1))) (by fun_prop)]
  congr 1
  refine setLIntegral_congr_fun (measurable_subtypeVal hs) fun r _ => ?_
  dsimp only [ρ]
  rw [← ENNReal.ofReal_mul (pow_nonneg r.property.out.le _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Independence of direction `normalizeVec x` and radius `‖x‖` under `stdGaussian`. -/
theorem integral_stdGaussian_normalize_norm {d : ℕ} (hd : 1 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hΨ : Measurable Ψ)
    (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, Ψ (normalizeVec x, ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ u, ∫ z, Ψ (u, ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂sphereMeasure d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨B, hB⟩ := hbd
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (normalizeVec x, ‖x‖)) =
      (sphereMeasure (m + 1)).prod ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm) := by
    rw [← Measure.prod_swap, ← (stdGaussian_polar_factor m).1,
      Measure.map_map measurable_swap
        (continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1)))]
    rfl
  rw [← integral_map
      ((measurable_normalizeVec (m + 1)).prodMk continuous_norm.measurable).aemeasurable
      hΨ.aestronglyMeasurable, hmap,
    integral_prod _ (Integrable.of_bound hΨ.aestronglyMeasurable B
      (.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p))]
  exact integral_congr_ae (.of_forall fun u =>
    integral_map continuous_norm.measurable.aemeasurable
      (hΨ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

private theorem lintegral_pow_mul_exp_neg_sq_div_two_Ioi (k : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k * Real.exp (-r ^ 2 / 2)) =
      ENNReal.ofReal ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ)) (b := 1 / 2)
    two_pos hk (by norm_num)
  have hcongr :
      (fun r : ℝ => r ^ k * Real.exp (-r ^ 2 / 2)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun r : ℝ => r ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * r ^ (2 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r _ => by
      rw [Real.rpow_natCast, Real.rpow_two]
      congr 2
      ring
  have hpos :
      0 < (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
      (Real.Gamma_pos_of_pos (by positivity))
  have hint : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
    by_contra hni
    have h0 : ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 2 / 2) = 0 := integral_undef hni
    rw [integral_congr_ae hcongr, hval] at h0
    exact hpos.ne' h0
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ => r ^ k * Real.exp (-r ^ 2 / 2) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun r hr => mul_nonneg (pow_nonneg hr.out.le k) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_congr_ae hcongr, hval]
  congr 1
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show -(-((k : ℝ) + 1) / 2) = ((k : ℝ) + 1) / 2 by ring,
    show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
    ← Real.rpow_add two_pos,
    show ((k : ℝ) + 1) / 2 + (-1 : ℝ) = ((k : ℝ) - 1) / 2 by ring]

/-- Exact even radial moments of the standard Gaussian in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`):
`∫ g, ‖g‖ ^ (2 * m) ∂stdGaussian = 2 ^ m * Γ(m + d / 2) / Γ(d / 2)`. -/
theorem stdGaussian_integral_norm_pow_even {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ (2 * m) ∂(stdGaussian _) =
      (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨_, c, hc⟩ := stdGaussian_polar_factor k
  have hlint (j : ℕ) :
      ∫⁻ g : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (‖g‖ ^ (2 * j)) ∂(stdGaussian _) =
        c * ENNReal.ofReal ((2 : ℝ) ^ ((((k + 2 * j : ℕ) : ℝ) - 1) / 2) *
          Real.Gamma ((((k + 2 * j : ℕ) : ℝ) + 1) / 2)) := by
    rw [← lintegral_map (f := fun r : ℝ => ENNReal.ofReal (r ^ (2 * j)))
      (by fun_prop) continuous_norm.measurable, hc, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    congr 1
    rw [← lintegral_pow_mul_exp_neg_sq_div_two_Ioi (k + 2 * j)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le)]
    congr 1
    rw [pow_add]
    ring
  have h0 := hlint 0
  simp only [mul_zero, pow_zero, add_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
    one_mul] at h0
  have hval_pos (j : ℕ) :
      0 < (2 : ℝ) ^ ((((k + 2 * j : ℕ) : ℝ) - 1) / 2) *
        Real.Gamma ((((k + 2 * j : ℕ) : ℝ) + 1) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hc_ne_top : c ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by simpa using hval_pos 0)).ne'] at h0
    exact ENNReal.one_ne_top h0
  have hc_toReal : c.toReal =
      ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Real.Gamma (((k : ℝ) + 1) / 2))⁻¹ := by
    have h1 := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by simpa using (hval_pos 0).le)] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun g => pow_nonneg (norm_nonneg g) _) (by fun_prop),
    hlint m, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hval_pos m).le, hc_toReal]
  have hpow : (2 : ℝ) ^ (((k : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hG0 : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hexp_split : (((k + 2 * m : ℕ) : ℝ) - 1) / 2 = (m : ℝ) + ((k : ℝ) - 1) / 2 := by
    push_cast
    ring
  have h2m : (2 : ℝ) ^ ((((k + 2 * m : ℕ) : ℝ) - 1) / 2) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [hexp_split, Real.rpow_add two_pos, Real.rpow_natCast]
  have harg1 : (((k + 2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by
    push_cast
    ring
  have harg2 : ((k : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2 := by
    push_cast
    ring
  rw [h2m, harg1, harg2]
  field_simp [hpow, hG0]

end Cslib.ForMathlib.ProbabilityTheory
