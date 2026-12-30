/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.HaarToSphere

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

end Cslib.ForMathlib.ProbabilityTheory
