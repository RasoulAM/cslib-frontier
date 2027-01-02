/-
Copyright (c) 2026 Will Oursler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Cone/ConicDuality.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed convex cones, Moreau polar duality, statistical dimension, and subspace cones

This file develops conic duality, Gaussian statistical dimension, and polyhedral subspace-plus-
orthant cones on top of `Cslib.metricProjection` and `Cslib.distToSet`
(`CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection`) and
`ProbabilityTheory.stdGaussian`:

1. **Closed convex cones and polar cones**: `IsClosedConvexCone C` and the polar cone
   `polarCone C = {u | ∀ x ∈ C, ⟪u, x⟫ ≤ 0}` in a real inner product space.
2. **Moreau's cone decomposition and the bipolar theorem**: for every closed convex cone `C` in a
   complete real inner product space, `z - Π_C(z) ∈ C°`, `⟪Π_C(z), z - Π_C(z)⟫ = 0`,
   `‖z‖² = ‖Π_C(z)‖² + dist(z, C)²`, `Π_{C°}(z) = z - Π_C(z)`, and `C°° = C`, plus the polar
   dual representation of `dist(z, C)`.
3. **Statistical dimension**: `statDim C = E[‖Π_C(g)‖²]` for `g ~ stdGaussian E` on a
   finite-dimensional real inner product space `E`, satisfying `0 ≤ statDim C ≤ finrank ℝ E`,
   `statDim C = finrank ℝ E - E[dist(g, C)²]`, and polar complementarity
   `statDim C + statDim (polarCone C) = finrank ℝ E`.
4. **Subspace-plus-orthant cones**: for every linear subspace `W ⊆ EuclideanSpace ℝ ι`
   (`[Fintype ι]`), `subspaceCone W = W + ℝ₊^ι` is unconditionally a closed convex cone with
   nonempty interior (containing the all-ones vector), the squared positive-part distance
   `w ↦ ∑ i, max (w i - z i) 0 ^ 2` attains its minimum on `W` with value
   `dist(z, subspaceCone W)²`, and `statDim (subspaceCone W)` satisfies Lemma 3 of
   Candès and Sur (2020).

## Main definitions

* `Cslib.ForMathlib.IsClosedConvexCone`: nonempty closed convex cone containing `0`.
* `Cslib.ForMathlib.polarCone`: polar cone `{u | ∀ x ∈ C, ⟪u, x⟫ ≤ 0}`.
* `Cslib.ForMathlib.statDim`: Gaussian statistical dimension `E[‖Π_C(g)‖²]`.
* `Cslib.ForMathlib.nonnegOrthant`: closed nonnegative orthant `{u | ∀ i, 0 ≤ u i}` in
  `EuclideanSpace ℝ ι`.
* `Cslib.ForMathlib.subspaceCone`: Minkowski-sum cone `W + nonnegOrthant ι` for a subspace `W`.

## Main results

* `Cslib.ForMathlib.metricProjection_moreau`: Moreau's orthogonal cone decomposition.
* `Cslib.ForMathlib.metricProjection_polarCone`: dual projection `Π_{C°}(z) = z - Π_C(z)`.
* `Cslib.ForMathlib.mem_iff_polarCone`, `Cslib.ForMathlib.polarCone_polarCone`: bipolar theorem.
* `Cslib.ForMathlib.inner_le_distToSet_mul`,
  `Cslib.ForMathlib.exists_unit_polarCone_inner_eq_distToSet`: polar characterization of distance.
* `Cslib.ForMathlib.statDim_eq_finrank_sub_integral_distToSet_sq`,
  `Cslib.ForMathlib.statDim_add_statDim_polarCone`: distance form and polar complementarity of
  statistical dimension.
* `Cslib.ForMathlib.isClosed_subspaceCone`,
  `Cslib.ForMathlib.one_mem_interior_subspaceCone`,
  `Cslib.ForMathlib.exists_min_posPart_sq_subspace`,
  `Cslib.ForMathlib.distToSet_subspaceCone_sq`,
  `Cslib.ForMathlib.statDim_subspaceCone`: unconditional closedness, nonempty interior,
  attainment, squared distance, and statistical dimension of `W + ℝ₊^ι`.

## References

* J.-J. Moreau, *Décomposition orthogonale d'un espace hilbertien selon deux cônes mutuellement
  polaires*, C. R. Acad. Sci. Paris 255 (1962), 238–240.
* D. Amelunxen, M. Lotz, M. B. McCoy, and J. A. Tropp, *Living on the edge: phase transitions in
  convex programs with random data*, Inf. Inference 3(3) (2014), 224–294, §2.2 and Proposition 3.1.
* E. J. Candès and P. Sur, *The phase transition for the existence of the maximum likelihood
  estimate in high-dimensional logistic regression*, Ann. Statist. 48(1) (2020), 27–42, §3.2–3.3
  and Lemma 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Cslib (metricProjection distToSet nonposOrthant)
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Cslib.ForMathlib

/-! ### 1. Closed convex cones and polar cones -/

section ClosedConvexCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate asserting that `C ⊆ E` is a closed convex cone containing `0`. -/
structure IsClosedConvexCone (C : Set E) : Prop where
  /-- `C` is closed in `E`. -/
  isClosed : IsClosed C
  /-- `C` is convex. -/
  convex : Convex ℝ C
  /-- `0 ∈ C`. -/
  zero_mem : (0 : E) ∈ C
  /-- `C` is closed under nonnegative scaling. -/
  smul_mem : ∀ {c : ℝ}, 0 ≤ c → ∀ {x : E}, x ∈ C → c • x ∈ C

/-- Every closed convex cone is nonempty (it contains `0`). -/
theorem IsClosedConvexCone.nonempty {C : Set E} (hC : IsClosedConvexCone C) : C.Nonempty :=
  ⟨0, hC.zero_mem⟩

/-- Every closed convex cone in a complete inner product space is complete. -/
theorem IsClosedConvexCone.isComplete [CompleteSpace E] {C : Set E} (hC : IsClosedConvexCone C) :
    IsComplete C :=
  hC.isClosed.isComplete

/-- The polar cone `C° = {u ∈ E | ∀ x ∈ C, ⟪u, x⟫ ≤ 0}` of a set `C ⊆ E`. -/
def polarCone (C : Set E) : Set E :=
  {u | ∀ x ∈ C, ⟪u, x⟫ ≤ 0}

/-- Membership characterization of `polarCone C`. -/
@[simp]
theorem mem_polarCone_iff {C : Set E} {u : E} : u ∈ polarCone C ↔ ∀ x ∈ C, ⟪u, x⟫ ≤ 0 := by
  rfl

/-- `polarCone C` is always a closed convex cone. -/
theorem isClosedConvexCone_polarCone (C : Set E) : IsClosedConvexCone (polarCone C) where
  isClosed := by
    have h : polarCone C = ⋂ x ∈ C, {u : E | ⟪u, x⟫ ≤ 0} := by
      ext u
      simp only [mem_polarCone_iff, mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_biInter fun x _ => isClosed_le (continuous_id.inner continuous_const)
      continuous_const
  convex := fun u₁ hu₁ u₂ hu₂ a b ha hb _ x hx => by
    rw [mem_polarCone_iff] at hu₁ hu₂
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hu₁ x hx, hu₂ x hx]
  zero_mem := fun x _ => by
    simp
  smul_mem := fun hc _ hu x hx => by
    rw [mem_polarCone_iff] at hu
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hu x hx)

end ClosedConvexCone

/-! ### 2. Moreau cone decomposition, bipolar theorem, and polar distance duality -/

section MoreauDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Moreau's cone decomposition**: for a closed convex cone `C` and `z ∈ E`,
`z - Π_C(z) ∈ C°`, `⟪Π_C(z), z - Π_C(z)⟫ = 0`, and `‖z‖² = ‖Π_C(z)‖² + dist(z, C)²`. -/
theorem metricProjection_moreau {C : Set E} (hC : IsClosedConvexCone C) (z : E) :
    z - metricProjection C z ∈ polarCone C ∧
      ⟪metricProjection C z, z - metricProjection C z⟫ = 0 ∧
      ‖z‖ ^ 2 = ‖metricProjection C z‖ ^ 2 + distToSet C z ^ 2 := by
  set p := metricProjection C z
  have hpC : p ∈ C := Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
  have hvi : ∀ y ∈ C, ⟪z - p, y - p⟫ ≤ 0 :=
    fun y hy => Cslib.inner_sub_metricProjection_le_zero hC.isComplete hC.convex z hy
  have h0 : ⟪z - p, 0 - p⟫ ≤ 0 := hvi 0 hC.zero_mem
  have h2 : ⟪z - p, (2 : ℝ) • p - p⟫ ≤ 0 := hvi ((2 : ℝ) • p) (hC.smul_mem (by norm_num) hpC)
  rw [zero_sub, inner_neg_right] at h0
  rw [show (2 : ℝ) • p - p = p by module] at h2
  have horth : ⟪z - p, p⟫ = 0 := le_antisymm h2 (by linarith)
  have hpol : z - p ∈ polarCone C := fun x hx => by
    have hx' := hvi x hx
    rw [inner_sub_right, horth, sub_zero] at hx'
    exact hx'
  have hpyth : ‖z‖ ^ 2 = ‖p‖ ^ 2 + distToSet C z ^ 2 := by
    have hz : z = p + (z - p) := by abel
    conv_lhs => rw [hz]
    rw [norm_add_sq_real, real_inner_comm (z - p) p, horth, distToSet]
    ring
  exact ⟨hpol, by rwa [real_inner_comm], hpyth⟩

/-- **Moreau's dual projection identity**: projecting `z` onto `C°` gives `z - Π_C(z)`. -/
theorem metricProjection_polarCone {C : Set E} (hC : IsClosedConvexCone C) (z : E) :
    metricProjection (polarCone C) z = z - metricProjection C z := by
  have hpolC := isClosedConvexCone_polarCone C
  obtain ⟨hpol, horth, _⟩ := metricProjection_moreau hC z
  have hpC : metricProjection C z ∈ C :=
    Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
  refine (Cslib.metricProjection_eq_iff hpolC.isComplete hpolC.convex hpol).mpr fun u hu => ?_
  have hsub : z - (z - metricProjection C z) = metricProjection C z := by abel
  rw [hsub, inner_sub_right, horth, sub_zero, real_inner_comm]
  exact hu _ hpC

/-- The distance from `z` to the polar cone `C°` equals `‖Π_C(z)‖`. -/
theorem distToSet_polarCone {C : Set E} (hC : IsClosedConvexCone C) (z : E) :
    distToSet (polarCone C) z = ‖metricProjection C z‖ := by
  rw [distToSet, metricProjection_polarCone hC, sub_sub_cancel]

/-- **Bipolar theorem** for a closed convex cone `C ⊆ E`: `z ∈ C ↔ ∀ u ∈ C°, ⟪u, z⟫ ≤ 0`. -/
theorem mem_iff_polarCone {C : Set E} (hC : IsClosedConvexCone C) (z : E) :
    z ∈ C ↔ ∀ u ∈ polarCone C, ⟪u, z⟫ ≤ 0 := by
  constructor
  · exact fun hz u hu => hu z hz
  · intro h
    set p := metricProjection C z
    have hpC : p ∈ C := Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
    obtain ⟨hpol, horth, _⟩ := metricProjection_moreau hC z
    have hle : ⟪z - p, z⟫ ≤ 0 := h (z - p) hpol
    have hsq : ‖z - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_comm p (z - p), horth, sub_zero]
      exact hle
    have h0 : z - p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (z - p)])
    rwa [sub_eq_zero.mp h0]

/-- Double polar identity `(C°)° = C` for every closed convex cone `C ⊆ E`. -/
theorem polarCone_polarCone {C : Set E} (hC : IsClosedConvexCone C) :
    polarCone (polarCone C) = C := by
  ext z
  rw [mem_polarCone_iff]
  simp_rw [real_inner_comm _ z]
  exact (mem_iff_polarCone hC z).symm

/-- Polar upper bound: `⟪u, z⟫ ≤ dist(z, C) * ‖u‖` for every `u ∈ C°`. -/
theorem inner_le_distToSet_mul {C : Set E} (hC : IsClosedConvexCone C) (z : E)
    {u : E} (hu : u ∈ polarCone C) :
    ⟪u, z⟫ ≤ distToSet C z * ‖u‖ := by
  have hpC : metricProjection C z ∈ C :=
    Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
  have hup : ⟪u, metricProjection C z⟫ ≤ 0 := hu _ hpC
  calc ⟪u, z⟫ = ⟪u, metricProjection C z⟫ + ⟪z - metricProjection C z, u⟫ := by
        rw [real_inner_comm u (z - metricProjection C z), inner_sub_right]
        ring
    _ ≤ ⟪z - metricProjection C z, u⟫ := by linarith
    _ ≤ ‖z - metricProjection C z‖ * ‖u‖ := real_inner_le_norm _ _
    _ = distToSet C z * ‖u‖ := rfl

/-- Polar attainment: when `dist(z, C) > 0`, there is a unit vector `u ∈ C°` achieving
`⟪u, z⟫ = dist(z, C)`. -/
theorem exists_unit_polarCone_inner_eq_distToSet {C : Set E} (hC : IsClosedConvexCone C)
    {z : E} (hd : 0 < distToSet C z) :
    ∃ u ∈ polarCone C, ‖u‖ = 1 ∧ ⟪u, z⟫ = distToSet C z := by
  obtain ⟨hpol, horth, _⟩ := metricProjection_moreau hC z
  set r := z - metricProjection C z
  set d := distToSet C z
  refine ⟨d⁻¹ • r, (isClosedConvexCone_polarCone C).smul_mem (inv_nonneg.mpr hd.le) hpol, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact inv_mul_cancel₀ hd.ne'
  · rw [real_inner_smul_left]
    have hrz : ⟪r, z⟫ = ⟪r, r⟫ := by
      have hdiff : ⟪r, z⟫ - ⟪r, r⟫ = ⟪metricProjection C z, r⟫ := by
        rw [← inner_sub_right, show z - r = metricProjection C z by dsimp only [r]; abel,
          real_inner_comm]
      linarith
    rw [hrz, real_inner_self_eq_norm_sq]
    change d⁻¹ * d ^ 2 = d
    field_simp [hd.ne']

end MoreauDuality

/-! ### 3. Gaussian statistical dimension -/

section StatisticalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Statistical dimension of a cone `C ⊆ E`: `δ(C) = E[‖Π_C(g)‖²]` for `g ~ stdGaussian E`. -/
noncomputable def statDim (C : Set E) : ℝ :=
  ∫ z, ‖metricProjection C z‖ ^ 2 ∂stdGaussian E

omit [BorelSpace E] in
/-- Defining equation for `statDim`. -/
theorem statDim_def (C : Set E) :
    statDim C = ∫ z, ‖metricProjection C z‖ ^ 2 ∂stdGaussian E := by
  rfl

omit [BorelSpace E] in
/-- Statistical dimension is always nonnegative. -/
theorem statDim_nonneg (C : Set E) : 0 ≤ statDim C :=
  integral_nonneg fun _ => sq_nonneg _

private theorem integrable_distToSet_sq {C : Set E} (hC : IsClosedConvexCone C) :
    Integrable (fun z : E => distToSet C z ^ 2) (stdGaussian E) := by
  have hdom : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq
  have hcont : Continuous (fun z : E => distToSet C z ^ 2) :=
    (Cslib.continuous_distToSet hC.nonempty hC.isComplete hC.convex).pow 2
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpy := (metricProjection_moreau hC z).2.2
  linarith [sq_nonneg ‖metricProjection C z‖]

/-- Distance form of statistical dimension:
`statDim C = finrank ℝ E - E[dist(g, C)²]` for every closed convex cone `C ⊆ E`. -/
theorem statDim_eq_finrank_sub_integral_distToSet_sq {C : Set E} (hC : IsClosedConvexCone C) :
    statDim C = (Module.finrank ℝ E : ℝ) - ∫ z, distToSet C z ^ 2 ∂stdGaussian E := by
  have hdom : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq
  have hpt : (fun z : E => ‖metricProjection C z‖ ^ 2) =
      fun z => ‖z‖ ^ 2 - distToSet C z ^ 2 := by
    ext z
    linarith [(metricProjection_moreau hC z).2.2]
  rw [statDim, hpt, integral_sub hdom (integrable_distToSet_sq hC),
    Cslib.ForMathlib.ProbabilityTheory.integral_norm_sq_stdGaussian]

/-- Statistical dimension of a closed convex cone is bounded above by the ambient dimension. -/
theorem statDim_le_finrank {C : Set E} (hC : IsClosedConvexCone C) :
    statDim C ≤ (Module.finrank ℝ E : ℝ) := by
  rw [statDim_eq_finrank_sub_integral_distToSet_sq hC]
  linarith [integral_nonneg (μ := stdGaussian E) fun z => sq_nonneg (distToSet C z)]

/-- **Polar complementarity of statistical dimension**:
`statDim C + statDim (polarCone C) = finrank ℝ E` for every closed convex cone `C ⊆ E`. -/
theorem statDim_add_statDim_polarCone {C : Set E} (hC : IsClosedConvexCone C) :
    statDim C + statDim (polarCone C) = (Module.finrank ℝ E : ℝ) := by
  have hpol : statDim (polarCone C) = ∫ z, distToSet C z ^ 2 ∂stdGaussian E := by
    simp only [statDim, metricProjection_polarCone hC, distToSet]
  rw [statDim_eq_finrank_sub_integral_distToSet_sq hC, hpol]
  ring

end StatisticalDimension

/-! ### 4. Nonnegative orthant and subspace-plus-orthant cones -/

section SubspaceCone

/-- Closed nonnegative orthant `ℝ₊^ι = {u : EuclideanSpace ℝ ι | ∀ i, 0 ≤ u i}`. -/
@[expose] def nonnegOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ i, 0 ≤ u i}

/-- `nonnegOrthant ι` is a closed convex cone. -/
theorem isClosedConvexCone_nonnegOrthant (ι : Type*) [Fintype ι] :
    IsClosedConvexCone (nonnegOrthant ι) where
  isClosed := by
    have h : nonnegOrthant ι = ⋂ i : ι, {u : EuclideanSpace ℝ ι | 0 ≤ u i} := by
      ext u
      simp only [nonnegOrthant, mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  convex := fun _ hu _ hv _ _ ha hb _ i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  zero_mem := fun _ => le_rfl
  smul_mem := fun hc _ hu i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hu i)

/-- The polar cone of `nonnegOrthant ι` is `Cslib.nonposOrthant ι`. -/
theorem polarCone_nonnegOrthant (ι : Type*) [Fintype ι] :
    polarCone (nonnegOrthant ι) = nonposOrthant ι := by
  classical
  ext u
  constructor
  · intro hu i
    have he : WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈ nonnegOrthant ι := fun j => by
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    have hle := hu _ he
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hle
    simpa [Pi.single_apply] using hle
  · intro hu x hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx i) (hu i)

/-- Minkowski-sum cone `C(W) = {w + u | w ∈ W, u ≥ 0}` for a linear subspace `W`. -/
@[expose] def subspaceCone {ι : Type*} (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  {z | ∃ w ∈ W, ∃ u ∈ nonnegOrthant ι, z = w + u}

/-- Membership in `subspaceCone W` is equivalent to `∃ w ∈ W, ∀ i, w i ≤ z i`. -/
theorem mem_subspaceCone_iff {ι : Type*} {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    {z : EuclideanSpace ℝ ι} :
    z ∈ subspaceCone W ↔ ∃ w ∈ W, ∀ i, w i ≤ z i := by
  constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    refine ⟨w, hw, fun i => ?_⟩
    simp only [PiLp.add_apply]
    linarith [hu i]
  · rintro ⟨w, hw, hle⟩
    refine ⟨w, hw, z - w, fun i => ?_, by abel⟩
    simp only [PiLp.sub_apply]
    exact sub_nonneg.mpr (hle i)

/-- `0 ∈ subspaceCone W`. -/
theorem zero_mem_subspaceCone {ι : Type*} (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (0 : EuclideanSpace ℝ ι) ∈ subspaceCone W :=
  ⟨0, W.zero_mem, 0, fun _ => le_rfl, by abel⟩

/-- `subspaceCone W` is convex. -/
theorem convex_subspaceCone {ι : Type*} (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Convex ℝ (subspaceCone W) := by
  rintro z₁ ⟨w₁, hw₁, u₁, hu₁, rfl⟩ z₂ ⟨w₂, hw₂, u₂, hu₂, rfl⟩ a b ha hb _
  refine ⟨a • w₁ + b • w₂, W.add_mem (W.smul_mem a hw₁) (W.smul_mem b hw₂),
    a • u₁ + b • u₂, fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu₁ i)) (mul_nonneg hb (hu₂ i))
  · module

/-- `subspaceCone W` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_subspaceCone {ι : Type*} (W : Submodule ℝ (EuclideanSpace ℝ ι))
    {c : ℝ} (hc : 0 ≤ c) {z : EuclideanSpace ℝ ι} (hz : z ∈ subspaceCone W) :
    c • z ∈ subspaceCone W := by
  rcases hz with ⟨w, hw, u, hu, rfl⟩
  refine ⟨c • w, W.smul_mem c hw, c • u, fun i => ?_, smul_add c w u⟩
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hu i)

/-- For every linear subspace `W ⊆ EuclideanSpace ℝ ι`, `subspaceCone W = W + ℝ₊^ι` is closed. -/
theorem isClosed_subspaceCone {ι : Type*} [Finite ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsClosed (subspaceCone W) := by
  have : Fintype ι := Fintype.ofFinite ι
  let b := Module.finBasis ℝ W
  let A : Matrix ι (Fin (Module.finrank ℝ W)) ℝ := fun i j => (b j : EuclideanSpace ℝ ι) i
  have hmem : ∀ z : EuclideanSpace ℝ ι,
      z ∈ subspaceCone W ↔
        ∃ x : Fin (Module.finrank ℝ W) → ℝ, Matrix.mulVec A x ≤ z.ofLp := fun z => by
    rw [mem_subspaceCone_iff]
    constructor
    · rintro ⟨w, hw, hle⟩
      refine ⟨b.repr ⟨w, hw⟩, fun i => ?_⟩
      have hw_eq : (∑ j, b.repr ⟨w, hw⟩ j • (b j : EuclideanSpace ℝ ι)) = w := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      have hcoord : Matrix.mulVec A (b.repr ⟨w, hw⟩) i = w i := by
        conv_rhs => rw [← hw_eq]
        simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rw [hcoord]
      exact hle i
    · rintro ⟨x, hx⟩
      refine ⟨∑ j, x j • (b j : EuclideanSpace ℝ ι),
        W.sum_mem fun j _ => W.smul_mem (x j) (b j).property, fun i => ?_⟩
      have hcoord : (∑ j, x j • (b j : EuclideanSpace ℝ ι)) i = Matrix.mulVec A x i := by
        simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rw [hcoord]
      exact hx i
  have heq : subspaceCone W =
      ⋂ y ∈ {y : ι → ℝ | 0 ≤ y ∧ Matrix.vecMul y A = 0},
        {z : EuclideanSpace ℝ ι | 0 ≤ y ⬝ᵥ z.ofLp} := by
    ext z
    simp only [hmem, Matrix.exists_mulVec_le_iff, mem_iInter, mem_ofPred_eq, and_imp]
  rw [heq]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 _ i))

/-- `subspaceCone W` is a closed convex cone for every linear subspace `W`. -/
theorem isClosedConvexCone_subspaceCone {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsClosedConvexCone (subspaceCone W) :=
  ⟨isClosed_subspaceCone W, convex_subspaceCone W, zero_mem_subspaceCone W,
    fun hc _ hx => smul_mem_subspaceCone W hc hx⟩

/-- The all-ones vector lies in `interior (subspaceCone W)` for every subspace `W`. -/
theorem one_mem_interior_subspaceCone {ι : Type*} [Finite ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    WithLp.toLp 2 (fun _ : ι => (1 : ℝ)) ∈ interior (subspaceCone W) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, one_pos, fun z hz => mem_subspaceCone_iff.mpr ⟨0, W.zero_mem, fun i => ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hi : |z i - 1| < 1 := by
    have hle := PiLp.norm_apply_le (z - WithLp.toLp 2 (fun _ : ι => (1 : ℝ))) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hle
    exact lt_of_le_of_lt hle hz
  simp only [PiLp.zero_apply]
  linarith [(abs_lt.mp hi).1]

private theorem sub_add_max_sq_eq (a b : ℝ) :
    (a - (b + max (a - b) 0)) ^ 2 = max (b - a) 0 ^ 2 := by
  rcases le_total 0 (a - b) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

private theorem exists_subspaceCone_posPart_sq {ι : Type*} [Fintype ι]
    {W : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι} (hw : w ∈ W)
    (z : EuclideanSpace ℝ ι) :
    ∃ c ∈ subspaceCone W, ∑ i : ι, (z i - c i) ^ 2 = ∑ i : ι, max (w i - z i) 0 ^ 2 := by
  refine ⟨WithLp.toLp 2 fun i => w i + max (z i - w i) 0,
    ⟨w, hw, WithLp.toLp 2 fun i => max (z i - w i) 0, fun _ => le_max_right _ _, by
      ext i
      rfl⟩, Finset.sum_congr rfl fun i _ => sub_add_max_sq_eq (z i) (w i)⟩

/-- For every subspace `W ⊆ EuclideanSpace ℝ ι` and `z`, the squared positive-part distance
`w ↦ ∑ i, max (w i - z i) 0 ^ 2` attains its minimum over `W`, and that minimum lower-bounds
`∑ i, (z i - c i) ^ 2` for every `c ∈ subspaceCone W`. -/
theorem exists_min_posPart_sq_subspace {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    ∃ w₀ ∈ W,
      (∀ w ∈ W, ∑ i : ι, max (w₀ i - z i) 0 ^ 2 ≤ ∑ i : ι, max (w i - z i) 0 ^ 2) ∧
      (∀ c ∈ subspaceCone W, ∑ i : ι, max (w₀ i - z i) 0 ^ 2 ≤ ∑ i : ι, (z i - c i) ^ 2) := by
  have hC := isClosedConvexCone_subspaceCone W
  have hpC : metricProjection (subspaceCone W) z ∈ subspaceCone W :=
    Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
  rcases hpC with ⟨w₀, hw₀, u₀, hu₀, hvu⟩
  have hlo : ∑ i : ι, max (w₀ i - z i) 0 ^ 2 ≤ distToSet (subspaceCone W) z ^ 2 := by
    rw [distToSet, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hvi : (z - metricProjection (subspaceCone W) z) i = z i - (w₀ i + u₀ i) := by
      rw [hvu, PiLp.sub_apply, PiLp.add_apply]
    rw [hvi]
    by_cases h : 0 ≤ w₀ i - z i
    · rw [max_eq_left h]
      nlinarith [hu₀ i]
    · rw [max_eq_right (not_le.mp h).le]
      nlinarith [sq_nonneg (z i - (w₀ i + u₀ i))]
  have hcone : ∀ c ∈ subspaceCone W,
      ∑ i : ι, max (w₀ i - z i) 0 ^ 2 ≤ ∑ i : ι, (z i - c i) ^ 2 := fun c hc => by
    have h1 := pow_le_pow_left₀ (Cslib.distToSet_nonneg _ _)
      (Cslib.distToSet_le_norm_sub hC.isComplete hC.convex hc z) 2
    rw [EuclideanSpace.real_norm_sq_eq (z - c)] at h1
    exact hlo.trans h1
  refine ⟨w₀, hw₀, fun w hw => ?_, hcone⟩
  obtain ⟨c, hc, hceq⟩ := exists_subspaceCone_posPart_sq hw z
  exact (hcone c hc).trans_eq hceq

/-- Exact squared Euclidean distance to `subspaceCone W`:
`dist(z, subspaceCone W)² = inf_{w ∈ W} ∑ i, max (w i - z i) 0 ^ 2`. -/
theorem distToSet_subspaceCone_sq {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    distToSet (subspaceCone W) z ^ 2 =
      sInf ((fun w : EuclideanSpace ℝ ι => ∑ i : ι, max (w i - z i) 0 ^ 2) '' (W : Set _)) := by
  have hC := isClosedConvexCone_subspaceCone W
  obtain ⟨w₀, hw₀, hmin, hcone⟩ := exists_min_posPart_sq_subspace W z
  have hpC : metricProjection (subspaceCone W) z ∈ subspaceCone W :=
    Cslib.metricProjection_mem hC.nonempty hC.isComplete hC.convex z
  have h1 : ∑ i : ι, max (w₀ i - z i) 0 ^ 2 ≤ distToSet (subspaceCone W) z ^ 2 := by
    rw [distToSet, EuclideanSpace.real_norm_sq_eq]
    exact hcone _ hpC
  have h2 : distToSet (subspaceCone W) z ^ 2 ≤ ∑ i : ι, max (w₀ i - z i) 0 ^ 2 := by
    obtain ⟨c, hc, hceq⟩ := exists_subspaceCone_posPart_sq hw₀ z
    have hle := pow_le_pow_left₀ (Cslib.distToSet_nonneg _ _)
      (Cslib.distToSet_le_norm_sub hC.isComplete hC.convex hc z) 2
    rw [EuclideanSpace.real_norm_sq_eq (z - c)] at hle
    exact hle.trans_eq hceq
  have hinf :
      sInf ((fun w : EuclideanSpace ℝ ι => ∑ i : ι, max (w i - z i) 0 ^ 2) '' (W : Set _)) =
        ∑ i : ι, max (w₀ i - z i) 0 ^ 2 :=
    le_antisymm
      (csInf_le ⟨0, Set.forall_mem_image.mpr fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
        ⟨w₀, hw₀, rfl⟩)
      (le_csInf ⟨_, w₀, hw₀, rfl⟩ (Set.forall_mem_image.mpr fun w hw => hmin w hw))
  linarith

/-- Statistical dimension of `subspaceCone W` (Candès–Sur 2020, Lemma 3):
`statDim (subspaceCone W) = Fintype.card ι - E[inf_{w ∈ W} ∑ i, max (w i - g i) 0 ^ 2]`. -/
theorem statDim_subspaceCone {ι : Type*} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    statDim (subspaceCone W) =
      (Fintype.card ι : ℝ) - ∫ z,
        sInf ((fun w : EuclideanSpace ℝ ι => ∑ i : ι, max (w i - z i) 0 ^ 2) '' (W : Set _))
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [statDim_eq_finrank_sub_integral_distToSet_sq (isClosedConvexCone_subspaceCone W),
    finrank_euclideanSpace]
  simp only [distToSet_subspaceCone_sq]

end SubspaceCone

/-! ### 5. Non-vacuity witnesses -/

example : IsClosedConvexCone (nonnegOrthant (Fin 2)) :=
  isClosedConvexCone_nonnegOrthant (Fin 2)

example : polarCone (nonnegOrthant (Fin 2)) = nonposOrthant (Fin 2) :=
  polarCone_nonnegOrthant (Fin 2)

example :
    IsClosedConvexCone (subspaceCone (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)) ∈
        interior (subspaceCone (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      0 ≤ statDim (subspaceCone (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      statDim (subspaceCone (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))) ≤ 2 := by
  have hC := isClosedConvexCone_subspaceCone (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
  refine ⟨hC, one_mem_interior_subspaceCone _, statDim_nonneg _, ?_⟩
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using statDim_le_finrank hC

end Cslib.ForMathlib
