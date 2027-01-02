/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/ConicExtension/Polar.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# One-sided real polar sets, convex bodies, and Minkowski's theorem

Convex-analytic foundations for conic lifts [GouveiaParriloThomas2013, Section 2, p. 3]:
one-sided polar sets `C° = {y | ∀ x ∈ C, ⟪x, y⟫_ℝ ≤ 1}`, compact convex bodies containing `0` in
their interior, polarity duality, and finite-dimensional Minkowski's extreme-point theorem in any
real normed space.

## Main definitions

* `Cslib.ForMathlib.ConicExtension.realPolar`: one-sided real polar `{y | ∀ x ∈ C, ⟪x, y⟫_ℝ ≤ 1}`.
* `Cslib.ForMathlib.ConicExtension.IsConvexBody`: compact convex set with `0` in its interior.

## Main results

* `Cslib.ForMathlib.ConicExtension.realPolar_realPolar_eq`: one-sided bipolar theorem for closed
  convex sets containing `0`.
* `Cslib.ForMathlib.ConicExtension.IsConvexBody.isConvexBody_realPolar`: polarity preserves convex
  bodies in finite dimensions.
* `Cslib.ForMathlib.ConicExtension.convexHull_extremePoints_eq_self`: finite-dimensional Minkowski
  theorem (`convexHull ℝ (C.extremePoints ℝ) = C`) in any real normed space.

## References

* [GouveiaParriloThomas2013], Section 2 (p. 3)
-/

public section

open Set
open scoped InnerProductSpace

namespace Cslib.ForMathlib.ConicExtension

section InteriorSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From an interior point `w₀ ∈ interior s`, stepping slightly along any direction `u` stays in
`s`. -/
theorem exists_pos_smul_add_mem_of_mem_interior {s : Set E} {w₀ : E}
    (hw₀ : w₀ ∈ interior s) (u : E) : ∃ t : ℝ, 0 < t ∧ w₀ + t • u ∈ s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀)
  refine ⟨(r / 2) / (‖u‖ + 1), by positivity, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have h1 : (r / 2) / (‖u‖ + 1) * ‖u‖ < (r / 2) / (‖u‖ + 1) * (‖u‖ + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith [div_mul_cancel₀ (r / 2) (by positivity : ‖u‖ + 1 ≠ 0)]

/-- From an intrinsic-interior point `x ∈ intrinsicInterior ℝ D`, stepping slightly past `x` away
from any `y ∈ D` stays in `D`. -/
theorem exists_pos_smul_sub_add_mem_of_mem_intrinsicInterior {D : Set E} {x y : E}
    (hx : x ∈ intrinsicInterior ℝ D) (hy : y ∈ D) : ∃ s : ℝ, 0 < s ∧ x + s • (x - y) ∈ D := by
  obtain ⟨x', hx'_int, hx'_eq⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx'_int)
  let s : ℝ := (r / 2) / (‖x - y‖ + 1)
  have hs : 0 < s := by positivity
  let z' : affineSpan ℝ D := ⟨x + s • (x - y), by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ D).direction.smul_mem s
      (direction_affineSpan ℝ D ▸ (vsub_eq_sub x y ▸
        vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx) hy)))
      (subset_affineSpan ℝ D (intrinsicInterior_subset hx))⟩
  refine ⟨s, hs, hball (show z' ∈ Metric.ball x' r by
    rw [Metric.mem_ball, Subtype.dist_eq, hx'_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    have h1 : s * ‖x - y‖ < s * (‖x - y‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hs
    linarith [div_mul_cancel₀ (r / 2) (by positivity : ‖x - y‖ + 1 ≠ 0)])⟩

end InteriorSteps

section ConvexBodies

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A **convex body** in `E`: a compact convex set with `0` in its interior
[GouveiaParriloThomas2013, Section 2, p. 3]. -/
structure IsConvexBody (C : Set E) : Prop where
  /-- Compactness of `C`. -/
  isCompact : IsCompact C
  /-- Convexity of `C`. -/
  convex : Convex ℝ C
  /-- The origin lies in the topological interior of `C`. -/
  zero_mem_interior : (0 : E) ∈ interior C

theorem IsConvexBody.zero_mem {C : Set E} (hC : IsConvexBody C) : (0 : E) ∈ C :=
  interior_subset hC.zero_mem_interior

theorem IsConvexBody.nonempty {C : Set E} (hC : IsConvexBody C) : C.Nonempty := ⟨0, hC.zero_mem⟩

theorem IsConvexBody.isClosed [T2Space E] {C : Set E} (hC : IsConvexBody C) : IsClosed C :=
  hC.isCompact.isClosed

end ConvexBodies

section ConvexBodiesNormed

theorem IsConvexBody.isBounded {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : IsConvexBody C) : Bornology.IsBounded C :=
  hC.isCompact.isBounded

theorem IsConvexBody.nontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {C : Set E} (hC : IsConvexBody C) : C.Nontrivial := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨t, ht, htv⟩ := exists_pos_smul_add_mem_of_mem_interior hC.zero_mem_interior v
  exact ⟨0, hC.zero_mem, t • v, by simpa only [zero_add] using htv,
    (smul_ne_zero ht.ne' hv).symm⟩

end ConvexBodiesNormed

section Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-sided convex-analytic **real polar** `C° = {y | ∀ x ∈ C, ⟪x, y⟫_ℝ ≤ 1}`
[GouveiaParriloThomas2013, Section 2, p. 3]. -/
def realPolar (C : Set E) : Set E := {y : E | ∀ x ∈ C, ⟪x, y⟫_ℝ ≤ 1}

/-- Membership characterization for `realPolar`. -/
@[simp, scoped grind =]
theorem mem_realPolar {C : Set E} {y : E} : y ∈ realPolar C ↔ ∀ x ∈ C, ⟪x, y⟫_ℝ ≤ 1 := by rfl

/-- The origin always belongs to `realPolar C`. -/
theorem zero_mem_realPolar (C : Set E) : (0 : E) ∈ realPolar C := fun _ _ => by
  simp only [inner_zero_right, zero_le_one]

/-- The real polar of any set is convex. -/
theorem convex_realPolar (C : Set E) : Convex ℝ (realPolar C) :=
  fun _ hy₁ _ hy₂ _ _ ha hb hab x hx => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (hy₁ x hx) ha, mul_le_mul_of_nonneg_left (hy₂ x hx) hb]

/-- The real polar of any set is closed. -/
theorem isClosed_realPolar (C : Set E) : IsClosed (realPolar C) := by
  have h : realPolar C = ⋂ x ∈ C, {y : E | ⟪x, y⟫_ℝ ≤ 1} := Set.ext fun _ => by simp [realPolar]
  exact h ▸ isClosed_biInter fun _ _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Real polarity is inclusion-reversing. -/
theorem realPolar_antitone {C D : Set E} (h : C ⊆ D) : realPolar D ⊆ realPolar C :=
  fun _ hy x hx => hy x (h hx)

/-- Every set is contained in its double real polar. -/
theorem subset_realPolar_realPolar (C : Set E) : C ⊆ realPolar (realPolar C) :=
  fun x hx y hy => (real_inner_comm x y).trans_le (hy x hx)

/-- The real polar of a union is the intersection of the real polars. -/
@[simp, scoped grind =]
theorem realPolar_union (C D : Set E) : realPolar (C ∪ D) = realPolar C ∩ realPolar D :=
  Set.ext fun _ => ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun ⟨hC, hD⟩ x hx => hx.elim (hC x) (hD x)⟩

/-- Taking the convex hull does not change the real polar. -/
@[simp, scoped grind =]
theorem realPolar_convexHull (C : Set E) : realPolar (convexHull ℝ C) = realPolar C :=
  Subset.antisymm (realPolar_antitone (subset_convexHull ℝ C)) fun y hy x hx => by
    have hsub : C ⊆ {z : E | innerSL ℝ y z ≤ 1} := fun z hz => by
      simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm y z] using hy z hz
    simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm y x] using
      convexHull_min hsub (convex_halfSpace_le (innerSL ℝ y).isLinear 1) hx

/-- **One-sided bipolar theorem**: a closed convex set containing `0` equals its double polar. -/
theorem realPolar_realPolar_eq [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) :
    realPolar (realPolar C) = C := by
  refine Subset.antisymm (fun x hx => ?_) (subset_realPolar_realPolar C)
  by_contra hxC
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hxC
  have hu : 0 < u := by simpa only [map_zero] using hfu 0 h0
  let y : E := u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f
  have hfeq (a : E) : ⟪a, y⟫_ℝ = u⁻¹ * f a := by
    rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hxy : ⟪x, y⟫_ℝ ≤ 1 := real_inner_comm x y ▸ hx y fun a ha => by
    rw [hfeq a, inv_mul_le_iff₀ hu, mul_one]
    exact (hfu a ha).le
  rw [hfeq x, inv_mul_le_iff₀ hu, mul_one] at hxy
  linarith

theorem IsConvexBody.realPolar_realPolar [CompleteSpace E] {C : Set E} (hC : IsConvexBody C) :
    realPolar (realPolar C) = C := realPolar_realPolar_eq hC.isClosed hC.convex hC.zero_mem

/-- The real polar of a convex body in finite dimensions is compact. -/
theorem IsConvexBody.isCompact_realPolar [FiniteDimensional ℝ E] {C : Set E}
    (hC : IsConvexBody C) : IsCompact (realPolar C) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hC.zero_mem_interior)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_realPolar C)
    (isBounded_iff_forall_norm_le.mpr ⟨2 / r, fun y hy => ?_⟩)
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa only [norm_zero] using div_nonneg zero_le_two hr.le
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hxy := hy _ (hball (show ((r / 2) / ‖y‖) • y ∈ Metric.ball 0 r by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hyn.ne']
      linarith))
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hyn.ne'] at hxy
    rw [le_div_iff₀ hr]
    linarith

/-- The origin lies in the interior of the real polar of any bounded set. -/
theorem zero_mem_interior_realPolar_of_isBounded {C : Set E} (hbd : Bornology.IsBounded C) :
    (0 : E) ∈ interior (realPolar C) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
  have hM : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨(max R 1)⁻¹, inv_pos.mpr hM, fun y hy x hx => ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hmul := mul_le_mul ((hR x hx).trans (le_max_left R 1)) hy.le (norm_nonneg y) hM.le
  rw [mul_inv_cancel₀ hM.ne'] at hmul
  exact (le_abs_self _).trans ((abs_real_inner_le_norm x y).trans hmul)

/-- Polarity preserves convex bodies in finite dimensions. -/
theorem IsConvexBody.isConvexBody_realPolar [FiniteDimensional ℝ E] {C : Set E}
    (hC : IsConvexBody C) : IsConvexBody (realPolar C) :=
  ⟨hC.isCompact_realPolar, convex_realPolar C,
    zero_mem_interior_realPolar_of_isBounded hC.isBounded⟩

end Polar

section Minkowski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_proper_exposed_face_of_not_mem_intrinsicInterior
    {D : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) {p : E} (hp : p ∈ D)
    (hp_not_int : p ∉ intrinsicInterior ℝ D) :
    ∃ F : Set E, p ∈ F ∧ IsCompact F ∧ Convex ℝ F ∧ IsExtreme ℝ D F ∧
      Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ D) := by
  let p' : affineSpan ℝ D := ⟨p, subset_affineSpan ℝ D hp⟩
  have : Nonempty (affineSpan ℝ D) := ⟨p'⟩
  let W : Submodule ℝ E := (affineSpan ℝ D).direction
  let e : W ≃ᵃⁱ[ℝ] affineSpan ℝ D := (AffineIsometryEquiv.constVSub ℝ p').symm
  let Dw : Set W := e ⁻¹' ((↑) ⁻¹' D)
  have hDw_conv : Convex ℝ Dw := hD_conv.affine_preimage
    ((affineSpan ℝ D).subtype.comp e.toAffineEquiv.toAffineMap)
  have hDw_int_eq : interior Dw = e ⁻¹' interior ((↑) ⁻¹' D : Set (affineSpan ℝ D)) :=
    (e.toHomeomorph.preimage_interior _).symm
  have hDw_int_ne : (interior Dw).Nonempty := by
    obtain ⟨_, y, hy_int, rfl⟩ := Set.Nonempty.intrinsicInterior hD_conv ⟨p, hp⟩
    exact ⟨e.symm y, by rwa [hDw_int_eq, Set.mem_preimage, e.apply_symm_apply]⟩
  have h0_not_int : (0 : W) ∉ interior Dw := fun h0 => by
    rw [hDw_int_eq, Set.mem_preimage] at h0
    exact hp_not_int ⟨e 0, h0, by simp [e, p']⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hDw_conv.interior isOpen_interior h0_not_int
  have hf_le : ∀ w ∈ Dw, f w ≤ 0 := fun w hw => closure_minimal
    (fun u hu => show f u ≤ 0 by simpa only [map_zero] using (hf u hu).le)
    (isClosed_le f.continuous continuous_const) (by
      rw [hDw_conv.closure_interior_eq_closure_of_nonempty_interior hDw_int_ne,
        ((hD_comp.isClosed.preimage continuous_subtypeVal).preimage e.continuous).closure_eq]
      exact hw)
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq W (-f)
  let F : Set E := g.toExposed D
  have hF_exp : IsExposed ℝ D F := ContinuousLinearMap.toExposed.isExposed
  have hpF : p ∈ F := ⟨hp, fun y hy => by
    have hyW : p - y ∈ W := by
      simpa only [W, direction_affineSpan, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hp hy
    have hdiff : g (y - p) ≤ 0 := by
      rw [← neg_sub p y, map_neg, hg ⟨p - y, hyW⟩]
      change -(-f ⟨p - y, hyW⟩) ≤ 0
      rw [neg_neg]
      exact hf_le ⟨p - y, hyW⟩ (by simp [Dw, e, p', hy])
    linarith [map_sub g y p]⟩
  have hFeq : F = D ∩ {z : E | g p ≤ g z} := Set.ext fun z =>
    ⟨fun hz => ⟨hz.1, hz.2 p hp⟩, fun ⟨hzD, hgz⟩ => ⟨hzD, fun y hy => (hpF.2 y hy).trans hgz⟩⟩
  refine ⟨F, hpF, hF_exp.isCompact hD_comp,
    hFeq ▸ hD_conv.inter (convex_halfSpace_ge g.isLinear (g p)), hF_exp.isExtreme,
    Submodule.finrank_strictMono (lt_of_le_of_ne (vectorSpan_mono ℝ hF_exp.subset) fun heq => ?_)⟩
  have hker : vectorSpan ℝ F ≤ LinearMap.ker g.toLinearMap := vectorSpan_def ℝ F ▸
    Submodule.span_le.mpr fun _ ⟨a, ha, b, hb, h⟩ => by
      change g _ = 0
      rw [← h]
      change g (a - b) = 0
      rw [map_sub]
      linarith [ha.2 b hb.1, hb.2 a ha.1]
  obtain ⟨w₁, hw₁⟩ := hDw_int_ne
  have hg0 : g (w₁ : E) = 0 := hker (heq ▸ (direction_affineSpan ℝ D ▸ w₁.property))
  have hgw₁ : g (w₁ : E) = -f w₁ := hg w₁
  linarith [show f w₁ < 0 by simpa only [map_zero] using hf w₁ hw₁]

/-- **Minkowski's theorem** in finite dimensions: every compact convex set in a finite-dimensional
real normed space is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq_self {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) :
    convexHull ℝ (C.extremePoints ℝ) = C := by
  refine Subset.antisymm (convexHull_min extremePoints_subset hC_conv) ?_
  suffices h : ∀ n : ℕ, ∀ D : Set E, IsCompact D → Convex ℝ D →
      Module.finrank ℝ (vectorSpan ℝ D) = n → D ⊆ convexHull ℝ (D.extremePoints ℝ) from
    h _ C hC_comp hC_conv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hD_comp hD_conv hdim x hx
    by_cases hx_int : x ∈ intrinsicInterior ℝ D
    · let S : Set E := convexHull ℝ (D.extremePoints ℝ)
      have hS_cl : closure S = D := closure_convexHull_extremePoints hD_comp hD_conv
      obtain ⟨y, hy_int⟩ := ((hD_comp.extremePoints_nonempty ⟨x, hx⟩).mono
        (subset_convexHull ℝ _)).intrinsicInterior (convex_convexHull ℝ _)
      obtain ⟨ε, hε, hzD⟩ := exists_pos_smul_sub_add_mem_of_mem_intrinsicInterior hx_int
        (hS_cl ▸ subset_closure (intrinsicInterior_subset hy_int))
      have hpos : (0 : ℝ) < 1 + ε := by linarith
      have h1 : ε / (1 + ε) + 1 / (1 + ε) = 1 := by
        field_simp [hpos.ne']
        ring
      have hS_conv : Convex ℝ S := convex_convexHull ℝ _
      refine intrinsicInterior_subset
        (hS_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hy_int (by rwa [intrinsicClosure_eq_closure, hS_cl])
          ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, h1, ?_⟩)
      rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul,
        show 1 / (1 + ε) * ε = ε / (1 + ε) by field_simp [hpos.ne']]
      calc _ = (ε / (1 + ε) + 1 / (1 + ε)) • x := by module
        _ = x := by rw [h1, one_smul]
    · obtain ⟨F, hpF, hF_comp, hF_conv, hF_ext, hF_dim⟩ :=
        exists_proper_exposed_face_of_not_mem_intrinsicInterior hD_comp hD_conv hx hx_int
      exact convexHull_mono hF_ext.extremePoints_subset_extremePoints
        (ih _ (hdim ▸ hF_dim) F hF_comp hF_conv rfl hpF)

end Minkowski

section BoundaryWitnesses

/-- Self-polar witness: `[-1, 1]° = [-1, 1]`. -/
private example : realPolar (Set.Icc (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := by
  ext y
  rw [mem_realPolar]
  refine ⟨fun hy => ?_, fun ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩ => by
      simpa only [RCLike.inner_apply, conj_trivial] using (by nlinarith : y * x ≤ 1)⟩
  have h1 : (-1 : ℝ) * y ≤ 1 := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hy (-1) ⟨le_rfl, by norm_num⟩
  have h2 : (1 : ℝ) * y ≤ 1 := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hy 1 ⟨by norm_num, le_rfl⟩
  exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness: `[-1, 1]` is a convex body in `ℝ`. -/
private example : IsConvexBody (Set.Icc (-1 : ℝ) 1) :=
  ⟨isCompact_Icc, convex_Icc (-1) 1,
    interior_Icc (a := (-1 : ℝ)) (b := 1) ▸ ⟨by norm_num, by norm_num⟩⟩

end BoundaryWitnesses

end Cslib.ForMathlib.ConicExtension
