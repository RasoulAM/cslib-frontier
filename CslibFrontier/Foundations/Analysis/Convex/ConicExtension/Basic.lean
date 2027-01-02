/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/ConicExtension/Basic.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.ConicExtension.Polar
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import CslibFrontier.Foundations.Analysis.Convex.CompactConvexHull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conic lifts of convex bodies and polytopes, cone factorizations, and conic Yannakakis

Formalization of Sections 2 and 3 of [GouveiaParriloThomas2013] (`arXiv:1111.3164v2`):
`K`-lifts `C = π(K ∩ L)` via cone factorizations of slack operators and slack matrices.

## Main definitions

* `Cslib.ForMathlib.ConicExtension.SlackOperator`, `slackOperator`, `fullSlackOperator`: slack
  operators on `ext(C) × ext(C°)` and `C × C°`.
* `Cslib.ForMathlib.ConicExtension.KFactorization`, `HasKFactorization`: `K`-factorizations
  through a proper cone `K` and its inner dual `K*`.
* `Cslib.ForMathlib.ConicExtension.ConicLift`, `ConicLift.IsProper`, `HasConicLift`,
  `HasProperConicLift`, `IsConeFace`, `IsNiceCone`, `minimalConeFace`, `prodProperCone`: conic
  lifts, proper lifts, cone faces, nice cones, and product cones.

## Main results

* [GouveiaParriloThomas2013, Theorem 2.4, Remark 2.3, Corollary 2.6, pp. 4-5]:
  `exists_kFactorization_fullSlackOperator_of_properConicLift`,
  `exists_kFactorization_of_properConicLift`, `exists_conicLift_of_kFactorization`,
  `hasKFactorization_of_isNiceCone`, `hasConicLift_iff_hasKFactorization_of_isNiceCone`.
* [GouveiaParriloThomas2013, Propositions 2.8-2.9, pp. 6-7]: `ConicLift.mapLinear`,
  `exists_conicLift_realPolar_of_properConicLift`, `exists_conicLift_realPolar_of_isNiceCone`,
  `ConicLift.exposedFace`, `ConicLift.prod`, `ConicLift.add`,
  `exists_conicLift_convexHull_union`, `exists_conicLift_projective`,
  `exists_conicLift_affineMap`.
* [GouveiaParriloThomas2013, Theorem 3.3, p. 9] (reusing `Cslib.ForMathlib.Matrix.slackMatrix`):
  `exists_kFactorization_slackMatrix_of_properConicLift`,
  `exists_conicLift_of_kFactorization_slackMatrix`,
  `hasConicLift_iff_hasKFactorization_slackMatrix_of_isNiceCone`,
  `hasConicLift_iff_hasKFactorization_slackMatrix_of_selfDual`.

## Attribution

Reuses `Cslib.ForMathlib.Matrix.slackMatrix` from
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation` (Samuel Schlesinger), polar and
Minkowski foundations from `CslibFrontier.Foundations.Analysis.Convex.ConicExtension.Polar`
(Samuel Schlesinger), and `Cslib.ForMathlib.isCompact_convexHull` from
`CslibFrontier.Foundations.Analysis.Convex.CompactConvexHull` (Brandon Weeks).

## References

* [GouveiaParriloThomas2013], Sections 2 and 3 (arXiv:1111.3164v2, pp. 3-9)
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1; [Yannakakis1991]
* `CslibFrontier.Foundations.Analysis.Convex.CompactConvexHull` (Brandon Weeks)
-/

public section

open Set Finset Matrix
open scoped InnerProductSpace Pointwise

namespace Cslib.ForMathlib.ConicExtension

/-! ### 1. Slack operators, cone factorizations, conic lifts, and nice cones -/

section SlackStructures
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A **slack operator** on `primal, dual ⊆ E` with pairing `1 - ⟪x, y⟫_ℝ ≥ 0`
[GouveiaParriloThomas2013, Section 2, p. 3]. -/
structure SlackOperator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Primal domain. -/
  primal : Set E
  /-- Dual domain. -/
  dual : Set E
  /-- Nonnegativity of `1 - ⟪x, y⟫_ℝ`. -/
  nonneg : ∀ x ∈ primal, ∀ y ∈ dual, ⟪x, y⟫_ℝ ≤ 1
/-- Evaluation `(x, y) ↦ 1 - ⟪x, y⟫_ℝ` of a slack operator. -/
def SlackOperator.eval (S : SlackOperator E) (x : S.primal) (y : S.dual) : ℝ :=
  1 - ⟪(x : E), (y : E)⟫_ℝ
@[simp, scoped grind =]
theorem SlackOperator.eval_apply (S : SlackOperator E) (x : S.primal) (y : S.dual) :
    S.eval x y = 1 - ⟪(x : E), (y : E)⟫_ℝ := by rfl
theorem SlackOperator.eval_nonneg (S : SlackOperator E) (x : S.primal) (y : S.dual) :
    0 ≤ S.eval x y := sub_nonneg.mpr (S.nonneg x.val x.property y.val y.property)
/-- Canonical **slack operator** `S_C` of `C ⊆ E` on `ext(C) × ext(C°)`
[GouveiaParriloThomas2013, Section 2, p. 3]. -/
def slackOperator (C : Set E) : SlackOperator E where
  primal := C.extremePoints ℝ
  dual := (realPolar C).extremePoints ℝ
  nonneg x hx _ hy := mem_realPolar.mp (extremePoints_subset hy) x (extremePoints_subset hx)
@[simp, scoped grind =]
theorem slackOperator_primal (C : Set E) : (slackOperator C).primal = C.extremePoints ℝ := by rfl
@[simp, scoped grind =]
theorem slackOperator_dual (C : Set E) :
    (slackOperator C).dual = (realPolar C).extremePoints ℝ := by rfl
/-- Full slack operator of `C ⊆ E` over `C × C°` [GouveiaParriloThomas2013, Remark 2.3, p. 4]. -/
def fullSlackOperator (C : Set E) : SlackOperator E where
  primal := C
  dual := realPolar C
  nonneg x hx _ hy := mem_realPolar.mp hy x hx
@[simp, scoped grind =]
theorem fullSlackOperator_primal (C : Set E) : (fullSlackOperator C).primal = C := by rfl
@[simp, scoped grind =]
theorem fullSlackOperator_dual (C : Set E) : (fullSlackOperator C).dual = realPolar C := by rfl
end SlackStructures

section ConeFactorizationAndLift
variable {ι κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
/-- A **`K`-factorization** of `S : ι → κ → ℝ` through `K : ProperCone ℝ V` and `K*`
[GouveiaParriloThomas2013, Definitions 2.2 (p. 4) and 3.2 (p. 9)]. -/
structure KFactorization (S : ι → κ → ℝ) (K : ProperCone ℝ V) where
  /-- Left factor map into `K`. -/
  left : ι → V
  /-- Right factor map into `K*`. -/
  right : κ → V
  /-- Left factors lie in `K`. -/
  left_mem : ∀ i, left i ∈ K
  /-- Right factors lie in `K*`. -/
  right_mem : ∀ j, right j ∈ ProperCone.innerDual (K : Set V)
  /-- Inner products recover `S`. -/
  inner_eq : ∀ i j, ⟪left i, right j⟫_ℝ = S i j
/-- `S : ι → κ → ℝ` admits a `K`-factorization. -/
def HasKFactorization (S : ι → κ → ℝ) (K : ProperCone ℝ V) : Prop := Nonempty (KFactorization S K)

/-- Characterization of `HasKFactorization` as nonemptiness of `KFactorization`. -/
@[scoped grind =]
theorem hasKFactorization_iff {S : ι → κ → ℝ} {K : ProperCone ℝ V} :
    HasKFactorization S K ↔ Nonempty (KFactorization S K) := Iff.rfl

/-- A concrete `KFactorization` witnesses `HasKFactorization`. -/
theorem KFactorization.hasKFactorization {S : ι → κ → ℝ} {K : ProperCone ℝ V}
    (F : KFactorization S K) : HasKFactorization S K := ⟨F⟩
theorem KFactorization.nonneg {S : ι → κ → ℝ} {K : ProperCone ℝ V} (F : KFactorization S K)
    (i : ι) (j : κ) : 0 ≤ S i j := F.inner_eq i j ▸ F.right_mem j (F.left_mem i)
/-- Swapping left and right factors converts a `K`-factorization into a `K*`-factorization. -/
def KFactorization.dual {S : ι → κ → ℝ} {K : ProperCone ℝ V} (F : KFactorization S K) :
    KFactorization (fun j i => S i j) (ProperCone.innerDual (K : Set V)) where
  left := F.right
  right := F.left
  left_mem := F.right_mem
  right_mem i := by
    rw [ProperCone.innerDual_innerDual]
    exact F.left_mem i
  inner_eq j i := (real_inner_comm (F.left i) (F.right j)).trans (F.inner_eq i j)
@[simp, scoped grind =]
theorem KFactorization.dual_left {S : ι → κ → ℝ} {K : ProperCone ℝ V} (F : KFactorization S K) :
    F.dual.left = F.right := by rfl
@[simp, scoped grind =]
theorem KFactorization.dual_right {S : ι → κ → ℝ} {K : ProperCone ℝ V} (F : KFactorization S K) :
    F.dual.right = F.left := by rfl
end ConeFactorizationAndLift

section ConicLiftsAndFaces
variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
/-- A **`K`-lift** of `C ⊆ E` into `K : ProperCone ℝ V`: `proj '' (K ∩ subspace) = C`
[GouveiaParriloThomas2013, Definition 2.1, p. 3]. -/
structure ConicLift (C : Set E) (K : ProperCone ℝ V) where
  /-- Affine subspace `L ⊆ V` slicing `K`. -/
  subspace : AffineSubspace ℝ V
  /-- Linear projection `π : V →ₗ[ℝ] E`. -/
  proj : V →ₗ[ℝ] E
  /-- `K ∩ L` projects onto `C`. -/
  image_eq : proj '' ((K : Set V) ∩ (subspace : Set V)) = C
/-- A conic lift is **proper** if its affine subspace meets `interior K`
[GouveiaParriloThomas2013, Definition 2.1, p. 3]. -/
def ConicLift.IsProper {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) : Prop :=
  (interior (K : Set V) ∩ (L.subspace : Set V)).Nonempty

/-- A conic lift is proper iff `interior K` meets its affine subspace. -/
@[scoped grind =]
theorem ConicLift.isProper_iff {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) :
    L.IsProper ↔ (interior (K : Set V) ∩ (L.subspace : Set V)).Nonempty :=
  Iff.rfl

/-- `C ⊆ E` admits a `K`-lift. -/
def HasConicLift (C : Set E) (K : ProperCone ℝ V) : Prop := Nonempty (ConicLift C K)

/-- Characterization of `HasConicLift` as nonemptiness of `ConicLift`. -/
@[scoped grind =]
theorem hasConicLift_iff {C : Set E} {K : ProperCone ℝ V} :
    HasConicLift C K ↔ Nonempty (ConicLift C K) :=
  Iff.rfl

/-- A concrete `ConicLift` witnesses `HasConicLift`. -/
theorem ConicLift.hasConicLift {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) :
    HasConicLift C K :=
  ⟨L⟩

/-- `C ⊆ E` admits a proper `K`-lift. -/
def HasProperConicLift (C : Set E) (K : ProperCone ℝ V) : Prop := ∃ L : ConicLift C K, L.IsProper

/-- Characterization of `HasProperConicLift` as existence of a proper `ConicLift`. -/
@[scoped grind =]
theorem hasProperConicLift_iff {C : Set E} {K : ProperCone ℝ V} :
    HasProperConicLift C K ↔ ∃ L : ConicLift C K, L.IsProper :=
  Iff.rfl

/-- A proper `ConicLift` witnesses `HasProperConicLift`. -/
theorem ConicLift.IsProper.hasProperConicLift {C : Set E} {K : ProperCone ℝ V} {L : ConicLift C K}
    (h : L.IsProper) : HasProperConicLift C K :=
  ⟨L, h⟩

/-- Any proper conic lift is in particular a conic lift. -/
theorem HasProperConicLift.hasConicLift {C : Set E} {K : ProperCone ℝ V}
    (h : HasProperConicLift C K) : HasConicLift C K := ⟨h.choose⟩
theorem ConicLift.proj_mem {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) {w : V}
    (hwK : w ∈ K) (hwL : w ∈ L.subspace) : L.proj w ∈ C :=
  (Set.ext_iff.mp L.image_eq (L.proj w)).mp ⟨w, ⟨hwK, hwL⟩, rfl⟩
theorem ConicLift.exists_preimage {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) {x : E}
    (hx : x ∈ C) : ∃ w : V, w ∈ K ∧ w ∈ L.subspace ∧ L.proj w = x :=
  let ⟨w, ⟨hwK, hwL⟩, hwx⟩ := (Set.ext_iff.mp L.image_eq x).mpr hx
  ⟨w, hwK, hwL, hwx⟩

/-- In a `Subsingleton` space, every set admits a `K`-lift into any proper cone `K`. -/
private theorem hasConicLift_of_subsingleton [Subsingleton E] (C : Set E) (K : ProperCone ℝ V) :
    HasConicLift C K := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨⟨⊥, 0, by simp⟩⟩
  · refine ⟨⟨AffineSubspace.mk' (0 : V) ⊥, 0, Subset.antisymm ?_ fun _ _ =>
      ⟨0, ⟨K.zero_mem, AffineSubspace.self_mem_mk' 0 ⊥⟩, Subsingleton.elim _ _⟩⟩⟩
    rintro _ ⟨_, _, rfl⟩
    simp only [LinearMap.zero_apply]
    rwa [Subsingleton.elim (0 : E) x₀]

/-- Any cone embedding `ι` with linear retraction `ρ` lifts any `K'`-lift to a `K`-lift. -/
def ConicLift.mapRetract {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {C : Set E} {K' : ProperCone ℝ W} {K : ProperCone ℝ V}
    (ι : W →ₗ[ℝ] V) (ρ : V →ₗ[ℝ] W) (hρι : ∀ w, ρ (ι w) = w)
    (hK : ∀ w, w ∈ K' ↔ ι w ∈ K) (L : ConicLift C K') : ConicLift C K where
  subspace := L.subspace.map ι.toAffineMap
  proj := L.proj.comp ρ
  image_eq := by
    refine Eq.trans ?_ L.image_eq
    ext x
    exact ⟨fun ⟨_, ⟨hvK, w, hwL, hv⟩, h⟩ => ⟨w, ⟨(hK w).mpr (hv ▸ hvK), hwL⟩, by
        simpa only [LinearMap.comp_apply, ← hv, LinearMap.coe_toAffineMap, hρι] using h⟩,
      fun ⟨w, ⟨hwK', hwL⟩, h⟩ => ⟨ι w, ⟨(hK w).mp hwK', w, hwL, rfl⟩, by
        simpa only [LinearMap.comp_apply, hρι] using h⟩⟩

/-- A **cone face** `F` of `K` is a proper subcone that is an extreme subset of `K`. -/
def IsConeFace (K F : ProperCone ℝ V) : Prop := IsExtreme ℝ (K : Set V) (F : Set V)

/-- `F` is a cone face of `K` iff `F` is an extreme subset of `K`. -/
@[scoped grind =]
theorem isConeFace_iff {K F : ProperCone ℝ V} :
    IsConeFace K F ↔ IsExtreme ℝ (K : Set V) (F : Set V) :=
  Iff.rfl

omit [TopologicalSpace V] in
private theorem pointedCone_span_subset_diff (P : PointedCone ℝ V) :
    (Submodule.span ℝ (P : Set V) : Set V) ⊆ {v : V | ∃ a ∈ P, ∃ b ∈ P, v = a - b} := by
  let S : Submodule ℝ V :=
    { carrier := {v : V | ∃ a ∈ P, ∃ b ∈ P, v = a - b}
      add_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ + a₂, P.add_mem ha₁ ha₂, b₁ + b₂, P.add_mem hb₁ hb₂, by rw [h₁, h₂, add_sub_add_comm]⟩
      zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, (sub_self 0).symm⟩
      smul_mem' := fun c _ ⟨a, ha, b, hb, h⟩ => (le_or_gt 0 c).elim
        (fun hc => ⟨c • a, P.smul_mem hc ha, c • b, P.smul_mem hc hb, h ▸ smul_sub c a b⟩)
        (fun hc => ⟨(-c) • b, P.smul_mem (by linarith) hb, (-c) • a, P.smul_mem (by linarith) ha,
          by rw [h, neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, smul_sub]⟩) }
  exact Submodule.span_le.mpr
    (show (P : Set V) ⊆ S from fun x hx => ⟨x, hx, 0, P.zero_mem, (sub_zero x).symm⟩)

private theorem extreme_pointedCone_eq_inter_span {K : ProperCone ℝ V} {P : PointedCone ℝ V}
    (hP : IsExtreme ℝ (K : Set V) (P : Set V)) :
    (P : Set V) = (K : Set V) ∩ (Submodule.span ℝ (P : Set V) : Set V) := by
  refine Subset.antisymm (fun x hx => ⟨hP.subset hx, Submodule.subset_span hx⟩) ?_
  rintro y ⟨hyK, hySpan⟩
  obtain ⟨a, haP, b, hbP, rfl⟩ := pointedCone_span_subset_diff P hySpan
  exact hP.left_mem_of_mem_openSegment hyK (hP.subset hbP)
    (P.smul_mem (r := (1 / 2 : ℝ)) (by norm_num) haP)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩

theorem IsConeFace.eq_inter_span {K F : ProperCone ℝ V} (hF : IsConeFace K F) :
    (F : Set V) = (K : Set V) ∩ (Submodule.span ℝ (F : Set V) : Set V) :=
  extreme_pointedCone_eq_inter_span (P := F.toPointedCone) hF

end ConicLiftsAndFaces

section NiceCones
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A proper cone `K` is **nice** if `K* + (span F)^⊥` is closed for every face `F` of `K`
[GouveiaParriloThomas2013, Definition 2.5, p. 5]. -/
def IsNiceCone [CompleteSpace V] (K : ProperCone ℝ V) : Prop :=
  ∀ F : ProperCone ℝ V, IsConeFace K F →
    IsClosed ((ProperCone.innerDual (K : Set V) : Set V) +
      ((Submodule.span ℝ (F : Set V))ᗮ : Set V))

/-- `K` is a nice cone iff `K* + (span F)^⊥` is closed for every cone face `F` of `K`. -/
@[scoped grind =]
theorem isNiceCone_iff [CompleteSpace V] {K : ProperCone ℝ V} :
    IsNiceCone K ↔ ∀ F : ProperCone ℝ V, IsConeFace K F →
      IsClosed ((ProperCone.innerDual (K : Set V) : Set V) +
        ((Submodule.span ℝ (F : Set V))ᗮ : Set V)) :=
  Iff.rfl

/-- Pataki's characterization [GouveiaParriloThomas2013, proof of Corollary 2.6, p. 5]:
`K` is nice iff `F* = K* + (span F)^⊥` for every face `F` of `K`. -/
theorem isNiceCone_iff_dual_face_eq [FiniteDimensional ℝ V] {K : ProperCone ℝ V} :
    IsNiceCone K ↔ ∀ F : ProperCone ℝ V, IsConeFace K F →
      (ProperCone.innerDual (F : Set V) : Set V) =
        (ProperCone.innerDual (K : Set V) : Set V) +
          ((Submodule.span ℝ (F : Set V))ᗮ : Set V) := by
  refine ⟨fun hnice F hF => ?_, fun heq F hF =>
    heq F hF ▸ (ProperCone.innerDual (F : Set V)).isClosed⟩
  let S : ProperCone ℝ V := ⟨
    { carrier := (ProperCone.innerDual (K : Set V) : Set V) +
        ((Submodule.span ℝ (F : Set V))ᗮ : Set V)
      add_mem' := fun ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩ =>
        ⟨u₁ + u₂, (ProperCone.innerDual _).add_mem hu₁ hu₂,
          v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, by rw [← h₁, ← h₂, add_add_add_comm]⟩
      zero_mem' := ⟨0, (ProperCone.innerDual _).zero_mem, 0, Submodule.zero_mem _, add_zero 0⟩
      smul_mem' := fun ⟨c, hc⟩ _ ⟨u, hu, v, hv, h⟩ =>
        ⟨c • u, (ProperCone.innerDual _).smul_mem hu hc,
          c • v, Submodule.smul_mem _ c hv, by simp only [← h, Nonneg.mk_smul, smul_add]⟩ },
    hnice F hF⟩
  have hSdual : ProperCone.innerDual (S : Set V) = F := by
    ext x
    rw [ProperCone.mem_innerDual, ← SetLike.mem_coe, hF.eq_inter_span]
    refine ⟨fun hx => ⟨ProperCone.innerDual_innerDual K ▸
      (fun u hu => hx ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩ :
        x ∈ ProperCone.innerDual _), ?_⟩, fun ⟨hxK, hxSpan⟩ _ ⟨u, hu, v, hv, h⟩ => ?_⟩
    · have hxO : x ∈ ((Submodule.span ℝ (F : Set V))ᗮ)ᗮ :=
        (Submodule.mem_orthogonal _ _).mpr fun v hv => by
          have h1 : 0 ≤ ⟪v, x⟫_ℝ := hx ⟨0, (ProperCone.innerDual _).zero_mem, v, hv, zero_add v⟩
          have h2 : 0 ≤ ⟪-v, x⟫_ℝ :=
            hx ⟨0, (ProperCone.innerDual _).zero_mem, -v, Submodule.neg_mem _ hv, zero_add (-v)⟩
          rw [inner_neg_left] at h2
          linarith
      rwa [Submodule.orthogonal_orthogonal] at hxO
    · rw [← h, inner_add_left, real_inner_comm x u, real_inner_comm x v]
      linarith [(ProperCone.mem_innerDual.mp hu) hxK,
        (Submodule.mem_orthogonal _ _).mp hv x hxSpan]
  exact congrArg SetLike.coe (hSdual ▸ ProperCone.innerDual_innerDual S)

end NiceCones

/-! ### 2. Conic Hahn-Banach separation, minimal faces, and affine-graph lifts -/

section Separation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Cone separation via geometric Hahn-Banach: if a nonempty convex set `B` is disjoint from
`interior K`, there is `u ∈ K*` strictly positive on `w₀ ∈ interior K` and nonpositive on `B`. -/
theorem exists_dual_sep_of_disjoint_interior {K : ProperCone ℝ V} {B : Set V} {w₀ : V}
    (hw₀_int : w₀ ∈ interior (K : Set V)) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (hdisj : Disjoint (interior (K : Set V)) B) :
    ∃ u : V, u ∈ ProperCone.innerDual (K : Set V) ∧ 0 < ⟪w₀, u⟫_ℝ ∧ ∀ b ∈ B, ⟪b, u⟫_ℝ ≤ 0 := by
  obtain ⟨f, α, hf_ne, hK_le, hB_ge⟩ :=
    geometric_hahn_banach_of_nonempty_interior K.convex hB_conv hdisj ⟨w₀, hw₀_int⟩ hB_ne
  let u : V := -(InnerProductSpace.toDual ℝ V).symm f
  have hu_eq (w : V) : ⟪w, u⟫_ℝ = -f w := by
    rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hu_ne : u ≠ 0 := fun h0 => hf_ne (ContinuousLinearMap.ext fun w => by
    have hw := hu_eq w
    rw [h0, inner_zero_right] at hw
    change f w = 0
    linarith)
  have hα_nn : 0 ≤ α := by simpa only [map_zero] using hK_le 0 K.zero_mem
  have huK : u ∈ ProperCone.innerDual (K : Set V) := ProperCone.mem_innerDual.mpr fun w hw => by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < f w := by linarith [hu_eq w]
    have hscale := hK_le (((α + 1) / f w) • w) (K.smul_mem hw (by positivity))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hscale
    linarith
  obtain ⟨t, ht, hw'K⟩ := exists_pos_smul_add_mem_of_mem_interior hw₀_int (-u)
  have hu_w₀ : 0 < ⟪w₀, u⟫_ℝ := by
    have hnn : 0 ≤ ⟪w₀ + t • (-u), u⟫_ℝ := (ProperCone.mem_innerDual.mp huK) hw'K
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq] at hnn
    linarith [mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))]
  exact ⟨u, huK, hu_w₀, fun b hb => by linarith [hu_eq b, hB_ge b hb]⟩

private theorem exists_dual_of_sep_ge {K : ProperCone ℝ V} {L : AffineSubspace ℝ V}
    {w₀ w_opt v₀ d u : V} {β : ℝ} (hw₀L : w₀ ∈ L) (hwoptK : w_opt ∈ K) (hwoptL : w_opt ∈ L)
    (hv₀_dir : v₀ ∈ L.direction) (hv₀_d : ⟪v₀, d⟫_ℝ = 1) (hatt : ⟪w_opt, d⟫_ℝ = β)
    (huK : u ∈ ProperCone.innerDual (K : Set V)) (hu_w₀ : 0 < ⟪w₀, u⟫_ℝ)
    (huB : ∀ w ∈ L, β ≤ ⟪w, d⟫_ℝ → ⟪w, u⟫_ℝ ≤ 0) :
    ∃ z : V, z ∈ L.directionᗮ ∧ z - d ∈ ProperCone.innerDual (K : Set V) ∧ ⟪w₀, z⟫_ℝ = β := by
  have hL_add {w v : V} (hw : w ∈ L) (hv : v ∈ L.direction) : w + v ∈ L := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction hv hw
  have hu_opt : ⟪w_opt, u⟫_ℝ = 0 :=
    le_antisymm (huB w_opt hwoptL hatt.ge) ((ProperCone.mem_innerDual.mp huK) hwoptK)
  have hvu (v : V) (hv : v ∈ L.direction) : ⟪v, u⟫_ℝ = ⟪v, d⟫_ℝ * ⟪v₀, u⟫_ℝ := by
    let v' : V := v - ⟪v, d⟫_ℝ • v₀
    have hv'_d : ⟪v', d⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hv₀_d, mul_one, sub_self]
    have hle (s : ℝ) : ⟪w_opt + s • v', u⟫_ℝ ≤ 0 := huB _
      (hL_add hwoptL (L.direction.smul_mem s
        (L.direction.sub_mem hv (L.direction.smul_mem _ hv₀_dir))))
      (by rw [inner_add_left, real_inner_smul_left, hatt, hv'_d, mul_zero, add_zero])
    have hv'u : ⟪v', u⟫_ℝ = 0 := by
      linarith [show ⟪w_opt, u⟫_ℝ + 1 * ⟪v', u⟫_ℝ ≤ 0 by
          simpa only [inner_add_left, real_inner_smul_left] using hle 1,
        show ⟪w_opt, u⟫_ℝ + (-1) * ⟪v', u⟫_ℝ ≤ 0 by
          simpa only [inner_add_left, real_inner_smul_left] using hle (-1)]
    rw [inner_sub_left, real_inner_smul_left] at hv'u
    linarith
  have hv₀_lt : ⟪v₀, u⟫_ℝ < 0 := lt_of_le_of_ne (by
      have h1 := huB (w_opt + v₀) (hL_add hwoptL hv₀_dir) (by
        rw [inner_add_left]
        linarith)
      rw [inner_add_left] at h1
      linarith)
    fun heq => by
      have h0 := hvu (w_opt - w₀)
        (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hwoptL hw₀L)
      rw [inner_sub_left, hu_opt, heq, mul_zero] at h0
      linarith
  have hlam : 0 < -⟪v₀, u⟫_ℝ := neg_pos.mpr hv₀_lt
  let z : V := d + (-⟪v₀, u⟫_ℝ)⁻¹ • u
  have hz_orth : z ∈ L.directionᗮ := (Submodule.mem_orthogonal _ _).mpr fun v hv => by
    rw [inner_add_right, real_inner_smul_right, hvu v hv, inv_neg, neg_mul, mul_comm (⟪v, d⟫_ℝ),
      ← mul_assoc, inv_mul_cancel₀ hv₀_lt.ne, one_mul, add_neg_cancel]
  refine ⟨z, hz_orth, (add_sub_cancel_left d _).symm ▸
    (ProperCone.innerDual _).smul_mem huK (inv_nonneg.mpr hlam.le), ?_⟩
  have h0 : ⟪w_opt - w₀, z⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hz_orth (w_opt - w₀)
    (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hwoptL hw₀L)
  rw [inner_sub_left] at h0
  linarith [show ⟪w_opt, z⟫_ℝ = β by
    simp only [z, inner_add_right, real_inner_smul_right, hatt, hu_opt, mul_zero, add_zero]]

/-- **Conic separation lemma (Slater strong duality)**: if `K` is a proper cone, `L` meets
`interior K` at `w₀`, and `⟪w, d⟫ ≤ β` holds on `K ∩ L` with attainment at `w_opt ∈ K ∩ L`,
then there exists `z ∈ L.directionᗮ` with `z - d ∈ K*` and `⟪w₀, z⟫ = β`. -/
theorem exists_dual_eq_max_of_mem_interior {K : ProperCone ℝ V} {L : AffineSubspace ℝ V}
    {w₀ w_opt d : V} {β : ℝ} (hw₀_int : w₀ ∈ interior (K : Set V)) (hw₀L : w₀ ∈ L)
    (hwoptK : w_opt ∈ K) (hwoptL : w_opt ∈ L) (hmax : ∀ w ∈ (K : Set V) ∩ (L : Set V), ⟪w, d⟫_ℝ ≤ β)
    (hatt : ⟪w_opt, d⟫_ℝ = β) :
    ∃ z : V, z ∈ L.directionᗮ ∧ z - d ∈ ProperCone.innerDual (K : Set V) ∧ ⟪w₀, z⟫_ℝ = β := by
  by_cases hconst : d ∈ L.directionᗮ
  · refine ⟨d, hconst, (sub_self d).symm ▸ (ProperCone.innerDual _).zero_mem, ?_⟩
    have hdiff : ⟪w_opt - w₀, d⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hconst (w_opt - w₀)
      (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hwoptL hw₀L)
    rw [inner_sub_left] at hdiff
    linarith
  · obtain ⟨v', hv'_dir, hv'_d⟩ : ∃ v' ∈ L.direction, ⟪v', d⟫_ℝ ≠ 0 := by
      by_contra h
      push Not at h
      exact hconst ((Submodule.mem_orthogonal _ _).mpr h)
    let v₀ : V := (⟪v', d⟫_ℝ)⁻¹ • v'
    have hv₀_d : ⟪v₀, d⟫_ℝ = 1 := by rw [real_inner_smul_left, inv_mul_cancel₀ hv'_d]
    have hdisj : Disjoint (interior (K : Set V)) ((L : Set V) ∩ {w : V | β ≤ innerSL ℝ d w}) :=
      Set.disjoint_left.mpr fun w hwK ⟨hwL, hwd⟩ => by
        obtain ⟨t, ht, hwtK⟩ := exists_pos_smul_add_mem_of_mem_interior hwK v₀
        have hwtL : w + t • v₀ ∈ L := by
          rw [add_comm, ← vadd_eq_add]
          exact AffineSubspace.vadd_mem_of_mem_direction
            (L.direction.smul_mem t (L.direction.smul_mem _ hv'_dir)) hwL
        have hle := hmax (w + t • v₀) ⟨hwtK, hwtL⟩
        have hwd' : β ≤ ⟪w, d⟫_ℝ := real_inner_comm w d ▸ (hwd : β ≤ ⟪d, w⟫_ℝ)
        rw [inner_add_left, real_inner_smul_left, hv₀_d, mul_one] at hle
        linarith
    obtain ⟨u, huK, hu_w₀, huB⟩ := exists_dual_sep_of_disjoint_interior hw₀_int
      (L.convex.inter (convex_halfSpace_ge (innerSL ℝ d).isLinear β))
      ⟨w_opt, hwoptL, show β ≤ ⟪d, w_opt⟫_ℝ by rw [real_inner_comm, hatt]⟩ hdisj
    exact exists_dual_of_sep_ge hw₀L hwoptK hwoptL (L.direction.smul_mem _ hv'_dir) hv₀_d hatt
      huK hu_w₀ fun w hwL hwd => huB w ⟨hwL, (real_inner_comm d w ▸ hwd : β ≤ ⟪d, w⟫_ℝ)⟩

end Separation

section FiniteDimFaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Dual certificate attaining the maximum of any linear functional `φ : F →ₗ[ℝ] ℝ` on a properly
lifted set `C ⊆ F`. -/
private theorem exists_dual_linear_max {F : Type*} [AddCommGroup F] [Module ℝ F]
    {C : Set F} {K : ProperCone ℝ V} (L : ConicLift C K) {w₀ : V}
    (hw₀_int : w₀ ∈ interior (K : Set V)) (hw₀L : w₀ ∈ L.subspace)
    (φ : F →ₗ[ℝ] ℝ) {x_opt : F} (hx_opt : x_opt ∈ C) (hmax : ∀ x ∈ C, φ x ≤ φ x_opt) :
    ∃ z d : V, (∀ w : V, ⟪w, d⟫_ℝ = φ (L.proj w)) ∧ z ∈ L.subspace.directionᗮ ∧
      z - d ∈ ProperCone.innerDual (K : Set V) ∧ ⟪w₀, z⟫_ℝ = φ x_opt := by
  let d : V := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (φ.comp L.proj))
  have hd (w : V) : ⟪w, d⟫_ℝ = φ (L.proj w) :=
    real_inner_comm d w ▸ InnerProductSpace.toDual_symm_apply
  obtain ⟨w_opt, hwoptK, hwoptL, hwoptπ⟩ := L.exists_preimage hx_opt
  obtain ⟨z, hz_orth, hz_dual, hzw₀⟩ := exists_dual_eq_max_of_mem_interior hw₀_int hw₀L hwoptK
    hwoptL (fun w hw => hd w ▸ hmax _ (L.proj_mem hw.1 hw.2)) (by rw [hd, hwoptπ])
  exact ⟨z, d, hd, hz_orth, hz_dual, hzw₀⟩

/-- A properly lifted compact nontrivial set `C ⊆ F` admits a constant-`1` dual certificate
`z₁ ∈ L.subspace.directionᗮ ∩ K*` with `⟪w₀, z₁⟫ = 1`. -/
private theorem exists_dual_const_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set F} {K : ProperCone ℝ V} (L : ConicLift C K) {w₀ : V}
    (hw₀_int : w₀ ∈ interior (K : Set V)) (hw₀L : w₀ ∈ L.subspace)
    (hC_comp : IsCompact C) (hC_nt : C.Nontrivial) :
    ∃ z₁ : V, z₁ ∈ L.subspace.directionᗮ ∧ z₁ ∈ ProperCone.innerDual (K : Set V) ∧
      ⟪w₀, z₁⟫_ℝ = 1 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hC_nt
  obtain ⟨f, hlt⟩ := geometric_hahn_banach_point_point hne
  obtain ⟨x_hi, hx_hi, hmax⟩ := hC_comp.exists_isMaxOn ⟨x₁, hx₁⟩ f.continuous.continuousOn
  obtain ⟨x_lo, hx_lo, hmin⟩ := hC_comp.exists_isMinOn ⟨x₁, hx₁⟩ f.continuous.continuousOn
  obtain ⟨z_hi, d_hi, hd_hi, hz_hi_orth, hz_hi_dual, hzw_hi⟩ :=
    exists_dual_linear_max L hw₀_int hw₀L f.toLinearMap hx_hi (fun _ h => hmax h)
  obtain ⟨z_lo, d_lo, hd_lo, hz_lo_orth, hz_lo_dual, hzw_lo⟩ :=
    exists_dual_linear_max L hw₀_int hw₀L (-f.toLinearMap) hx_lo (fun _ h => neg_le_neg (hmin h))
  have hd_sum : d_hi + d_lo = 0 := ext_inner_left ℝ fun w => by
    rw [inner_add_right, inner_zero_right, hd_hi, hd_lo, LinearMap.neg_apply, add_neg_cancel]
  have hsum_pos : 0 < ⟪w₀, z_hi + z_lo⟫_ℝ := by
    rw [inner_add_right, hzw_hi, hzw_lo, LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
    linarith [show f x_lo ≤ f x₁ from hmin hx₁, show f x₂ ≤ f x_hi from hmax hx₂]
  have heq : z_hi + z_lo = (z_hi - d_hi) + (z_lo - d_lo) := by
    rw [← sub_zero (z_hi + z_lo), ← hd_sum]
    abel
  exact ⟨(⟪w₀, z_hi + z_lo⟫_ℝ)⁻¹ • (z_hi + z_lo),
    L.subspace.directionᗮ.smul_mem _ (L.subspace.directionᗮ.add_mem hz_hi_orth hz_lo_orth),
    (ProperCone.innerDual _).smul_mem
      (heq ▸ (ProperCone.innerDual _).add_mem hz_hi_dual hz_lo_dual) (inv_nonneg.mpr hsum_pos.le),
    by rw [real_inner_smul_right, inv_mul_cancel₀ hsum_pos.ne']⟩

/-- Unified forward factorization lemma for [GouveiaParriloThomas2013, Theorems 2.4 and 3.3]. -/
private theorem exists_kFactorization_of_properConicLift_linear {F ι κ : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F} {K : ProperCone ℝ V}
    (hC_comp : IsCompact C) (hC_nt : C.Nontrivial) (hL : HasProperConicLift C K)
    {v : ι → F} (hv : ∀ i, v i ∈ C) (a : κ → (F →ₗ[ℝ] ℝ)) (b : κ → ℝ)
    (hvalid : ∀ j, ∀ x ∈ C, a j x ≤ b j) (hmax : ∀ j, ∃ x_opt ∈ C, ∀ x ∈ C, a j x ≤ a j x_opt)
    {S : ι → κ → ℝ} (hS : ∀ i j, S i j = b j - a j (v i)) : HasKFactorization S K := by
  classical
  obtain ⟨L, w₀, hw₀_int, hw₀L⟩ := hL
  obtain ⟨z₁, hz₁_orth, hz₁_dual, hz₁_w₀⟩ := exists_dual_const_one L hw₀_int hw₀L hC_comp hC_nt
  choose A hAK hAL hAπ using fun i => L.exists_preimage (hv i)
  choose xopt hxoptC hxmax using hmax
  choose Z D hD hZ_orth hZ_dual hZw₀ using fun j =>
    exists_dual_linear_max L hw₀_int hw₀L (a j) (hxoptC j) (hxmax j)
  exact ⟨⟨A, fun j => (Z j - D j) + (b j - a j (xopt j)) • z₁, hAK,
    fun j => (ProperCone.innerDual _).add_mem (hZ_dual j)
      ((ProperCone.innerDual _).smul_mem hz₁_dual (sub_nonneg.mpr (hvalid j _ (hxoptC j)))),
    fun i j => by
      have horth (u : V) (hu : u ∈ L.subspace.directionᗮ) : ⟪A i, u⟫_ℝ = ⟪w₀, u⟫_ℝ := by
        have h0 : ⟪A i - w₀, u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hu _
          (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hAL i) hw₀L)
        rw [inner_sub_left] at h0
        linarith
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, horth _ (hZ_orth j),
        horth _ hz₁_orth, hZw₀ j, hz₁_w₀, hD j, hAπ i, hS i j]
      ring⟩⟩

omit [FiniteDimensional ℝ V] in
private theorem minimalConeFace_isExtreme_set {K : ProperCone ℝ V} {w₀ : V} :
    IsExtreme ℝ (K : Set V) {x : V | x ∈ K ∧ ∃ t : ℝ, 0 < t ∧ w₀ - t • x ∈ K} := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x hxK y hyK z ⟨_, t, ht, hz⟩ ⟨a, b, ha, hb, _, rfl⟩
  refine ⟨hxK, t * a, mul_pos ht ha, ?_⟩
  have heq : w₀ - (t * a) • x = (w₀ - t • (a • x + b • y)) + (t * b) • y := by module
  exact heq ▸ K.add_mem hz (K.smul_mem hyK (mul_pos ht hb).le)

/-- Minimal cone face of `K` containing `w₀ ∈ K`: `{x ∈ K | ∃ t > 0, w₀ - t • x ∈ K}`. -/
def minimalConeFace (K : ProperCone ℝ V) {w₀ : V} (hw₀ : w₀ ∈ K) : ProperCone ℝ V :=
  let hsub : PointedCone ℝ V :=
    { carrier := {x : V | x ∈ K ∧ ∃ t : ℝ, 0 < t ∧ w₀ - t • x ∈ K}
      zero_mem' := ⟨K.zero_mem, 1, zero_lt_one, by simpa only [smul_zero, sub_zero] using hw₀⟩
      add_mem' := by
        rintro x y ⟨hxK, t₁, ht₁, h1⟩ ⟨hyK, t₂, ht₂, h2⟩
        have hpos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
        refine ⟨K.add_mem hxK hyK, t₁ * t₂ / (t₁ + t₂), by positivity, ?_⟩
        have h12 : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
          field_simp [hpos.ne']
          ring
        have heq : w₀ - (t₁ * t₂ / (t₁ + t₂)) • (x + y) =
            (t₂ / (t₁ + t₂)) • (w₀ - t₁ • x) + (t₁ / (t₁ + t₂)) • (w₀ - t₂ • y) := by
          rw [smul_sub, smul_sub, smul_smul, smul_smul,
            show t₂ / (t₁ + t₂) * t₁ = t₁ * t₂ / (t₁ + t₂) by field_simp [hpos.ne'],
            show t₁ / (t₁ + t₂) * t₂ = t₁ * t₂ / (t₁ + t₂) by field_simp [hpos.ne']]
          calc _ = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • w₀ - (t₁ * t₂ / (t₁ + t₂)) • (x + y) := by
                rw [h12, one_smul]
            _ = _ := by module
        exact heq ▸ K.add_mem (K.smul_mem h1 (by positivity)) (K.smul_mem h2 (by positivity))
      smul_mem' := fun ⟨c, hc⟩ x ⟨hxK, t, ht, h⟩ =>
        ⟨K.smul_mem hxK hc, (eq_or_lt_of_le hc).elim
          (fun hc0 => ⟨1, zero_lt_one, by
            simpa only [Nonneg.mk_smul, ← hc0, zero_smul, smul_zero, sub_zero] using hw₀⟩)
          (fun hpos => ⟨t / c, div_pos ht hpos, by
            simpa only [Nonneg.mk_smul, smul_smul, div_mul_cancel₀ _ hpos.ne'] using h⟩)⟩ }
  ⟨hsub, by
    change IsClosed (hsub : Set V)
    rw [extreme_pointedCone_eq_inter_span (P := hsub) minimalConeFace_isExtreme_set]
    exact K.isClosed.inter (Submodule.span ℝ (hsub : Set V)).isClosed_of_finiteDimensional⟩

theorem mem_minimalConeFace_iff {K : ProperCone ℝ V} {w₀ x : V} (hw₀ : w₀ ∈ K) :
    x ∈ minimalConeFace K hw₀ ↔ x ∈ K ∧ ∃ t : ℝ, 0 < t ∧ w₀ - t • x ∈ K := by rfl
theorem minimalConeFace_isConeFace (K : ProperCone ℝ V) {w₀ : V} (hw₀ : w₀ ∈ K) :
    IsConeFace K (minimalConeFace K hw₀) := minimalConeFace_isExtreme_set
theorem self_mem_minimalConeFace (K : ProperCone ℝ V) {w₀ : V} (hw₀ : w₀ ∈ K) :
    w₀ ∈ minimalConeFace K hw₀ := ⟨hw₀, 1, zero_lt_one, by
  rw [one_smul, sub_self]
  exact K.zero_mem⟩

/-- Inside `span (minimalConeFace K hw₀)`, `w₀` lies in the interior of the restricted face. -/
theorem mem_interior_minimalConeFace_span (K : ProperCone ℝ V) {w₀ : V} (hw₀ : w₀ ∈ K) :
    (⟨w₀, Submodule.subset_span (self_mem_minimalConeFace K hw₀)⟩ :
      Submodule.span ℝ (minimalConeFace K hw₀ : Set V)) ∈
    interior ((minimalConeFace K hw₀).comap
      (Submodule.span ℝ (minimalConeFace K hw₀ : Set V)).subtypeL : Set _) := by
  let F := minimalConeFace K hw₀
  let W := Submodule.span ℝ (F : Set V)
  let FW : ProperCone ℝ W := F.comap W.subtypeL
  obtain ⟨u, hu_int⟩ := (FW.convex.interior_nonempty_iff_affineSpan_eq_top).mpr (eq_top_iff.mpr
    fun u _ => by
      obtain ⟨v, hv, hvu⟩ : (u : V) ∈ Submodule.map W.subtype (Submodule.span ℝ (FW : Set W)) := by
        rw [Submodule.map_span,
          show W.subtype '' (FW : Set W) = (F : Set V) from Set.ext fun v =>
            ⟨fun ⟨_, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, Submodule.subset_span hv⟩, hv, rfl⟩⟩]
        exact u.property
      have hdir : Submodule.span ℝ (FW : Set W) ≤ (affineSpan ℝ (FW : Set W)).direction :=
        Submodule.span_le.mpr fun a ha => by
          change a ∈ (affineSpan ℝ (FW : Set W)).direction
          simpa only [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ ha) (subset_affineSpan ℝ _ FW.zero_mem)
      simpa only [vadd_eq_add, add_zero] using AffineSubspace.vadd_mem_of_mem_direction
        (hdir (Subtype.ext hvu ▸ hv)) (subset_affineSpan ℝ _ FW.zero_mem))
  have huF : u ∈ FW := interior_subset hu_int
  obtain ⟨_, t, ht, hw_sub⟩ := (mem_minimalConeFace_iff hw₀).mp huF
  have hsub_mem : w₀ - t • (u : V) ∈ F :=
    (minimalConeFace_isConeFace K hw₀).left_mem_of_mem_openSegment hw_sub
      ((minimalConeFace_isConeFace K hw₀).subset (F.smul_mem (x := (u : V)) huF ht.le))
      (F.smul_mem (r := (1 / 2 : ℝ)) (self_mem_minimalConeFace K hw₀) (by norm_num))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h2t_pos : (0 : ℝ) < 2 * t := by positivity
  have h2t_int : (2 * t) • u ∈ interior (FW : Set W) :=
    interior_maximal ((Set.image_mono interior_subset).trans (fun _ ⟨z, hz, h⟩ =>
        h ▸ FW.smul_mem hz h2t_pos.le))
      ((Homeomorph.smulOfNeZero (2 * t) h2t_pos.ne').isOpenMap _ isOpen_interior) ⟨u, hu_int, rfl⟩
  exact FW.convex.openSegment_closure_interior_subset_interior
    (subset_closure (FW.smul_mem (r := (2 : ℝ))
      (x := (⟨w₀ - t • (u : V), Submodule.subset_span hsub_mem⟩ : W)) hsub_mem (by norm_num)))
    h2t_int
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      module⟩

/-- Every `K`-lift of a nonempty set restricts to a proper lift into a face `F` inside `span F`. -/
theorem ConicLift.exists_proper_face_lift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K) (hCne : C.Nonempty) :
    ∃ (F : ProperCone ℝ V), IsConeFace K F ∧
      ∃ (L' : ConicLift C (F.comap (Submodule.span ℝ (F : Set V)).subtypeL)), L'.IsProper := by
  let Q : Set V := (K : Set V) ∩ (L.subspace : Set V)
  obtain ⟨w₀, hw₀_int⟩ := Set.Nonempty.intrinsicInterior (K.convex.inter L.subspace.convex)
    (let ⟨_, hx⟩ := hCne
     let ⟨w, hwK, hwL, _⟩ := L.exists_preimage hx
     ⟨w, hwK, hwL⟩)
  have hw₀Q : w₀ ∈ Q := intrinsicInterior_subset hw₀_int
  let F : ProperCone ℝ V := minimalConeFace K hw₀Q.1
  have hQ_sub_F : Q ⊆ F := fun q hq => by
    obtain ⟨s, hs, hstep⟩ := exists_pos_smul_sub_add_mem_of_mem_intrinsicInterior hw₀_int hq
    have hpos : (0 : ℝ) < 1 + s := by linarith
    refine ⟨hq.1, s / (1 + s), by positivity, (show w₀ - (s / (1 + s)) • q =
        (1 + s)⁻¹ • (w₀ + s • (w₀ - q)) by
      rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul,
        show (1 + s)⁻¹ * s = s / (1 + s) by field_simp [hpos.ne'], ← add_sub_assoc, ← add_smul,
        show (1 + s)⁻¹ + s / (1 + s) = 1 by field_simp [hpos.ne'], one_smul]) ▸
      K.smul_mem hstep.1 (by positivity)⟩
  let W := Submodule.span ℝ (F : Set V)
  refine ⟨F, minimalConeFace_isConeFace K hw₀Q.1,
    ⟨L.subspace.comap W.subtype.toAffineMap, L.proj.comp W.subtype, by
      refine Eq.trans ?_ L.image_eq
      exact Set.ext fun _ => ⟨fun ⟨w, ⟨hwF, hwL⟩, hx⟩ =>
          ⟨(w : V), ⟨(minimalConeFace_isConeFace K hw₀Q.1).subset hwF, hwL⟩, hx⟩,
        fun ⟨v, hvQ, hx⟩ => ⟨⟨v, Submodule.subset_span (hQ_sub_F hvQ)⟩,
          ⟨hQ_sub_F hvQ, hvQ.2⟩, hx⟩⟩⟩,
    ⟨⟨w₀, Submodule.subset_span (self_mem_minimalConeFace K hw₀Q.1)⟩,
      mem_interior_minimalConeFace_span K hw₀Q.1, hw₀Q.2⟩⟩

/-- Any conic lift into a face `F` inside `span F` lifts back to a `K`-lift in `V`. -/
noncomputable def ConicLift.ofFaceLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {K F : ProperCone ℝ V} (hF : IsConeFace K F)
    (L : ConicLift C (F.comap (Submodule.span ℝ (F : Set V)).subtypeL)) : ConicLift C K :=
  L.mapRetract (Submodule.span ℝ (F : Set V)).subtype
    (Submodule.span ℝ (F : Set V)).orthogonalProjectionOnto.toLinearMap
    (fun w => (Submodule.span ℝ (F : Set V)).orthogonalProjectionOnto_mem_subspace_eq_self w)
    (fun w => ⟨fun hw => hF.subset hw, fun hw =>
      (Set.ext_iff.mp hF.eq_inter_span (w : V)).mpr ⟨hw, w.property⟩⟩)

/-- For a nice cone `K`, any factorization through a face `F` lifts to a `K`-factorization
[GouveiaParriloThomas2013, proof of Corollary 2.6, p. 5]. -/
theorem hasKFactorization_of_face_isNiceCone {ι κ : Type*} {S : ι → κ → ℝ}
    {K F : ProperCone ℝ V} (hnice : IsNiceCone K) (hF : IsConeFace K F)
    (hfac : HasKFactorization S (F.comap (Submodule.span ℝ (F : Set V)).subtypeL)) :
    HasKFactorization S K := by
  classical
  obtain ⟨fac⟩ := hfac
  let W := Submodule.span ℝ (F : Set V)
  choose B hB P hP hBP using fun j => (show (fac.right j : V) ∈
      (ProperCone.innerDual (K : Set V) : Set V) + (Wᗮ : Set V) from
    (isNiceCone_iff_dual_face_eq.mp hnice F hF) ▸ fun v hv =>
      fac.right_mem j (show (⟨v, Submodule.subset_span hv⟩ : W) ∈ F.comap W.subtypeL from hv))
  exact ⟨⟨fun i => (fac.left i : V), B, fun i => hF.subset (fac.left_mem i), hB, fun i j => by
    rw [← fac.inner_eq i j]
    change ⟪(fac.left i : V), B j⟫_ℝ = ⟪(fac.left i : V), (fac.right j : V)⟫_ℝ
    rw [← hBP j, inner_add_right,
      (Submodule.mem_orthogonal _ _).mp (hP j) (fac.left i : V) (fac.left i).property, add_zero]⟩⟩

end FiniteDimFaces

section ConverseLift

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem exists_linearExtensionOfAffineGraph {V' F : Type*} [AddCommGroup V']
    [Module ℝ V'] [AddCommGroup F] [Module ℝ F] {L : AffineSubspace ℝ (F × V')} {x₀ : F} {z₀ : V'}
    (h0 : (x₀, z₀) ∈ L) (hinj : ∀ u : F, (u, (0 : V')) ∈ L.direction → u = 0)
    (h0_not_mem : ∀ x : F, (x, (0 : V')) ∉ L) :
    ∃ π : V' →ₗ[ℝ] F, ∀ x z, (x, z) ∈ L → π z = x := by
  let M : Submodule ℝ (F × V') := L.direction ⊔ Submodule.span ℝ {(x₀, z₀)}
  let f : M →ₗ[ℝ] V' := (LinearMap.snd ℝ F V').comp M.subtype
  have hf_inj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun ⟨⟨u, v⟩, hM⟩ hv => by
    have hv0 : v = 0 := hv
    subst hv0
    obtain ⟨⟨u', v'⟩, hd, _, hc, heq⟩ := Submodule.mem_sup.mp hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul, add_zero] at heq
      exact Subtype.ext (Prod.ext (hinj u (heq ▸ hd)) rfl)
    · exfalso
      have hmem : (c⁻¹ • u, (0 : V')) = (c⁻¹ • (u', v')) +ᵥ (x₀, z₀) := by
        rw [vadd_eq_add]
        calc (c⁻¹ • u, (0 : V')) = c⁻¹ • (u, (0 : V')) := by simp
          _ = c⁻¹ • ((u', v') + c • (x₀, z₀)) := by rw [← heq]
          _ = c⁻¹ • (u', v') + (x₀, z₀) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      exact h0_not_mem _ (hmem ▸ AffineSubspace.vadd_mem_of_mem_direction
        (L.direction.smul_mem c⁻¹ hd) h0)
  let g := (f.exists_leftInverse_of_injective hf_inj).choose
  refine ⟨(LinearMap.fst ℝ F V').comp (M.subtype.comp g), fun x z hxz => ?_⟩
  have hmem : (x, z) ∈ M := by
    have h1 : (x - x₀, z - z₀) + (x₀, z₀) ∈ M := Submodule.add_mem _
      (Submodule.mem_sup_left (by
        simpa only [vsub_eq_sub, Prod.mk_sub_mk] using AffineSubspace.vsub_mem_direction hxz h0))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
    simpa only [Prod.mk_add_mk, sub_add_cancel] using h1
  have hgz : g z = ⟨(x, z), hmem⟩ :=
    LinearMap.congr_fun (f.exists_leftInverse_of_injective hf_inj).choose_spec ⟨(x, z), hmem⟩
  simp only [LinearMap.comp_apply, hgz, Submodule.coe_subtype, LinearMap.fst_apply]

/-- Unified converse of [GouveiaParriloThomas2013, Theorems 2.4 and 3.3]. -/
private theorem exists_conicLift_of_slack_kFactorization {F ι κ : Type*} [AddCommGroup F]
    [Module ℝ F]
    [Nonempty ι] {C : Set F} {a : κ → (F →ₗ[ℝ] ℝ)} {b : κ → ℝ} {v : ι → F}
    (hH : C = {x | ∀ j, a j x ≤ b j}) (hV : C = convexHull ℝ (Set.range v))
    (hinj : ∀ u : F, (∀ j, a j u = 0) → u = 0) (h0 : ∀ x : F, ¬ ∀ j, a j x = b j)
    {K : ProperCone ℝ V} {S : ι → κ → ℝ} (hS : ∀ i j, S i j = b j - a j (v i))
    (hF : HasKFactorization S K) : HasConicLift C K := by
  obtain ⟨fac⟩ := hF
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let dir : Submodule ℝ (F × V) :=
    { carrier := {p | ∀ j : κ, a j p.1 + ⟪p.2, fac.right j⟫_ℝ = 0}
      add_mem' := fun hp hq j => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left]
        linarith [hp j, hq j]
      zero_mem' := fun _ => by simp only [Prod.fst_zero, Prod.snd_zero, map_zero, inner_zero_left,
        add_zero]
      smul_mem' := fun c _ hp j => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, real_inner_smul_left]
        rw [← mul_add, hp j, mul_zero] }
  let L : AffineSubspace ℝ (F × V) := AffineSubspace.mk' (v i₀, fac.left i₀) dir
  have hmemL (x : F) (z : V) : (x, z) ∈ L ↔ ∀ j : κ, b j - a j x = ⟪z, fac.right j⟫_ℝ := by
    rw [AffineSubspace.mem_mk']
    refine forall_congr' fun j => ?_
    have h0' : ⟪fac.left i₀, fac.right j⟫_ℝ = b j - a j (v i₀) := hS i₀ j ▸ fac.inner_eq i₀ j
    simp only [vsub_eq_sub, Prod.mk_sub_mk, map_sub, inner_sub_left]
    constructor <;> intro hj <;> linarith
  obtain ⟨π, hπ⟩ := exists_linearExtensionOfAffineGraph
    (AffineSubspace.self_mem_mk' (v i₀, fac.left i₀) dir)
    (fun u hu => hinj u fun j => by
      rw [AffineSubspace.direction_mk'] at hu
      simpa only [inner_zero_left, add_zero] using hu j)
    (fun x hx => h0 x fun j => by
      have hj := (hmemL x 0).mp hx j
      rw [inner_zero_left] at hj
      linarith)
  let LK : AffineSubspace ℝ V := L.map (LinearMap.snd ℝ F V).toAffineMap
  refine ⟨⟨LK, π, Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨_, ⟨hzK, ⟨x, z⟩, hxz, rfl⟩, rfl⟩
    simp only [LinearMap.coe_toAffineMap, LinearMap.snd_apply] at hzK ⊢
    rw [hπ x z hxz, hH]
    exact fun j => by
      linarith [(hmemL x z).mp hxz j, show 0 ≤ ⟪z, fac.right j⟫_ℝ from fac.right_mem j hzK]
  · rw [hV]
    refine convexHull_min (fun _ ⟨i, h⟩ => h ▸ ?_) ((K.convex.inter LK.convex).linear_image π)
    have hiL : (v i, fac.left i) ∈ L :=
      (hmemL (v i) (fac.left i)).mpr fun j => (hS i j ▸ fac.inner_eq i j).symm
    exact ⟨fac.left i, ⟨fac.left_mem i, ⟨(v i, fac.left i), hiL, rfl⟩⟩, hπ (v i) _ hiL⟩

end ConverseLift

/-! ### 3. General convex body equivalence ([GouveiaParriloThomas2013, Thm 2.4, Cor 2.6]) -/

section ConvexBodyEquivalence
variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
omit [FiniteDimensional ℝ E] in
/-- **Conic lift implies full slack factorization** [GouveiaParriloThomas2013, Theorem 2.4 and
Remark 2.3, p. 4]: a proper `K`-lift of a convex body `C` in a nontrivial inner product space `E`
(without requiring `[FiniteDimensional ℝ E]`) induces a `K`-factorization of `fullSlackOperator C`
over `C × C°`. The `[Nontrivial E]` guard excludes `C = {0}` in a 0-dimensional space, which has a
proper `{0}`-lift while `1 - ⟪0, 0⟫ = 1` admits no `{0}`-factorization. -/
theorem exists_kFactorization_fullSlackOperator_of_properConicLift [Nontrivial E]
    [FiniteDimensional ℝ V] {C : Set E}
    (hC : IsConvexBody C) {K : ProperCone ℝ V} (hL : HasProperConicLift C K) :
    HasKFactorization (fullSlackOperator C).eval K :=
  exists_kFactorization_of_properConicLift_linear hC.isCompact hC.nontrivial hL
    (v := Subtype.val) (fun x => x.property)
    (fun y : (fullSlackOperator C).dual => (innerSL ℝ y.val).toLinearMap) (fun _ => 1)
    (fun y x hx => (real_inner_comm x y.val).trans_le (mem_realPolar.mp y.property x hx))
    (fun y => hC.isCompact.exists_isMaxOn hC.nonempty (innerSL ℝ y.val).continuous.continuousOn)
    (fun x y => congrArg (1 - ·) (real_inner_comm y.val x.val))
omit [FiniteDimensional ℝ E] in
/-- **Conic lift implies slack-operator factorization** [GouveiaParriloThomas2013, Theorem 2.4,
p. 4]: restricting `exists_kFactorization_fullSlackOperator_of_properConicLift` to
`ext(C) × ext(C°)` yields a `K`-factorization of `slackOperator C` for any convex body `C` in a
nontrivial inner product space `E` (omitting `[FiniteDimensional ℝ E]`). -/
theorem exists_kFactorization_of_properConicLift [Nontrivial E] [FiniteDimensional ℝ V] {C : Set E}
    (hC : IsConvexBody C) {K : ProperCone ℝ V} (hL : HasProperConicLift C K) :
    HasKFactorization (slackOperator C).eval K := by
  obtain ⟨F⟩ := exists_kFactorization_fullSlackOperator_of_properConicLift hC hL
  exact ⟨⟨fun x => F.left ⟨x.val, extremePoints_subset x.property⟩,
    fun y => F.right ⟨y.val, extremePoints_subset y.property⟩,
    fun _ => F.left_mem _, fun _ => F.right_mem _, fun _ _ => F.inner_eq _ _⟩⟩
private theorem forall_mem_realPolar_le_of_extremePoints {C : Set E} (hC : IsConvexBody C)
    {x : E} {c : ℝ} (h : ∀ y ∈ (realPolar C).extremePoints ℝ, ⟪x, y⟫_ℝ ≤ c) :
    ∀ y ∈ realPolar C, ⟪x, y⟫_ℝ ≤ c := fun y hy => by
  rw [← closure_convexHull_extremePoints hC.isConvexBody_realPolar.isCompact
    hC.isConvexBody_realPolar.convex] at hy
  exact closure_minimal (convexHull_min (fun z hz => h z hz)
    (convex_halfSpace_le (innerSL ℝ x).isLinear c))
    (isClosed_le (continuous_const.inner continuous_id) continuous_const) hy

/-- **Slack-operator factorization implies conic lift** [GouveiaParriloThomas2013, Theorem 2.4,
p. 4]: a `K`-factorization of `slackOperator C` over `ext(C) × ext(C°)` for a convex body `C` in a
finite-dimensional inner product space `E` yields a `K`-lift `C = π(K ∩ L)` (reconstructing `C`
from `ext(C)` via Minkowski's theorem and from `ext(C°)` via polarity). -/
theorem exists_conicLift_of_kFactorization [CompleteSpace V] {C : Set E} (hC : IsConvexBody C)
    {K : ProperCone ℝ V} (hF : HasKFactorization (slackOperator C).eval K) :
    HasConicLift C K := by
  have : Nonempty (slackOperator C).primal :=
    let ⟨x₀, hx₀⟩ := hC.isCompact.extremePoints_nonempty hC.nonempty
    ⟨⟨x₀, hx₀⟩⟩
  let a : (slackOperator C).dual → (E →ₗ[ℝ] ℝ) := fun y => (innerSL ℝ y.val).toLinearMap
  have hH : C = {x | ∀ y : (slackOperator C).dual, a y x ≤ 1} := Set.ext fun x =>
    ⟨fun hx y =>
      (real_inner_comm x y.val).trans_le (mem_realPolar.mp (extremePoints_subset y.property) x hx),
    fun hx => hC.realPolar_realPolar ▸ mem_realPolar.mpr fun y hy => real_inner_comm y x ▸
      forall_mem_realPolar_le_of_extremePoints hC (fun y' hy' => by
        simpa only [a, ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm]
          using hx ⟨y', hy'⟩) y hy⟩
  have hV : C = convexHull ℝ (Set.range (Subtype.val : (slackOperator C).primal → E)) := by
    rw [Subtype.range_coe, slackOperator_primal, convexHull_extremePoints_eq_self hC.isCompact
      hC.convex]
  have hinj : ∀ u : E, (∀ y : (slackOperator C).dual, a y u = 0) → u = 0 := fun u hu => by
    obtain ⟨t, ht, htu⟩ :=
      exists_pos_smul_add_mem_of_mem_interior hC.isConvexBody_realPolar.zero_mem_interior u
    have hval := forall_mem_realPolar_le_of_extremePoints hC (x := u) (c := 0) (fun y hy =>
      le_of_eq ((real_inner_comm y u).trans (hu ⟨y, hy⟩ : ⟪y, u⟫_ℝ = 0))) (t • u)
      (by simpa only [zero_add] using htu)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hval
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hval ht) (sq_nonneg _)))
  have h0 : ∀ x : E, ¬ ∀ y : (slackOperator C).dual, a y x = 1 := fun x hx => by
    have h0' := forall_mem_realPolar_le_of_extremePoints hC (x := -x) (c := -1) (fun y hy => by
      rw [inner_neg_left]
      linarith [show ⟪x, y⟫_ℝ = 1 from (real_inner_comm y x).trans (hx ⟨y, hy⟩ : ⟪y, x⟫_ℝ = 1)])
      0 (zero_mem_realPolar C)
    rw [inner_zero_right] at h0'
    linarith
  exact exists_conicLift_of_slack_kFactorization hH hV hinj h0
    (fun x y => congrArg (1 - ·) (real_inner_comm y.val x.val)) hF

omit [FiniteDimensional ℝ E] in
/-- **Nice-cone lift implies slack-operator factorization** [GouveiaParriloThomas2013,
Corollary 2.6, p. 5]: for a nice proper cone `K` and a convex body `C` in a nontrivial inner
product space `E` (omitting `[FiniteDimensional ℝ E]`), any `K`-lift restricts to a proper face
lift and lifts its factorization to a `K`-factorization of `slackOperator C`. -/
theorem hasKFactorization_of_isNiceCone [Nontrivial E] [FiniteDimensional ℝ V] {C : Set E}
    (hC : IsConvexBody C) {K : ProperCone ℝ V} (hnice : IsNiceCone K) (hL : HasConicLift C K) :
    HasKFactorization (slackOperator C).eval K := by
  obtain ⟨L⟩ := hL
  obtain ⟨F, hF_face, LF, hLF_prop⟩ := L.exists_proper_face_lift hC.nonempty
  exact hasKFactorization_of_face_isNiceCone hnice hF_face
    (exists_kFactorization_of_properConicLift hC ⟨LF, hLF_prop⟩)

/-- **Nice-cone lift-factorization equivalence** [GouveiaParriloThomas2013, Corollary 2.6, p. 5]:
a convex body `C` in a finite-dimensional nontrivial inner product space `E` admits a `K`-lift into
a nice proper cone `K` iff `slackOperator C` admits a `K`-factorization (`[Nontrivial E]` excludes
the degenerate 0-dimensional body `{0}`). -/
theorem hasConicLift_iff_hasKFactorization_of_isNiceCone [Nontrivial E] [FiniteDimensional ℝ V]
    {C : Set E} (hC : IsConvexBody C) {K : ProperCone ℝ V} (hnice : IsNiceCone K) :
    HasConicLift C K ↔ HasKFactorization (slackOperator C).eval K :=
  ⟨hasKFactorization_of_isNiceCone hC hnice, exists_conicLift_of_kFactorization hC⟩
end ConvexBodyEquivalence

/-! ### 4. Geometric stability of conic lifts ([GouveiaParriloThomas2013, Props. 2.8-2.9]) -/

section StabilityGeneral
variable {E E₁ E₂ V : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
/-- **[GouveiaParriloThomas2013, Proposition 2.8(1), p. 6]**: linear images preserve `K`-lifts. -/
def ConicLift.mapLinear {C : Set E₁} {K : ProperCone ℝ V} (L : ConicLift C K) (f : E₁ →ₗ[ℝ] E₂) :
    ConicLift (f '' C) K where
  subspace := L.subspace
  proj := f.comp L.proj
  image_eq := by rw [LinearMap.coe_comp, Set.image_comp, L.image_eq]
@[simp, scoped grind =]
theorem ConicLift.mapLinear_proj {C : Set E₁} {K : ProperCone ℝ V} (L : ConicLift C K)
    (f : E₁ →ₗ[ℝ] E₂) : (L.mapLinear f).proj = f.comp L.proj := by rfl
theorem ConicLift.mapLinear_isProper {C : Set E₁} {K : ProperCone ℝ V} {L : ConicLift C K}
    (h : L.IsProper) (f : E₁ →ₗ[ℝ] E₂) : (L.mapLinear f).IsProper := h

/-- Intersecting `C` with an affine hyperplane `{x | g x = c}` preserves `K`-lifts. -/
def ConicLift.interHyperplane {C : Set E} {K : ProperCone ℝ V} (L : ConicLift C K)
    (g : E →ₗ[ℝ] ℝ) (c : ℝ) : ConicLift (C ∩ {x : E | g x = c}) K where
  subspace := L.subspace ⊓
    (AffineSubspace.mk' (c : ℝ) (⊥ : Submodule ℝ ℝ)).comap (g.comp L.proj).toAffineMap
  proj := L.proj
  image_eq := Set.ext fun _ =>
    ⟨fun ⟨v, ⟨hvK, hvL, hvg⟩, h⟩ => h ▸ ⟨L.proj_mem hvK hvL, by
        simpa only [SetLike.mem_coe, Set.mem_ofPred_eq, AffineSubspace.mem_comap,
          LinearMap.coe_toAffineMap, LinearMap.comp_apply, AffineSubspace.mem_mk',
          Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] using hvg⟩,
      fun ⟨hxC, hgx⟩ => let ⟨v, hvK, hvL, hvx⟩ := L.exists_preimage hxC
        ⟨v, ⟨hvK, hvL, by
          simpa only [SetLike.mem_coe, Set.mem_ofPred_eq, AffineSubspace.mem_comap,
            LinearMap.coe_toAffineMap, LinearMap.comp_apply, AffineSubspace.mem_mk',
            Submodule.mem_bot, vsub_eq_sub, sub_eq_zero, hvx] using hgx⟩, hvx⟩⟩
/-- **[GouveiaParriloThomas2013, Proposition 2.8(3), p. 6]**: exposed faces preserve `K`-lifts. -/
theorem ConicLift.exposedFace {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {C F : Set E'} {K : ProperCone ℝ V} (L : ConicLift C K) (hF : IsExposed ℝ C F) :
    HasConicLift F K := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨⟨⊥, 0, by simp⟩⟩
  · obtain ⟨l, hl⟩ := hF hFne
    obtain ⟨x₀, hx₀⟩ := hFne
    have hx₀' := hl ▸ hx₀
    have hFeq : F = C ∩ {x : E' | l x = l x₀} := hl.trans (Set.ext fun x =>
      ⟨fun ⟨hxC, hmax⟩ => ⟨hxC, le_antisymm (hx₀'.2 x hxC) (hmax x₀ hx₀'.1)⟩,
       fun ⟨hxC, heq⟩ => ⟨hxC, fun y hy => heq ▸ hx₀'.2 y hy⟩⟩)
    exact hFeq ▸ ⟨L.interHyperplane l.toLinearMap (l x₀)⟩

end StabilityGeneral

section StabilityProd
variable {E E₁ E₂ V₁ V₂ : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

/-- Product of two proper cones in `WithLp 2 (V₁ × V₂)`. -/
def prodProperCone (K₁ : ProperCone ℝ V₁) (K₂ : ProperCone ℝ V₂) :
    ProperCone ℝ (WithLp 2 (V₁ × V₂)) where
  carrier := {p | (WithLp.ofLp p).1 ∈ K₁ ∧ (WithLp.ofLp p).2 ∈ K₂}
  add_mem' h₁ h₂ := ⟨K₁.add_mem h₁.1 h₂.1, K₂.add_mem h₁.2 h₂.2⟩
  zero_mem' := ⟨K₁.zero_mem, K₂.zero_mem⟩
  smul_mem' c _ h := ⟨K₁.smul_mem h.1 c.val_nonneg, K₂.smul_mem h.2 c.val_nonneg⟩
  isClosed' := (K₁.isClosed.preimage (WithLp.continuous_fst 2 V₁ V₂)).inter
    (K₂.isClosed.preimage (WithLp.continuous_snd 2 V₁ V₂))
@[simp, scoped grind =]
theorem mem_prodProperCone {K₁ : ProperCone ℝ V₁} {K₂ : ProperCone ℝ V₂}
    {p : WithLp 2 (V₁ × V₂)} :
    p ∈ prodProperCone K₁ K₂ ↔ (WithLp.ofLp p).1 ∈ K₁ ∧ (WithLp.ofLp p).2 ∈ K₂ := by rfl

/-- The inner dual of `prodProperCone K₁ K₂` is `prodProperCone K₁* K₂*`. -/
theorem innerDual_prodProperCone [CompleteSpace V₁] [CompleteSpace V₂]
    (K₁ : ProperCone ℝ V₁) (K₂ : ProperCone ℝ V₂) :
    ProperCone.innerDual (prodProperCone K₁ K₂ : Set _) =
      prodProperCone (ProperCone.innerDual (K₁ : Set V₁)) (ProperCone.innerDual (K₂ : Set V₂)) := by
  ext p
  rw [ProperCone.mem_innerDual, mem_prodProperCone, ProperCone.mem_innerDual,
    ProperCone.mem_innerDual]
  exact ⟨fun hp => ⟨fun a ha => by
      simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero] using
        hp (show WithLp.toLp 2 (a, (0 : V₂)) ∈ prodProperCone K₁ K₂ from ⟨ha, K₂.zero_mem⟩),
    fun b hb => by
      simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add] using
        hp (show WithLp.toLp 2 ((0 : V₁), b) ∈ prodProperCone K₁ K₂ from ⟨K₁.zero_mem, hb⟩)⟩,
    fun ⟨h1, h2⟩ q hq => by
      rw [WithLp.prod_inner_apply]
      exact add_nonneg (h1 hq.1) (h2 hq.2)⟩

/-- **[GouveiaParriloThomas2013, Proposition 2.8(4), p. 6]**: Cartesian products preserve lifts. -/
noncomputable def ConicLift.prod {C₁ : Set E₁} {C₂ : Set E₂}
    {K₁ : ProperCone ℝ V₁} {K₂ : ProperCone ℝ V₂} (L₁ : ConicLift C₁ K₁) (L₂ : ConicLift C₂ K₂) :
    ConicLift (C₁ ×ˢ C₂) (prodProperCone K₁ K₂) where
  subspace := (L₁.subspace.prod L₂.subspace).map
    (WithLp.linearEquiv 2 ℝ (V₁ × V₂)).symm.toLinearMap.toAffineMap
  proj := (L₁.proj.prodMap L₂.proj).comp (WithLp.linearEquiv 2 ℝ (V₁ × V₂)).toLinearMap
  image_eq := by
    ext ⟨x₁, x₂⟩
    refine ⟨?_, fun ⟨hx₁, hx₂⟩ =>
      let ⟨v₁, hv₁K, hv₁L, h1⟩ := L₁.exists_preimage hx₁
      let ⟨v₂, hv₂K, hv₂L, h2⟩ := L₂.exists_preimage hx₂
      ⟨WithLp.toLp 2 (v₁, v₂), ⟨⟨hv₁K, hv₂K⟩, ⟨(v₁, v₂), ⟨hv₁L, hv₂L⟩, rfl⟩⟩, Prod.ext h1 h2⟩⟩
    rintro ⟨_, ⟨hpK, ⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, rfl⟩, hpx⟩
    have hp1 : v₁ ∈ K₁ ∧ v₂ ∈ K₂ := hpK
    exact ⟨congrArg Prod.fst hpx ▸ L₁.proj_mem hp1.1 hv₁,
      congrArg Prod.snd hpx ▸ L₂.proj_mem hp1.2 hv₂⟩

/-- **[GouveiaParriloThomas2013, Proposition 2.8(5), p. 6]**: Minkowski sums preserve lifts. -/
noncomputable def ConicLift.add {C₁ C₂ : Set E} {K₁ : ProperCone ℝ V₁} {K₂ : ProperCone ℝ V₂}
    (L₁ : ConicLift C₁ K₁) (L₂ : ConicLift C₂ K₂) :
    ConicLift (C₁ + C₂) (prodProperCone K₁ K₂) :=
  (Set.ext fun _ => ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨(a, b), ⟨ha, hb⟩, h⟩⟩ :
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) '' (C₁ ×ˢ C₂) = C₁ + C₂) ▸
    (L₁.prod L₂).mapLinear (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)

end StabilityProd

section StabilityConvexBody
variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
private theorem exists_conicLift_realPolar_of_kFactorization {C : Set E} (hC : IsConvexBody C)
    {K : ProperCone ℝ V} (hF : HasKFactorization (slackOperator C).eval K) :
    HasConicLift (realPolar C) (ProperCone.innerDual (K : Set V)) := by
  obtain ⟨F⟩ := hF
  have hmem (x : (slackOperator (realPolar C)).dual) : x.val ∈ (slackOperator C).primal := by
    have hx : x.val ∈ (realPolar (realPolar C)).extremePoints ℝ := x.property
    rwa [hC.realPolar_realPolar] at hx
  exact exists_conicLift_of_kFactorization hC.isConvexBody_realPolar ⟨⟨
    fun y => F.dual.left ⟨y.val, y.property⟩, fun x => F.dual.right ⟨x.val, hmem x⟩,
    fun y => F.dual.left_mem ⟨y.val, y.property⟩, fun x => F.dual.right_mem ⟨x.val, hmem x⟩,
    fun y x => by
      rw [F.dual.inner_eq, SlackOperator.eval_apply, SlackOperator.eval_apply, real_inner_comm]⟩⟩

/-- **Polarity stability for proper conic lifts** [GouveiaParriloThomas2013, Proposition 2.8(2),
p. 6]: a proper `K`-lift of a convex body `C` induces a `K*`-lift of its real polar `realPolar C`
(making explicit the properness assumption used in the paper's proof via Theorem 2.4). -/
theorem exists_conicLift_realPolar_of_properConicLift {C : Set E} (hC : IsConvexBody C)
    {K : ProperCone ℝ V} (hL : HasProperConicLift C K) :
    HasConicLift (realPolar C) (ProperCone.innerDual (K : Set V)) :=
  (subsingleton_or_nontrivial E).elim (fun _ => hasConicLift_of_subsingleton _ _)
    (fun _ => exists_conicLift_realPolar_of_kFactorization hC
      (exists_kFactorization_of_properConicLift hC hL))

/-- **Polarity stability for nice cones** [GouveiaParriloThomas2013, Proposition 2.8(2), p. 6]:
when `K` is nice, any `K`-lift of a convex body `C` induces a `K*`-lift of `realPolar C`
(discharging properness via Corollary 2.6). -/
theorem exists_conicLift_realPolar_of_isNiceCone {C : Set E} (hC : IsConvexBody C)
    {K : ProperCone ℝ V} (hnice : IsNiceCone K) (hL : HasConicLift C K) :
    HasConicLift (realPolar C) (ProperCone.innerDual (K : Set V)) :=
  (subsingleton_or_nontrivial E).elim (fun _ => hasConicLift_of_subsingleton _ _)
    (fun _ => exists_conicLift_realPolar_of_kFactorization hC
      (hasKFactorization_of_isNiceCone hC hnice hL))

/-- **[GouveiaParriloThomas2013, Proposition 2.8(6), p. 6]**: convex hulls of unions of convex
bodies preserve lifts into the product cone `prodProperCone K₁ K₂`. -/
theorem exists_conicLift_convexHull_union {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {C₁ C₂ : Set E} (hC₁ : IsConvexBody C₁) (hC₂ : IsConvexBody C₂)
    {K₁ : ProperCone ℝ V₁} {K₂ : ProperCone ℝ V₂}
    (hL₁ : HasConicLift C₁ K₁) (hL₂ : HasConicLift C₂ K₂) :
    HasConicLift (convexHull ℝ (C₁ ∪ C₂)) (prodProperCone K₁ K₂) := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · exact hasConicLift_of_subsingleton _ _
  · obtain ⟨L₁⟩ := hL₁
    obtain ⟨L₂⟩ := hL₂
    obtain ⟨F₁, hF₁, LF₁, hLF₁⟩ := L₁.exists_proper_face_lift hC₁.nonempty
    obtain ⟨F₂, hF₂, LF₂, hLF₂⟩ := L₂.exists_proper_face_lift hC₂.nonempty
    obtain ⟨G₁⟩ := exists_kFactorization_fullSlackOperator_of_properConicLift hC₁ ⟨LF₁, hLF₁⟩
    obtain ⟨G₂⟩ := exists_kFactorization_fullSlackOperator_of_properConicLift hC₂ ⟨LF₂, hLF₂⟩
    have hU : IsConvexBody (convexHull ℝ (C₁ ∪ C₂)) :=
      ⟨Cslib.ForMathlib.isCompact_convexHull (hC₁.isCompact.union hC₂.isCompact),
        convex_convexHull ℝ _,
        interior_mono (Set.subset_union_left.trans (subset_convexHull ℝ _)) hC₁.zero_mem_interior⟩
    have hy_mem (y : (slackOperator (convexHull ℝ (C₁ ∪ C₂))).dual) :
        y.val ∈ realPolar C₁ ∧ y.val ∈ realPolar C₂ := by
      have hy : y.val ∈ realPolar (convexHull ℝ (C₁ ∪ C₂)) := extremePoints_subset y.property
      rwa [realPolar_convexHull, realPolar_union] at hy
    let W₁ := Submodule.span ℝ (F₁ : Set V₁)
    let W₂ := Submodule.span ℝ (F₂ : Set V₂)
    obtain ⟨LU⟩ := exists_conicLift_of_kFactorization hU (K := prodProperCone (F₁.comap W₁.subtypeL)
      (F₂.comap W₂.subtypeL)) ⟨⟨
      fun x => if hx₁ : x.val ∈ C₁ then WithLp.toLp 2 (G₁.left ⟨x.val, hx₁⟩, 0)
        else WithLp.toLp 2 (0, G₂.left ⟨x.val,
          (extremePoints_convexHull_subset x.property).resolve_left hx₁⟩),
      fun y => WithLp.toLp 2 (G₁.right ⟨y.val, (hy_mem y).1⟩, G₂.right ⟨y.val, (hy_mem y).2⟩),
      fun x => by
        by_cases hx₁ : x.val ∈ C₁ <;> simp only [hx₁, ↓reduceDIte, mem_prodProperCone]
        · exact ⟨G₁.left_mem _, (F₂.comap W₂.subtypeL).zero_mem⟩
        · exact ⟨(F₁.comap W₁.subtypeL).zero_mem, G₂.left_mem _⟩,
      fun y => by
        rw [innerDual_prodProperCone, mem_prodProperCone, WithLp.ofLp_toLp]
        exact ⟨G₁.right_mem _, G₂.right_mem _⟩,
      fun x y => by
        by_cases hx₁ : x.val ∈ C₁ <;>
          simp only [hx₁, ↓reduceDIte, WithLp.prod_inner_apply, inner_zero_left, add_zero, zero_add,
            G₁.inner_eq, G₂.inner_eq, SlackOperator.eval_apply]⟩⟩
    let eW := WithLp.linearEquiv 2 ℝ (W₁ × W₂)
    let eV := WithLp.linearEquiv 2 ℝ (V₁ × V₂)
    exact ⟨ConicLift.mapRetract (K' := prodProperCone (F₁.comap W₁.subtypeL) (F₂.comap W₂.subtypeL))
      (eV.symm.toLinearMap.comp ((W₁.subtype.prodMap W₂.subtype).comp eW.toLinearMap))
      (eW.symm.toLinearMap.comp ((W₁.orthogonalProjectionOnto.toLinearMap.prodMap
        W₂.orthogonalProjectionOnto.toLinearMap).comp eV.toLinearMap))
      (fun w => eW.injective (Prod.ext
        (W₁.orthogonalProjectionOnto_mem_subspace_eq_self (WithLp.ofLp w).1)
        (W₂.orthogonalProjectionOnto_mem_subspace_eq_self (WithLp.ofLp w).2)))
      (fun w => ⟨fun ⟨h1, h2⟩ => ⟨hF₁.subset h1, hF₂.subset h2⟩, fun ⟨h1, h2⟩ =>
        ⟨(Set.ext_iff.mp hF₁.eq_inter_span _).mpr ⟨h1, (WithLp.ofLp w).1.property⟩,
         (Set.ext_iff.mp hF₂.eq_inter_span _).mpr ⟨h2, (WithLp.ofLp w).2.property⟩⟩⟩) LU⟩

/-- **[GouveiaParriloThomas2013, Proposition 2.9, pp. 6-7]**: projective maps
`x ↦ (1 + ⟪c, x⟫)⁻¹ • P x` preserving convex bodies preserve `K`-lifts. -/
theorem exists_conicLift_projective {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] {C : Set E} (hC : IsConvexBody C)
    {K : ProperCone ℝ V} (hL : HasConicLift C K) (P : E →ₗ[ℝ] E₂) (c : E)
    (hd : ∀ x ∈ C, 0 < 1 + ⟪c, x⟫_ℝ)
    (hΦC : IsConvexBody ((fun x => (1 + ⟪c, x⟫_ℝ)⁻¹ • P x) '' C)) :
    HasConicLift ((fun x => (1 + ⟪c, x⟫_ℝ)⁻¹ • P x) '' C) K := by
  classical
  rcases subsingleton_or_nontrivial E with _ | _
  · rcases subsingleton_or_nontrivial E₂ with _ | _
    · exact hasConicLift_of_subsingleton _ _
    · obtain ⟨_, ⟨x₁, _, rfl⟩, _, ⟨x₂, _, rfl⟩, hne⟩ := hΦC.nontrivial
      exact absurd (Subsingleton.elim x₁ x₂ ▸ rfl) hne
  · obtain ⟨L⟩ := hL
    obtain ⟨F, hF_face, LF, hLF_prop⟩ := L.exists_proper_face_lift hC.nonempty
    obtain ⟨G⟩ := exists_kFactorization_fullSlackOperator_of_properConicLift hC ⟨LF, hLF_prop⟩
    let Pc : E →L[ℝ] E₂ := LinearMap.toContinuousLinearMap P
    let Φ : E → E₂ := fun x => (1 + ⟪c, x⟫_ℝ)⁻¹ • P x
    choose pre hpreC hpre_eq using
      fun u : (slackOperator (Φ '' C)).primal => (extremePoints_subset u.property : u.val ∈ Φ '' C)
    have hpol (y : (slackOperator (Φ '' C)).dual) : Pc.adjoint y.val - c ∈ realPolar C :=
      mem_realPolar.mpr fun x hx => by
        have h1 : ⟪(1 + ⟪c, x⟫_ℝ)⁻¹ • P x, y.val⟫_ℝ ≤ 1 :=
          mem_realPolar.mp (extremePoints_subset y.property) _ ⟨x, hx, rfl⟩
        rw [real_inner_smul_left, inv_mul_le_iff₀ (hd x hx), mul_one] at h1
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm c x]
        change ⟪P x, y.val⟫_ℝ - ⟪c, x⟫_ℝ ≤ 1
        linarith
    obtain ⟨LΦ⟩ := exists_conicLift_of_kFactorization hΦC ⟨⟨
      fun u => (1 + ⟪c, pre u⟫_ℝ)⁻¹ • G.left ⟨pre u, hpreC u⟩,
      fun y => G.right ⟨Pc.adjoint y.val - c, hpol y⟩,
      fun u => (F.comap _).smul_mem (G.left_mem _) (inv_nonneg.mpr (hd _ (hpreC u)).le),
      fun _ => G.right_mem _, fun u y => by
        rw [real_inner_smul_left, G.inner_eq, SlackOperator.eval_apply, SlackOperator.eval_apply,
          ← hpre_eq u, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm c (pre u), real_inner_smul_left]
        change (1 + ⟪c, pre u⟫_ℝ)⁻¹ * (1 - (⟪P (pre u), y.val⟫_ℝ - ⟪c, pre u⟫_ℝ)) =
          1 - (1 + ⟪c, pre u⟫_ℝ)⁻¹ * ⟪P (pre u), y.val⟫_ℝ
        field_simp [(hd _ (hpreC u)).ne']
        ring⟩⟩
    exact ⟨LΦ.ofFaceLift hF_face⟩

end StabilityConvexBody

section StabilityAffine

variable {E₁ E₂ V : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Affine stability of conic lifts** [GouveiaParriloThomas2013, Proposition 2.9, p. 7]:
every affine map `x ↦ P x + b` preserves `K`-lifts for any compact nontrivial set `C` in a real
normed space (generalizing the paper's convex-body statement without requiring convexity,
`0 ∈ interior C`, or finite dimensionality of `E₁`; `hC_nt` is necessary since `{0}` has a
`{0}`-lift while `{1}` does not). -/
theorem exists_conicLift_affineMap {C : Set E₁} (hC_comp : IsCompact C) (hC_nt : C.Nontrivial)
    {K : ProperCone ℝ V} (hL : HasConicLift C K) (P : E₁ →ₗ[ℝ] E₂) (b : E₂) :
    HasConicLift ((fun x => P x + b) '' C) K := by
  obtain ⟨L⟩ := hL
  obtain ⟨F, hF, LF, w₀, hw₀_int, hw₀L⟩ := L.exists_proper_face_lift hC_nt.nonempty
  obtain ⟨z₁, hz₁_orth, _, hz₁_w₀⟩ :=
    exists_dual_const_one LF hw₀_int hw₀L hC_comp hC_nt
  let π' := P.comp LF.proj + (innerSL ℝ z₁).toLinearMap.smulRight b
  have hπ' (w : Submodule.span ℝ (F : Set V)) (hwL : w ∈ LF.subspace) :
      π' w = P (LF.proj w) + b := by
    have h0 : ⟪w - w₀, z₁⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hz₁_orth _
      (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hwL hw₀L)
    rw [inner_sub_left] at h0
    have hw1 : ⟪z₁, w⟫_ℝ = 1 := by
      rw [real_inner_comm]
      linarith
    simp only [π', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, hw1, one_smul]
  exact ⟨ConicLift.ofFaceLift hF ⟨LF.subspace, π', Set.ext fun _ =>
    ⟨fun ⟨w, ⟨hwK, hwL⟩, hwy⟩ => ⟨LF.proj w, LF.proj_mem hwK hwL, (hπ' w hwL).symm.trans hwy⟩,
     fun ⟨x, hxC, hxy⟩ => let ⟨w, hwK, hwL, hwx⟩ := LF.exists_preimage hxC
      ⟨w, ⟨hwK, hwL⟩, (hπ' w hwL).trans (hwx ▸ hxy)⟩⟩⟩⟩

end StabilityAffine

/-! ### 5. Polytope conic Yannakakis theorem ([GouveiaParriloThomas2013, Section 3, Thm 3.3]) -/

section PolytopeYannakakis
variable {ι μ ν W : Type*} [Fintype ι] [Finite ν]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
private def rowLinear (A : Matrix μ ι ℝ) (i : μ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := A i ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := by rw [dotProduct_smul, RingHom.id_apply]

/-- **Conic Yannakakis (forward direction)** [GouveiaParriloThomas2013, Theorem 3.3, p. 9]: a
proper `K`-lift of a nontrivial polytope `P = conv(range V)` satisfying `A *ᵥ x ≤ b` induces a
`K`-factorization of `(slackMatrix A b V)ᵀ`. The transpose aligns
`Cslib.ForMathlib.Matrix.slackMatrix` (facets × vertices) with [GouveiaParriloThomas2013,
Definition 3.1] (vertices × facets);
`hP_nt : P.Nontrivial` generalizes full-dimensional polytopes containing `0` while ruling out
singleton counterexamples (`{0}` with `x ≤ 1` has a proper `⊤`-lift yet nonzero slack). -/
theorem exists_kFactorization_slackMatrix_of_properConicLift [FiniteDimensional ℝ W]
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial)
    (hvalid : ∀ x ∈ P, A *ᵥ x ≤ b) {K : ProperCone ℝ W} (hL : HasProperConicLift P K) :
    HasKFactorization (Cslib.ForMathlib.Matrix.slackMatrix A b V)ᵀ K := by
  have hP_comp : IsCompact P := hV ▸ (Set.finite_range V).isCompact_convexHull ℝ
  exact exists_kFactorization_of_properConicLift_linear hP_comp hP_nt hL
    (v := V) (fun j => hV ▸ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩) (rowLinear A) b
    (fun i x hx => hvalid x hx i)
    (fun i => hP_comp.exists_isMaxOn hP_nt.nonempty (show Continuous (fun x : ι → ℝ => A i ⬝ᵥ x) by
      unfold dotProduct
      fun_prop).continuousOn)
    (fun j i => by
      rw [Matrix.transpose_apply, Cslib.ForMathlib.Matrix.slackMatrix_apply]
      rfl)
private theorem eq_zero_of_ray_mem_isBounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set F} (hP_bdd : Bornology.IsBounded P) {x u : F}
    (hray : ∀ t : ℝ, 0 ≤ t → x + t • u ∈ P) : u = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hP_bdd
  by_contra hu
  let t : ℝ := (max R 0 + ‖x‖ + 1) / ‖u‖
  have ht : 0 ≤ t := by positivity
  have h2 : ‖t • u‖ ≤ ‖x + t • u‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + t • u) x
  rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)] at h2
  linarith [hR _ (hray t ht), le_max_left R 0]

/-- **Conic Yannakakis (converse direction)** [GouveiaParriloThomas2013, Theorem 3.3, p. 9]: a
`K`-factorization of `(slackMatrix A b V)ᵀ` (transposed from `Cslib.ForMathlib.Matrix.slackMatrix`
to match the vertices × facets convention of [GouveiaParriloThomas2013, Definition 3.1]) for a
nontrivial polytope `P = {x | A *ᵥ x ≤ b} = conv(range V)` yields a `K`-lift of `P`. The
`hP_nt : P.Nontrivial` guard is necessary because `{1}` with `x ≤ 1, -x ≤ -1` has zero slack matrix
and hence a `{0}`-factorization, yet admits no `{0}`-lift. -/
theorem exists_conicLift_of_kFactorization_slackMatrix [CompleteSpace W] {P : Set (ι → ℝ)}
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial)
    {K : ProperCone ℝ W}
    (hF : HasKFactorization (Cslib.ForMathlib.Matrix.slackMatrix A b V)ᵀ K) :
    HasConicLift P K := by
  have hP_bdd : Bornology.IsBounded P :=
    (hV ▸ (Set.finite_range V).isCompact_convexHull ℝ).isBounded
  obtain ⟨_, j₀, rfl⟩ : (Set.range V).Nonempty := by
    by_contra h
    exact hP_nt.nonempty.ne_empty (by rw [hV, Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty])
  have : Nonempty ν := ⟨j₀⟩
  refine exists_conicLift_of_slack_kFactorization (a := rowLinear A) (b := b) hH hV
    (fun u hu => eq_zero_of_ray_mem_isBounded hP_bdd (x := V j₀) fun t _ => by
      rw [hH]
      exact fun i => by
        have hAi : A i ⬝ᵥ u = 0 := hu i
        simp only [Matrix.mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hAi, mul_zero,
          add_zero]
        exact (hH ▸ (hV ▸ subset_convexHull ℝ (Set.range V) ⟨j₀, rfl⟩)) i)
    (fun x hx => by
      obtain ⟨y, hyP, hyx⟩ := hP_nt.exists_ne x
      exact hyx (sub_eq_zero.mp (eq_zero_of_ray_mem_isBounded hP_bdd (x := x) (u := y - x)
        fun t ht => by
          rw [hH]
          exact fun i => by
            have hyi : A i ⬝ᵥ y ≤ b i := (hH ▸ hyP) i
            have hxi : A i ⬝ᵥ x = b i := hx i
            simp only [Matrix.mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
              hxi]
            nlinarith)))
    (fun j i => by
      rw [Matrix.transpose_apply, Cslib.ForMathlib.Matrix.slackMatrix_apply]
      rfl) hF

/-- **Conic Yannakakis for nice cones** [GouveiaParriloThomas2013, Theorem 3.3, p. 9]: a nontrivial
polytope `P = {x | A *ᵥ x ≤ b} = conv(range V)` admits a `K`-lift into a nice proper cone `K` iff
`(slackMatrix A b V)ᵀ` (transposed from `Cslib.ForMathlib.Matrix.slackMatrix` to match GPT13's
vertices × facets orientation) admits a `K`-factorization. -/
theorem hasConicLift_iff_hasKFactorization_slackMatrix_of_isNiceCone [FiniteDimensional ℝ W]
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial)
    {K : ProperCone ℝ W} (hnice : IsNiceCone K) :
    HasConicLift P K ↔ HasKFactorization (Cslib.ForMathlib.Matrix.slackMatrix A b V)ᵀ K := by
  refine ⟨fun ⟨L⟩ => ?_, exists_conicLift_of_kFactorization_slackMatrix hH hV hP_nt⟩
  obtain ⟨F, hF_face, LF, hLF_prop⟩ := L.exists_proper_face_lift hP_nt.nonempty
  exact hasKFactorization_of_face_isNiceCone hnice hF_face
    (exists_kFactorization_slackMatrix_of_properConicLift hV hP_nt
      (fun x hx => by rwa [hH] at hx) ⟨LF, hLF_prop⟩)

/-- **Conic Yannakakis for self-dual nice cones** [GouveiaParriloThomas2013, Theorem 3.3, p. 9]:
when `K` is nice and self-dual (`K* = K`), swapping factors via `KFactorization.dual` removes the
transpose, giving `HasConicLift P K ↔ HasKFactorization (slackMatrix A b V) K` directly for the
facets × vertices matrix `Cslib.ForMathlib.Matrix.slackMatrix A b V`. -/
theorem hasConicLift_iff_hasKFactorization_slackMatrix_of_selfDual [FiniteDimensional ℝ W]
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hH : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP_nt : P.Nontrivial)
    {K : ProperCone ℝ W} (hnice : IsNiceCone K) (hsd : ProperCone.innerDual (K : Set W) = K) :
    HasConicLift P K ↔ HasKFactorization (Cslib.ForMathlib.Matrix.slackMatrix A b V) K := by
  rw [hasConicLift_iff_hasKFactorization_slackMatrix_of_isNiceCone hH hV hP_nt hnice]
  exact ⟨fun ⟨F⟩ => hsd ▸ (⟨F.dual⟩ : HasKFactorization _ (ProperCone.innerDual (K : Set W))),
    fun ⟨F⟩ => hsd ▸ (⟨F.dual⟩ : HasKFactorization _ (ProperCone.innerDual (K : Set W)))⟩
end PolytopeYannakakis

/-! ### 6. Concrete boundary and non-vacuity witnesses -/

section BoundaryWitnesses
/-- Positive conic-lift witness: `[-1, 1]` admits a lift into the nonnegative orthant product
cone `ℝ≥0 × ℝ≥0`. -/
private example : HasConicLift (Set.Icc (-1 : ℝ) 1)
    (prodProperCone (ProperCone.nonneg ℝ ℝ) (ProperCone.nonneg ℝ ℝ)) := by
  let e := WithLp.linearEquiv 2 ℝ (ℝ × ℝ)
  let π := (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).comp e.toLinearMap
  let s := (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).comp e.toLinearMap
  have hs (p : WithLp 2 (ℝ × ℝ)) : s p = (WithLp.ofLp p).1 + (WithLp.ofLp p).2 := rfl
  refine ⟨⟨(AffineSubspace.mk' (1 : ℝ) (⊥ : Submodule ℝ ℝ)).comap s.toAffineMap, π, Set.ext fun x =>
    ⟨fun ⟨p, ⟨hpK, hpL⟩, hpx⟩ => ?_, fun ⟨hx1, hx2⟩ => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ : 0 ≤ (WithLp.ofLp p).1 ∧ 0 ≤ (WithLp.ofLp p).2 := hpK
    have hsum : s p = 1 := by
      simpa only [SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
        AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] using hpL
    rw [hs] at hsum
    have hdiff : (WithLp.ofLp p).1 - (WithLp.ofLp p).2 = x := hpx
    exact ⟨by linarith, by linarith⟩
  · refine ⟨WithLp.toLp 2 ((1 + x) / 2, (1 - x) / 2),
      ⟨⟨show 0 ≤ (1 + x) / 2 by linarith, show 0 ≤ (1 - x) / 2 by linarith⟩, by
        have h1 : s (WithLp.toLp 2 ((1 + x) / 2, (1 - x) / 2)) = 1 := by
          change (1 + x) / 2 + (1 - x) / 2 = 1
          ring
        simpa only [SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap,
          AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] using h1⟩, ?_⟩
    change (1 + x) / 2 - (1 - x) / 2 = x
    ring

/-- Negative lift witness: `[-1, 1]` admits no lift into the trivial cone `{0}`. -/
private example : ¬ HasConicLift (Set.Icc (-1 : ℝ) 1) (⊥ : ProperCone ℝ ℝ) := fun ⟨L⟩ => by
  obtain ⟨v, hv0, _, hv1⟩ :=
    L.exists_preimage (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  have hv : v = 0 := hv0
  rw [hv, map_zero] at hv1
  norm_num at hv1

/-- Boundary witness for the `P.Nontrivial` guard in Theorem 3.3: the singleton polytope
`{1} ⊆ Fin 1 → ℝ` (`x ≤ 1, -x ≤ -1`) has zero slack matrix (admitting a `{0}`-factorization),
yet admits no `{0}`-lift because linear projections fix `0`. -/
private example :
    HasKFactorization (Cslib.ForMathlib.Matrix.slackMatrix
      (Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]) ![1, -1] ![fun _ : Fin 1 => (1 : ℝ)])ᵀ
      (⊥ : ProperCone ℝ ℝ) ∧
    ¬ HasConicLift ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) (⊥ : ProperCone ℝ ℝ) := by
  refine ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun _ => (ProperCone.innerDual _).zero_mem,
    fun j i => ?_⟩⟩, fun ⟨L⟩ => ?_⟩
  · fin_cases j
    fin_cases i <;>
      simp [Matrix.transpose_apply, Cslib.ForMathlib.Matrix.slackMatrix_apply, dotProduct]
  · obtain ⟨v, hv0, _, hv1⟩ := L.exists_preimage (Set.mem_singleton_self (fun _ : Fin 1 => (1 : ℝ)))
    have hv : v = 0 := hv0
    have h01 : (0 : ℝ) = 1 := by
      simpa only [hv, map_zero, Pi.zero_apply] using congrFun hv1 0
    norm_num at h01
end BoundaryWitnesses

end Cslib.ForMathlib.ConicExtension
