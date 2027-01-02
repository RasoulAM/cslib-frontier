/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Tactic.Linarith

/-!
# Facet-count extension complexity

This module adds the `ℕ∞`-valued facet-count extension-complexity invariant atop
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension` (authored by
Phillipp Schoppmann) and
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction` (authored by Erik Demaine
and Samuel Schlesinger).

The full three-way equivalence `(i) ⇔ (ii) ⇔ (iii)` of
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3] is already proved in
`FacetExtension.lean`
(`Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope`,
`Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le` for `0 < r`,
and
`Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial`
for `P.Nontrivial`), building on the `(i) ⇔ (iii)` equivalence in `ExtendedFormulation.lean`.
This module defines the `ℕ∞`-valued invariant `Cslib.ForMathlib.facetExtensionComplexity P` as the
least `r : ℕ∞` such that `P` is the coordinate projection of a compact convex polytope `Q` with at
most `r` geometric facets (`HasPolytopeExtension P r`), or `⊤` if no polytope extension exists,
establishes its equality with `extensionComplexity` and slack-matrix nonnegative rank, and proves
closure and valid-inequality lower bounds.

Key properties established here:

* **Finiteness characterization**
  (`Cslib.ForMathlib.facetExtensionComplexity_ne_top_iff_isPolytope`):
  `facetExtensionComplexity P ≠ ⊤` holds if and only if `P` is a compact convex polytope
  (`Cslib.Polyhedra.IsPolytope P`), bounded above by `(Cslib.Polyhedra.facets P).ncard`.
  In contrast to `extensionComplexity P`, unbounded polyhedra such as `Set.univ` on nonempty `ι`
  have `extensionComplexity P = 0` but `facetExtensionComplexity P = ⊤`.
* **Equivalence with LP extension complexity**
  (`Cslib.ForMathlib.facetExtensionComplexity_eq_extensionComplexity_of_isPolytope`):
  for every compact convex polytope `P`, `facetExtensionComplexity P = extensionComplexity P`, and
  `extensionComplexity P ≤ facetExtensionComplexity P` holds for all sets `P`.
* **Equality with slack-matrix nonnegative rank in `ℕ∞`**
  (`Cslib.ForMathlib.facetExtensionComplexity_eq_nonnegRank_slackMatrix`):
  for every nontrivial polytope (`P.Nontrivial`, equivalently `1 ≤ affineDim P` by
  `Cslib.Polyhedra.affineDim_pos_iff_nontrivial`), `facetExtensionComplexity P` equals
  `(slackMatrix A b V).nonnegRank` in `ℕ∞`, combining
  `facetExtensionComplexity_eq_extensionComplexity_of_isPolytope` with
  `extensionComplexity_eq_nonnegRank_slackMatrix`.
* **Closure and valid-inequality lower bounds**: monotonicity under affine and linear maps,
  monotonicity under intersection with linear equations (exposed faces), and nonnegative-rank lower
  bounds on `facetExtensionComplexity P` and `HasPolytopeExtension P r` for any family of valid
  inequalities `A *ᵥ x ≤ b` on `P`.

## Main definitions

* `Cslib.ForMathlib.facetExtensionComplexity`: the least number of geometric facets of a polytope
  projecting onto `P`, valued in `ℕ∞`.

## Main results

* `Cslib.ForMathlib.HasPolytopeExtension.of_le`,
  `Cslib.ForMathlib.HasPolytopeExtension.isPolytope`,
  `Cslib.ForMathlib.HasPolytopeExtension.facetExtensionComplexity_le`: basic properties of polytope
  extensions.
* `Cslib.ForMathlib.le_facetExtensionComplexity_iff`,
  `Cslib.ForMathlib.facetExtensionComplexity_le_iff_hasPolytopeExtension`,
  `Cslib.ForMathlib.facetExtensionComplexity_le_ncard_facets`,
  `Cslib.ForMathlib.facetExtensionComplexity_ne_top_iff_isPolytope`: upper/lower bounds and
  finiteness characterization.
* `Cslib.ForMathlib.extensionComplexity_le_facetExtensionComplexity`,
  `Cslib.ForMathlib.facetExtensionComplexity_eq_extensionComplexity_of_isPolytope`: comparison and
  equality with `extensionComplexity`.
* `Cslib.ForMathlib.facetExtensionComplexity_eq_nonnegRank_slackMatrix`: equality in `ℕ∞` between
  `facetExtensionComplexity P` and `(slackMatrix A b V).nonnegRank` for nontrivial polytopes.
* `Cslib.ForMathlib.facetExtensionComplexity_image_affineMap_le`,
  `Cslib.ForMathlib.facetExtensionComplexity_image_linearMap_le`,
  `Cslib.ForMathlib.facetExtensionComplexity_inter_mulVec_eq_le`,
  `Cslib.ForMathlib.facetExtensionComplexity_inter_dotProduct_eq_le`: invariance/monotonicity under
  affine images and linear-equation slices.
* `Cslib.ForMathlib.nonnegRank_slackMatrix_le_facetExtensionComplexity_of_forall_le`,
  `Cslib.ForMathlib.HasPolytopeExtension.nonnegRank_slackMatrix_le_of_forall_le`: valid-inequality
  slack-matrix lower bounds.

## References

* Phillipp Schoppmann,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension`
* Erik Demaine and Samuel Schlesinger,
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction`
* [FioriniMassarPokuttaTiwaryDeWolf2015], Sections 1, 3.1 (Lemma 2, Theorem 3), and 3.3 (Lemma 9)
* [Yannakakis1991]
-/

public section

open Matrix Set
open Cslib.Polyhedra (IsPolytope facets isPolytope_empty isPolytope_singleton)
open Cslib.ForMathlib.Matrix (slackMatrix)

namespace Cslib.ForMathlib

section Definitions

/-- The **facet extension complexity** of `P ⊆ ι → ℝ`: the least number of geometric facets of a
compact convex polytope `Q ⊆ (ι → ℝ) × (Fin d → ℝ)` whose first-coordinate projection equals `P`,
or `⊤` if no polytope extension exists
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3 (ii)]. -/
noncomputable def facetExtensionComplexity {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : ℕ∞ :=
  ⨅ r : {r : ℕ // HasPolytopeExtension P r}, (r.val : ℕ∞)

end Definitions

section BasicAPI

variable {ι ν : Type*} [Fintype ι] {P : Set (ι → ℝ)}

/-- Monotonicity of `HasPolytopeExtension` in the facet-count budget. -/
theorem HasPolytopeExtension.of_le {s r : ℕ} (hsr : s ≤ r) (h : HasPolytopeExtension P s) :
    HasPolytopeExtension P r := by
  obtain ⟨d, Q, hQ, hπ, hs⟩ := h
  exact ⟨d, Q, hQ, hπ, hs.trans hsr⟩

/-- Any set admitting a polytope extension is itself a compact convex polytope. -/
theorem HasPolytopeExtension.isPolytope {r : ℕ} (h : HasPolytopeExtension P r) :
    IsPolytope P := by
  obtain ⟨d, Q, hQ, hπ, -⟩ := h
  exact hπ ▸ hQ.image (LinearMap.fst ℝ (ι → ℝ) (Fin d → ℝ)).toAffineMap

/-- A polytope extension with at most `r` facets bounds `facetExtensionComplexity P` by `r`. -/
theorem HasPolytopeExtension.facetExtensionComplexity_le {r : ℕ} (h : HasPolytopeExtension P r) :
    facetExtensionComplexity P ≤ r := by
  exact ENat.iInf_subtype_natCast_le (d := id) h

/-- Lower bounds on `facetExtensionComplexity P` are lower bounds on every polytope extension of
`P`. -/
theorem le_facetExtensionComplexity_iff {c : ℕ∞} :
    c ≤ facetExtensionComplexity P ↔ ∀ r, HasPolytopeExtension P r → c ≤ r := by
  exact ENat.le_iInf_subtype_natCast_iff (d := id)

/-- `facetExtensionComplexity P ≤ r` holds if and only if `P` has a polytope extension with at most
`r` geometric facets. -/
@[simp, scoped grind =]
theorem facetExtensionComplexity_le_iff_hasPolytopeExtension {r : ℕ} :
    facetExtensionComplexity P ≤ r ↔ HasPolytopeExtension P r := by
  rw [facetExtensionComplexity, ENat.iInf_natCast_le_natCast_iff]
  exact ⟨fun ⟨⟨_, hs⟩, hsr⟩ => hs.of_le hsr, fun h => ⟨⟨r, h⟩, le_rfl⟩⟩

/-- Every compact convex polytope is its own polytope extension, bounding its facet extension
complexity by its number of geometric facets. -/
theorem facetExtensionComplexity_le_ncard_facets (hP : IsPolytope P) :
    facetExtensionComplexity P ≤ (facets P).ncard :=
  (hasPolytopeExtension_of_linearImage hP LinearMap.id (Set.image_id P) le_rfl)
    |>.facetExtensionComplexity_le

/-- `facetExtensionComplexity P` is finite if and only if `P` is a compact convex polytope. -/
theorem facetExtensionComplexity_ne_top_iff_isPolytope :
    facetExtensionComplexity P ≠ ⊤ ↔ IsPolytope P := by
  rw [facetExtensionComplexity, ENat.iInf_natCast_ne_top, nonempty_subtype]
  exact ⟨fun ⟨_, h⟩ => h.isPolytope,
    fun hP => ⟨_, hasPolytopeExtension_of_linearImage hP LinearMap.id (Set.image_id P) le_rfl⟩⟩

/-- The empty set has facet extension complexity `0`. -/
@[simp, scoped grind =]
theorem facetExtensionComplexity_empty :
    facetExtensionComplexity (∅ : Set (ι → ℝ)) = 0 := by
  refine nonpos_iff_eq_zero.1 (facetExtensionComplexity_le_iff_hasPolytopeExtension.2 ?_)
  refine ⟨0, ∅, isPolytope_empty, Set.image_empty _, ?_⟩
  have hfac : facets (∅ : Set ((ι → ℝ) × (Fin 0 → ℝ))) = ∅ := by
    ext G
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hPF, hGne, -⟩
    exact hGne.ne_empty (Set.subset_empty_iff.1 hPF.1.subset)
  simp [hfac]

/-- Every singleton polytope has facet extension complexity `0`. -/
@[simp, scoped grind =]
theorem facetExtensionComplexity_singleton (x : ι → ℝ) :
    facetExtensionComplexity ({x} : Set (ι → ℝ)) = 0 := by
  refine nonpos_iff_eq_zero.1 (facetExtensionComplexity_le_iff_hasPolytopeExtension.2 ?_)
  let Q : Set ((ι → ℝ) × (Fin 0 → ℝ)) := {(x, 0)}
  have hQdim : Cslib.Polyhedra.affineDim Q = 0 := by
    rw [Cslib.Polyhedra.affineDim, vectorSpan_singleton, finrank_bot]
  have hfac : facets Q = ∅ := by
    ext G
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, hdim⟩
    omega
  exact ⟨0, Q, isPolytope_singleton _, Set.image_singleton, by simp [hfac]⟩

/-- LP extension complexity never exceeds facet extension complexity (valid for arbitrary sets `P`,
with `⊤` on the right when `P` is not a polytope). -/
theorem extensionComplexity_le_facetExtensionComplexity (P : Set (ι → ℝ)) :
    extensionComplexity P ≤ facetExtensionComplexity P :=
  le_facetExtensionComplexity_iff.2 fun _ h =>
    extensionComplexity_le_iff_hasExtendedFormulation.2 h.hasExtendedFormulation

scoped grind_pattern extensionComplexity_le_facetExtensionComplexity =>
  extensionComplexity P, facetExtensionComplexity P

/-- For any compact convex polytope `P ⊆ ι → ℝ`, facet extension complexity equals LP extension
complexity ([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1, Theorem 3, `(ii) ⇔ (iii)`). -/
theorem facetExtensionComplexity_eq_extensionComplexity_of_isPolytope (hP : IsPolytope P) :
    facetExtensionComplexity P = extensionComplexity P := by
  refine le_antisymm ?_ (extensionComplexity_le_facetExtensionComplexity P)
  exact le_extensionComplexity_iff.2 fun _ hEF =>
    (HasExtendedFormulation.hasPolytopeExtension_of_isPolytope hP hEF).facetExtensionComplexity_le

end BasicAPI

section FMPTWTheorem3

variable {ι μ ν : Type*} [Fintype ι] [Finite μ] [Finite ν]
variable {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}

/-- **Facet extension complexity equals slack-matrix nonnegative rank for nontrivial polytopes**
([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.1, Theorem 3, under `1 ≤ affineDim P`,
equivalently `P.Nontrivial`): combines
`facetExtensionComplexity_eq_extensionComplexity_of_isPolytope` with
`extensionComplexity_eq_nonnegRank_slackMatrix` in `ℕ∞`. -/
theorem facetExtensionComplexity_eq_nonnegRank_slackMatrix
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) :
    facetExtensionComplexity P = (slackMatrix A b V).nonnegRank :=
  (facetExtensionComplexity_eq_extensionComplexity_of_isPolytope
      ⟨Set.range V, Set.finite_range V, hV⟩).trans
    (extensionComplexity_eq_nonnegRank_slackMatrix hA hV hP)

end FMPTWTheorem3

section MonotonicityAndLowerBounds

variable {ι ν ρ μ : Type*} [Fintype ι] [Fintype ν]

/-- Affine images do not increase facet extension complexity
([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.3, Lemma 9 (i)). -/
theorem facetExtensionComplexity_image_affineMap_le (P : Set (ν → ℝ))
    (f : (ν → ℝ) →ᵃ[ℝ] (ι → ℝ)) :
    facetExtensionComplexity (f '' P) ≤ facetExtensionComplexity P := by
  refine le_facetExtensionComplexity_iff.2 fun r ⟨d, Q, hQ, hπ, hr⟩ => ?_
  let π : ((ν → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] (ι → ℝ) :=
    f.comp (LinearMap.fst ℝ (ν → ℝ) (Fin d → ℝ)).toAffineMap
  have himg : π '' Q = f '' P := by
    rw [← hπ, Set.image_image]
    rfl
  exact (hasPolytopeExtension_of_affineImage hQ π himg hr).facetExtensionComplexity_le

/-- Linear images do not increase facet extension complexity
([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.3, Lemma 9 (i)). -/
theorem facetExtensionComplexity_image_linearMap_le (P : Set (ν → ℝ))
    (f : (ν → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    facetExtensionComplexity (f '' P) ≤ facetExtensionComplexity P :=
  facetExtensionComplexity_image_affineMap_le P f.toAffineMap

private lemma isPolytope_inter_mulVec_eq [Finite ρ] {P : Set (ι → ℝ)} (hP : IsPolytope P)
    (C : Matrix ρ ι ℝ) (d : ρ → ℝ) :
    IsPolytope (P ∩ {x | C *ᵥ x = d}) := by
  let pos (k : ρ) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj k).comp C.mulVecLin).toAffineMap - AffineMap.const ℝ (ι → ℝ) (d k)
  let L : Set ((ι → ℝ) →ᵃ[ℝ] ℝ) := Set.range pos ∪ Set.range (fun k => -pos k)
  have hL : L.Finite := (Set.finite_range _).union (Set.finite_range _)
  have heq : {x : ι → ℝ | C *ᵥ x = d} = {x | ∀ ℓ ∈ L, ℓ x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, funext_iff, L, Set.mem_union, Set.mem_range, pos]
    constructor
    · intro hx ℓ hℓ
      rcases hℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp [hx k]
      · simp [hx k]
    · intro hx k
      have hpos : pos k x = (C *ᵥ x) k - d k := rfl
      have h1 : (C *ᵥ x) k - d k ≤ 0 := by
        rw [← hpos]
        exact hx (pos k) (Or.inl ⟨k, rfl⟩)
      have h2 : -((C *ᵥ x) k - d k) ≤ 0 := by
        rw [← hpos]
        exact hx (-pos k) (Or.inr ⟨k, rfl⟩)
      linarith
  rw [heq]
  exact hP.inter_setOf_le hL

/-- Intersecting with linear equations `C *ᵥ x = d` (in particular, passing to an exposed face)
does not increase facet extension complexity
([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.3, Lemma 9 (ii)). -/
theorem facetExtensionComplexity_inter_mulVec_eq_le [Finite ρ] (P : Set (ι → ℝ))
    (C : Matrix ρ ι ℝ) (d : ρ → ℝ) :
    facetExtensionComplexity (P ∩ {x | C *ᵥ x = d}) ≤ facetExtensionComplexity P := by
  refine le_facetExtensionComplexity_iff.2 fun r hExt => ?_
  have hP : IsPolytope P := hExt.isPolytope
  rw [facetExtensionComplexity_eq_extensionComplexity_of_isPolytope
    (isPolytope_inter_mulVec_eq hP C d)]
  exact (extensionComplexity_inter_mulVec_eq_le P C d).trans
    (extensionComplexity_le_iff_hasExtendedFormulation.2 hExt.hasExtendedFormulation)

/-- Single-hyperplane specialization of `facetExtensionComplexity_inter_mulVec_eq_le`
([FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.3, Lemma 9 (ii)). -/
theorem facetExtensionComplexity_inter_dotProduct_eq_le (P : Set (ι → ℝ)) (c : ι → ℝ) (δ : ℝ) :
    facetExtensionComplexity (P ∩ {x | c ⬝ᵥ x = δ}) ≤ facetExtensionComplexity P := by
  have hset : {x : ι → ℝ | c ⬝ᵥ x = δ} =
      {x | Matrix.of (fun _ : Unit => c) *ᵥ x = fun _ => δ} :=
    Set.ext fun _ => ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
  rw [hset]
  exact facetExtensionComplexity_inter_mulVec_eq_le P _ _

end MonotonicityAndLowerBounds

section ValidInequalityLowerBounds

variable {ι μ ν : Type*} [Fintype ι] [Finite ν]

/-- **Valid-inequality slack-matrix lower bound on facet extension complexity**: for any nontrivial
polytope `P = convexHull ℝ (Set.range V)` and any family of valid inequalities `A *ᵥ x ≤ b` on `P`,
the nonnegative rank of `slackMatrix A b V` is at most `facetExtensionComplexity P`. -/
theorem nonnegRank_slackMatrix_le_facetExtensionComplexity_of_forall_le
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) :
    (slackMatrix A b V).nonnegRank ≤ facetExtensionComplexity P :=
  (nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le hA hV hP).trans
    (extensionComplexity_le_facetExtensionComplexity P)

/-- **Valid-inequality slack-matrix lower bound for a polytope extension**: any polytope extension
with at most `r` facets of a nontrivial polytope `P = convexHull ℝ (Set.range V)` satisfies
`(slackMatrix A b V).nonnegRank ≤ r` for every family of valid inequalities `A *ᵥ x ≤ b` on `P`. -/
theorem HasPolytopeExtension.nonnegRank_slackMatrix_le_of_forall_le
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ} {r : ℕ}
    (hExt : HasPolytopeExtension P r) (hA : ∀ x ∈ P, A *ᵥ x ≤ b)
    (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) :
    (slackMatrix A b V).nonnegRank ≤ r :=
  (nonnegRank_slackMatrix_le_facetExtensionComplexity_of_forall_le hA hV hP).trans
    hExt.facetExtensionComplexity_le

end ValidInequalityLowerBounds

section BoundaryWitnesses

/-- Unbounded-set boundary witness showing why `IsPolytope P` cannot be dropped from
`facetExtensionComplexity_eq_extensionComplexity_of_isPolytope`: `Set.univ ⊆ Fin 1 → ℝ` has
`extensionComplexity = 0` but `facetExtensionComplexity = ⊤`. -/
private example :
    extensionComplexity (Set.univ : Set (Fin 1 → ℝ)) = 0 ∧
      facetExtensionComplexity (Set.univ : Set (Fin 1 → ℝ)) = ⊤ := by
  refine ⟨?_, ?_⟩
  · refine nonpos_iff_eq_zero.1 ?_
    have hEF : IsExtendedFormulation (Set.univ : Set (Fin 1 → ℝ))
        (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) 0
        (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 :=
      fun _ => ⟨fun _ => ⟨0, fun i => i.elim0, funext fun i => i.elim0⟩, fun _ => Set.mem_univ _⟩
    simpa only [Fintype.card_fin, Nat.cast_zero] using
      IsExtendedFormulation.extensionComplexity_le hEF
  · by_contra hne
    have hbd : Bornology.IsBounded (Set.univ : Set (Fin 1 → ℝ)) :=
      (facetExtensionComplexity_ne_top_iff_isPolytope.1 hne).isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ) |>.1 hbd
    have hmem : (fun _ : Fin 1 => max C 0 + 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) C :=
      hC (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : max C 0 + 1 ≤ C := by
      have h0 : ‖(fun _ : Fin 1 => max C 0 + 1) 0‖ ≤ C :=
        (norm_le_pi_norm (fun _ : Fin 1 => max C 0 + 1) 0).trans hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h0
      exact h0
    linarith [le_max_left C 0]

/-- Singleton `r = 0` boundary witness showing why `P.Nontrivial` cannot be dropped from
`facetExtensionComplexity_eq_nonnegRank_slackMatrix`: `{0} ⊆ Fin 1 → ℝ` has
`facetExtensionComplexity = 0` while its slack matrix with the redundant inequality `x ≤ 1` has
nonnegative rank `1`. -/
private example :
    let P : Set (Fin 1 → ℝ) := {0}
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![fun _ => 1, fun _ => -1, fun _ => 1]
    let b : Fin 3 → ℝ := ![0, 0, 1]
    let V : Fin 1 → Fin 1 → ℝ := fun _ => 0
    P = {x | A *ᵥ x ≤ b} ∧
      P = convexHull ℝ (Set.range V) ∧
      facetExtensionComplexity P = 0 ∧
      (slackMatrix A b V).nonnegRank = 1 := by
  intro P A b V
  have hA : P = {x | A *ᵥ x ≤ b} := by
    ext x
    simp only [P, Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.le_def, mulVec, dotProduct,
      Fin.sum_univ_one, A, b, Matrix.of_apply]
    constructor
    · rintro rfl i
      fin_cases i <;> norm_num
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext i
      fin_cases i
      dsimp
      linarith
  have hV : P = convexHull ℝ (Set.range V) := by
    have hr : Set.range V = ({0} : Set (Fin 1 → ℝ)) := by
      ext x
      simp [V]
    simp [P, hr]
  have hS_ne : slackMatrix A b V ≠ 0 := fun h0 => by
    have h2 : slackMatrix A b V 2 0 = 1 := by
      simp [Matrix.slackMatrix_apply, A, b, V, dotProduct]
    have h2' : slackMatrix A b V 2 0 = 0 := congrFun (congrFun h0 2) 0
    linarith
  have hS_le : (slackMatrix A b V).nonnegRank ≤ 1 :=
    nonnegRank_slackMatrix_le_one hA hV Set.subsingleton_singleton
  have hS_ge : (1 : ℕ∞) ≤ (slackMatrix A b V).nonnegRank := by
    by_contra hlt
    have h0 : (slackMatrix A b V).nonnegRank = 0 := by
      cases hval : (slackMatrix A b V).nonnegRank using ENat.recTopCoe with
      | top => simp [hval] at hlt
      | coe n =>
        rw [hval] at hlt
        have hn : n < 1 := Nat.cast_lt.1 (lt_of_not_ge hlt)
        have hn0 : n = 0 := by omega
        simp [hn0]
    exact hS_ne (Matrix.nonnegRank_eq_zero_iff.1 h0)
  exact ⟨hA, hV, facetExtensionComplexity_singleton 0, le_antisymm hS_le hS_ge⟩

/-- Concrete nontrivial polytope witness: the unit interval `[0, 1] ⊆ Fin 1 → ℝ` has
`facetExtensionComplexity = extensionComplexity = nonnegRank(S) = 2`. -/
private example :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![fun _ => -1, fun _ => 1]
    let b : Fin 2 → ℝ := ![0, 1]
    let V : Fin 2 → Fin 1 → ℝ := ![fun _ => 0, fun _ => 1]
    let P : Set (Fin 1 → ℝ) := convexHull ℝ (Set.range V)
    facetExtensionComplexity P = 2 ∧
      extensionComplexity P = 2 ∧
      (slackMatrix A b V).nonnegRank = 2 := by
  intro A b V P
  have hA : P = {x | A *ᵥ x ≤ b} := by
    ext x
    have hrange : Set.range V = {fun _ => 0, fun _ => 1} := by
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, V, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [show P = convexHull ℝ (Set.range V) from rfl, hrange, convexHull_pair]
    simp only [Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, mulVec, dotProduct,
      Fin.sum_univ_one, A, b, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨a, c, ha, hc, hac, hcomb⟩
      have hx0 : x 0 = c := by
        have := congrFun hcomb 0
        simpa using this.symm
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      refine ⟨1 - x 0, x 0, by linarith, by linarith, by ring, ?_⟩
      ext i
      fin_cases i
      simp
  have hP : P.Nontrivial :=
    nontrivial_convexHull_range_iff.2 ⟨0, 1, fun h => by simpa [V] using congrFun h 0⟩
  have hfac := facetExtensionComplexity_eq_nonnegRank_slackMatrix hA rfl hP
  have hext := extensionComplexity_eq_nonnegRank_slackMatrix hA rfl hP
  have hS_le : (slackMatrix A b V).nonnegRank ≤ 2 := by
    simpa using Matrix.nonnegRank_le_card_height (M := slackMatrix A b V) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Matrix.slackMatrix_apply, A, b, V, dotProduct]
  have hS_ge : (2 : ℕ∞) ≤ (slackMatrix A b V).nonnegRank := by
    have hdet : (slackMatrix A b V).det = -1 := by
      rw [Matrix.det_fin_two]
      simp [Matrix.slackMatrix_apply, A, b, V, dotProduct]
    have hrank : (slackMatrix A b V).rank = 2 := by
      have hdet_unit : IsUnit (slackMatrix A b V).det := by
        rw [hdet]
        exact isUnit_iff_ne_zero.2 (by norm_num)
      have hunit : IsUnit (slackMatrix A b V) := (Matrix.isUnit_iff_isUnit_det _).2 hdet_unit
      simpa using Matrix.rank_of_isUnit (slackMatrix A b V) hunit
    exact (by exact_mod_cast hrank.symm.le : (2 : ℕ∞) ≤ (slackMatrix A b V).rank).trans
      Matrix.rank_le_nonnegRank
  have hS : (slackMatrix A b V).nonnegRank = 2 := le_antisymm hS_le hS_ge
  exact ⟨hfac.trans hS, hext.trans hS, hS⟩

end BoundaryWitnesses

end Cslib.ForMathlib
