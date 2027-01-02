/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Matching polytopes, Edmonds odd-cut inequalities, and polytope reductions

This module defines the complete-graph matching and perfect matching polytopes
`matchingPolytope K V` and `perfectMatchingPolytope K V` on the edge coordinate type
`CompleteEdge V` (`↥(⊤ : SimpleGraph V).edgeSet`, matching `tspPolytope` in
`CslibFrontier/Foundations/Analysis/Convex/ExtendedFormulation/TourSplit.lean`), formalizes the
validity and slack matrix of Edmonds' odd-cut inequalities [Edmonds1965], and proves the
polytope-level face, projection, monotonicity, and vertex-relabeling reductions used in Rothvoss's
exponential extension-complexity lower bound (T. Rothvoss, *The Matching Polytope Has Exponential
Extension Complexity*, J. ACM 64(6):1-19, 2017; `arXiv:1311.2369v4`, Sections 1-2).

## Main definitions

* `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.CompleteEdge`: edges of the
  complete graph on `V`, definitionally equal to `↥(⊤ : SimpleGraph V).edgeSet`.
* `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.cutEdges`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.internalEdges`: the cut
  `δ(U)` and internal edge set `E(U)`.
* `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.IsMatching`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.IsPerfectMatching`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.incidentVertices`: matchings,
  perfect matchings, and incident vertex sets `V(M)` in `K_V`.
* `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.matchingVertex`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.perfectMatchingPolytope`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.matchingPolytope`: edge
  characteristic vectors and convex hulls `P_PM(V)` and `P_M(V)`.
* `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.oddCutMatrix`,
  `Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching.oddCutSlack`: Edmonds' odd-cut
  inequality family `-x(δ(U)) ≤ -1` and its nonnegative slack matrix `S(U, M) = |M ∩ δ(U)| - 1`.

## Main results

* `IsPerfectMatching.card_eq_two_mul_internal_add_cut`, `IsPerfectMatching.one_le_card_cut`:
  exact parity identity `|U| = 2 |M ∩ E(U)| + |M ∩ δ(U)|` and odd-cut lower bound `1 ≤ |M ∩ δ(U)|`.
* `oddCutMatrix_mulVec_le`, `oddCutSlack_apply`, `nonnegRank_oddCutSlack_le_extensionComplexity`:
  validity of odd-cut inequalities on `P_PM(V)`, exact slack `|M ∩ δ(U)| - 1 ∈ [0, |V|]`, and
  Yannakakis nonnegative-rank lower bound.
* `extensionComplexity_perfectMatchingPolytope_le_matchingPolytope`,
  `extensionComplexity_matchingPolytope_le_perfectMatchingPolytope_two_mul`,
  `extensionComplexity_perfectMatchingPolytope_mono_fin`,
  `extensionComplexity_perfectMatchingPolytope_congr`:
  polytope face, doubling-projection, even-`n` monotonicity, and vertex-relabeling reductions.

## References

* [Edmonds1965], Section 2 (matching polytope Theorem (P) and odd-set inequalities; the odd-cut
  perfect-matching form follows via degree-1 constraints as in Rothvoss, Section 1, p. 3).
* [FioriniMassarPokuttaTiwaryDeWolf2015], Section 3.3 (Lemma 9, faces and affine images).
* [Yannakakis1991] (extended formulations and factorization).
* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Sections 1-2 (pp. 3-8, footnotes 1-3).
* Builds on `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation` (Samuel Schlesinger)
  and `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction` (Erik Demaine,
  Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

open Matrix
open Cslib.ForMathlib (convexHull_inter_dotProduct_eq dotProduct_le_of_mem_convexHull
  extensionComplexity extensionComplexity_empty extensionComplexity_eq_of_linearMaps
  extensionComplexity_image_linearMap_le extensionComplexity_inter_dotProduct_eq_le
  nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le)
open Cslib.ForMathlib.Matrix (slackMatrix slackMatrix_apply)

section Edges

variable {V V₁ V₂ V₃ : Type*}

/-- An edge of the complete graph `K_V`, definitionally equal to `↥(⊤ : SimpleGraph V).edgeSet`
for direct compatibility with `tspPolytope`. -/
abbrev CompleteEdge (V : Type*) := ↥(⊤ : SimpleGraph V).edgeSet

/-- Construct an edge of the complete graph `K_V` from two distinct vertices. -/
def mkEdge {u v : V} (h : u ≠ v) : CompleteEdge V :=
  ⟨s(u, v), by simp [h]⟩

/-- The underlying unordered pair of `mkEdge h` is `s(u, v)`. -/
@[simp, scoped grind =]
theorem mkEdge_val {u v : V} (h : u ≠ v) : (mkEdge h).val = s(u, v) := by rfl

/-- `mkEdge` is symmetric in its endpoints. -/
theorem mkEdge_symm {u v : V} (h : u ≠ v) : mkEdge h = mkEdge h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Membership of a vertex in `mkEdge h`. -/
@[scoped grind =]
theorem mem_mkEdge_iff {u v w : V} (h : u ≠ v) : w ∈ (mkEdge h).val ↔ w = u ∨ w = v := by
  simp [mkEdge]

/-- Two `mkEdge` values are equal iff they have the same unordered endpoints. -/
theorem mkEdge_eq_iff {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    mkEdge h₁ = mkEdge h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  simp [mkEdge]

/-- Every edge of `K_V` is non-diagonal. -/
theorem CompleteEdge.not_isDiag (e : CompleteEdge V) : ¬ e.val.IsDiag :=
  (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.prop

/-- Every edge of `K_V` has exactly two distinct endpoints. -/
@[simp, scoped grind =]
theorem CompleteEdge.card_toFinset [DecidableEq V] (e : CompleteEdge V) :
    e.val.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e.val e.not_isDiag

private theorem CompleteEdge.ne_of_mk {u v : V} (hs : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet) :
    u ≠ v := by
  simpa using hs

/-- Induction principle reducing properties of `CompleteEdge V` to `mkEdge h`. -/
theorem CompleteEdge.ind {P : CompleteEdge V → Prop}
    (h : ∀ (u v : V) (huv : u ≠ v), P (mkEdge huv)) (e : CompleteEdge V) : P e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => exact h u v (CompleteEdge.ne_of_mk hs)

/-- Transport a finite edge set along a vertex embedding `f : V₁ ↪ V₂`. -/
def mapEdgesEmb (f : V₁ ↪ V₂) (M : Finset (CompleteEdge V₁)) : Finset (CompleteEdge V₂) :=
  M.map (SimpleGraph.Embedding.completeGraph f).mapEdgeSet

/-- Transport a finite edge set along a vertex bijection `e : V₁ ≃ V₂`. -/
def mapEdges (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₁)) : Finset (CompleteEdge V₂) :=
  mapEdgesEmb e.toEmbedding M

/-- `mapEdgesEmb` applies `Sym2.map f` to each edge. -/
theorem mem_mapEdgesEmb_iff {f : V₁ ↪ V₂} {M : Finset (CompleteEdge V₁)} {e : CompleteEdge V₂} :
    e ∈ mapEdgesEmb f M ↔ ∃ e' ∈ M, Sym2.map f e'.val = e.val := by
  simp only [mapEdgesEmb, Finset.mem_map]
  exact ⟨fun ⟨e', he', h⟩ => ⟨e', he', congrArg Subtype.val h⟩,
    fun ⟨e', he', h⟩ => ⟨e', he', Subtype.ext h⟩⟩

/-- `mkEdge` image under `mapEdgesEmb`. -/
@[simp, scoped grind =]
theorem mkEdge_mem_mapEdgesEmb_iff {f : V₁ ↪ V₂} {M : Finset (CompleteEdge V₁)}
    {u v : V₁} (h : u ≠ v) :
    mkEdge (f.injective.ne h) ∈ mapEdgesEmb f M ↔ mkEdge h ∈ M := by
  rw [mem_mapEdgesEmb_iff]
  exact ⟨fun ⟨e', he', hv⟩ =>
      (Subtype.ext (Sym2.map.injective f.injective (a₂ := (mkEdge h).val)
        (by simpa [mkEdge] using hv)) : e' = mkEdge h) ▸ he',
    fun hm => ⟨mkEdge h, hm, by simp [mkEdge]⟩⟩

/-- `mapEdgesEmb` preserves edge cardinality. -/
@[simp, scoped grind =]
theorem card_mapEdgesEmb (f : V₁ ↪ V₂) (M : Finset (CompleteEdge V₁)) :
    (mapEdgesEmb f M).card = M.card :=
  Finset.card_map _

/-- Membership in `mapEdges e M`. -/
theorem mem_mapEdges_iff {e : V₁ ≃ V₂} {M : Finset (CompleteEdge V₁)} {a : CompleteEdge V₂} :
    a ∈ mapEdges e M ↔ ∃ a' ∈ M, Sym2.map e a'.val = a.val :=
  mem_mapEdgesEmb_iff

/-- `mkEdge` membership under `mapEdges e`. -/
@[simp, scoped grind =]
theorem mkEdge_mem_mapEdges_iff {e : V₁ ≃ V₂} {M : Finset (CompleteEdge V₁)}
    {u v : V₁} (h : u ≠ v) :
    mkEdge (e.injective.ne h) ∈ mapEdges e M ↔ mkEdge h ∈ M :=
  mkEdge_mem_mapEdgesEmb_iff h

/-- `mapEdges` along `Equiv.refl` is the identity. -/
@[simp, scoped grind =]
theorem mapEdges_refl (M : Finset (CompleteEdge V)) : mapEdges (Equiv.refl V) M = M := by
  ext a
  simp only [mem_mapEdges_iff, Equiv.coe_refl, Sym2.map_id, id_eq]
  exact ⟨fun ⟨a', ha', h⟩ => Subtype.ext h ▸ ha', fun ha => ⟨a, ha, rfl⟩⟩

/-- `mapEdges` composes functorially along `Equiv.trans`. -/
@[simp, scoped grind =]
theorem mapEdges_trans (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃) (M : Finset (CompleteEdge V₁)) :
    mapEdges (e₁.trans e₂) M = mapEdges e₂ (mapEdges e₁ M) := by
  ext a
  simp only [mem_mapEdges_iff, Equiv.coe_trans, ← Sym2.map_map]
  exact ⟨fun ⟨a', ha', h⟩ =>
      ⟨(SimpleGraph.Embedding.completeGraph e₁.toEmbedding).mapEdgeSet a', ⟨a', ha', rfl⟩, h⟩,
    fun ⟨_, ⟨a', ha', hb⟩, h⟩ => ⟨a', ha', hb.symm ▸ h⟩⟩

/-- `mapEdges e.symm` is the left inverse of `mapEdges e`. -/
@[simp, scoped grind =]
theorem mapEdges_symm_mapEdges (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₁)) :
    mapEdges e.symm (mapEdges e M) = M := by
  rw [← mapEdges_trans, Equiv.self_trans_symm, mapEdges_refl]

/-- `mapEdges e` is the right inverse of `mapEdges e.symm`. -/
@[simp, scoped grind =]
theorem mapEdges_mapEdges_symm (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₂)) :
    mapEdges e (mapEdges e.symm M) = M := by
  rw [← mapEdges_trans, Equiv.symm_trans_self, mapEdges_refl]

/-- `mapEdges` preserves cardinality. -/
@[simp, scoped grind =]
theorem card_mapEdges (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₁)) :
    (mapEdges e M).card = M.card :=
  card_mapEdgesEmb _ _

/-- `mapEdges` commutes with finset intersection. -/
@[simp, scoped grind =]
theorem mapEdges_inter [DecidableEq V₁] [DecidableEq V₂] (e : V₁ ≃ V₂)
    (M₁ M₂ : Finset (CompleteEdge V₁)) :
    mapEdges e (M₁ ∩ M₂) = mapEdges e M₁ ∩ mapEdges e M₂ :=
  Finset.map_inter M₁ M₂

/-- `mapEdges` preserves subset inclusion. -/
theorem mapEdges_subset_iff {e : V₁ ≃ V₂} {M₁ M₂ : Finset (CompleteEdge V₁)} :
    mapEdges e M₁ ⊆ mapEdges e M₂ ↔ M₁ ⊆ M₂ :=
  Finset.map_subset_map

/-- `mapEdges` is injective on edge sets. -/
theorem mapEdges_injective (e : V₁ ≃ V₂) : Function.Injective (mapEdges e) :=
  Function.LeftInverse.injective (mapEdges_symm_mapEdges e)

private theorem mapEdges_eq_of_mkEdge_iff (e : V₁ ≃ V₂) (S₁ : Finset (CompleteEdge V₁))
    (S₂ : Finset (CompleteEdge V₂))
    (h : ∀ {u v : V₁} (huv : u ≠ v), mkEdge huv ∈ S₁ ↔ mkEdge (e.injective.ne huv) ∈ S₂) :
    mapEdges e S₁ = S₂ := by
  ext a
  induction a using CompleteEdge.ind with
  | h x y hxy =>
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    have hmk : mkEdge hxy = mkEdge (e.injective.ne hne) := Subtype.ext (by simp [mkEdge])
    rw [hmk, mkEdge_mem_mapEdges_iff]
    exact h hne

/-- The cut `δ(U)`: edges of `K_V` with exactly one endpoint in `U`. -/
def cutEdges [Fintype V] [DecidableEq V] (U : Finset V) : Finset (CompleteEdge V) :=
  Finset.univ.filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u ∈ U) ≠ (v ∈ U)), fun _ _ => by simp [iff_comm]⟩ e.val = true

/-- The internal edge set `E(U)`: edges of `K_V` with both endpoints in `U`. -/
def internalEdges [DecidableEq V] (U : Finset V) : Finset (CompleteEdge V) :=
  U.offDiag.attach.image fun p => mkEdge (Finset.mem_offDiag.1 p.prop).2.2

/-- `mkEdge h` lies in `cutEdges U` iff its endpoints lie on opposite sides of `U`. -/
@[simp, scoped grind =]
theorem mkEdge_mem_cutEdges_iff [Fintype V] [DecidableEq V] {U : Finset V} {u v : V} (h : u ≠ v) :
    mkEdge h ∈ cutEdges U ↔ (u ∈ U) ≠ (v ∈ U) := by
  simp [cutEdges, mkEdge]

/-- Membership characterization for `cutEdges U`. -/
theorem mem_cutEdges_iff [Fintype V] [DecidableEq V] {U : Finset V} {e : CompleteEdge V} :
    e ∈ cutEdges U ↔ ∃ u ∈ U, ∃ v ∉ U, e.val = s(u, v) := by
  induction e using CompleteEdge.ind with
  | h a b hab =>
    rw [mkEdge_mem_cutEdges_iff, mkEdge_val]
    refine ⟨fun h => ?_, fun ⟨u, hu, v, hv, h⟩ => ?_⟩
    · by_cases ha : a ∈ U
      · exact ⟨a, ha, b, fun hb => h (by simp [ha, hb]), rfl⟩
      · exact ⟨b, by_contra fun hb => h (by simp [ha, hb]), a, ha, Sym2.eq_swap⟩
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu, hv]

/-- Taking the complement of `U` preserves `cutEdges`. -/
@[simp, scoped grind =]
theorem cutEdges_compl [Fintype V] [DecidableEq V] (U : Finset V) :
    cutEdges (Finset.univ \ U) = cutEdges U := by
  ext e
  induction e using CompleteEdge.ind with
  | h u v huv =>
    simp only [mkEdge_mem_cutEdges_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

/-- `mkEdge h` lies in `internalEdges U` iff both endpoints lie in `U`. -/
@[simp, scoped grind =]
theorem mkEdge_mem_internalEdges_iff [DecidableEq V] {U : Finset V}
    {u v : V} (h : u ≠ v) :
    mkEdge h ∈ internalEdges U ↔ u ∈ U ∧ v ∈ U := by
  simp only [internalEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨p, hp, heq⟩ => ?_, fun ⟨hu, hv⟩ =>
    ⟨(u, v), Finset.mem_offDiag.2 ⟨hu, hv, h⟩, rfl⟩⟩
  obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.1 hp
  rcases (mkEdge_eq_iff _ _).1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- Membership characterization for `internalEdges U`. -/
theorem mem_internalEdges_iff [DecidableEq V] {U : Finset V} {e : CompleteEdge V} :
    e ∈ internalEdges U ↔ ∀ v ∈ e.val, v ∈ U := by
  induction e using CompleteEdge.ind with
  | h u v huv => simp

/-- `internalEdges` is monotone in the vertex set. -/
theorem internalEdges_mono [DecidableEq V] {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    internalEdges U₁ ⊆ internalEdges U₂ := fun _ he =>
  mem_internalEdges_iff.2 fun v hv => h (mem_internalEdges_iff.1 he v hv)

/-- `cutEdges U` and `internalEdges U` are disjoint. -/
theorem disjoint_cutEdges_internalEdges [Fintype V] [DecidableEq V] (U : Finset V) :
    Disjoint (cutEdges U) (internalEdges U) := by
  rw [Finset.disjoint_left]
  intro e hcut hint
  obtain ⟨u, _, v, hv, he⟩ := mem_cutEdges_iff.1 hcut
  exact hv (mem_internalEdges_iff.1 hint v (he ▸ Sym2.mem_mk_right u v))

/-- `mapEdges e` transports `cutEdges U` to `cutEdges (U.map e.toEmbedding)`. -/
@[simp, scoped grind =]
theorem mapEdges_cutEdges [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (U : Finset V₁) :
    mapEdges e (cutEdges U) = cutEdges (U.map e.toEmbedding) :=
  mapEdges_eq_of_mkEdge_iff e _ _ fun _ => by simp

/-- `mapEdges e` transports `internalEdges U` to `internalEdges (U.map e.toEmbedding)`. -/
@[simp, scoped grind =]
theorem mapEdges_internalEdges [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (U : Finset V₁) :
    mapEdges e (internalEdges U) = internalEdges (U.map e.toEmbedding) :=
  mapEdges_eq_of_mkEdge_iff e _ _ fun _ => by simp

/-- The set `V(M)` of vertices incident to at least one edge of `M`. -/
def incidentVertices [DecidableEq V] (M : Finset (CompleteEdge V)) : Finset V :=
  M.biUnion fun e => e.val.toFinset

/-- Membership characterization for `incidentVertices M`. -/
@[simp, scoped grind =]
theorem mem_incidentVertices_iff [DecidableEq V] {M : Finset (CompleteEdge V)} {v : V} :
    v ∈ incidentVertices M ↔ ∃ e ∈ M, v ∈ e.val := by
  simp [incidentVertices, Sym2.mem_toFinset]

/-- `incidentVertices` commutes with union. -/
@[simp, scoped grind =]
theorem incidentVertices_union [DecidableEq V] (M₁ M₂ : Finset (CompleteEdge V)) :
    incidentVertices (M₁ ∪ M₂) = incidentVertices M₁ ∪ incidentVertices M₂ :=
  Finset.union_biUnion

/-- `incidentVertices` of edges transported by `mapEdgesEmb`. -/
@[simp, scoped grind =]
theorem incidentVertices_mapEdgesEmb [DecidableEq V₁] [DecidableEq V₂]
    (f : V₁ ↪ V₂) (M : Finset (CompleteEdge V₁)) :
    incidentVertices (mapEdgesEmb f M) = (incidentVertices M).map f := by
  ext w
  simp only [mem_incidentVertices_iff, mem_mapEdgesEmb_iff, Finset.mem_map]
  exact ⟨fun ⟨_, ⟨e', he', hval⟩, hw⟩ =>
      let ⟨v, hv, hvw⟩ := Sym2.mem_map.1 (hval ▸ hw)
      ⟨v, ⟨e', he', hv⟩, hvw⟩,
    fun ⟨v, ⟨e', he', hv⟩, hvw⟩ =>
      ⟨(SimpleGraph.Embedding.completeGraph f).mapEdgeSet e', ⟨e', he', rfl⟩,
        Sym2.mem_map.2 ⟨v, hv, hvw⟩⟩⟩

/-- `incidentVertices` of edges transported by `mapEdges`. -/
@[simp, scoped grind =]
theorem incidentVertices_mapEdges [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₁)) :
    incidentVertices (mapEdges e M) = (incidentVertices M).map e.toEmbedding :=
  incidentVertices_mapEdgesEmb e.toEmbedding M

end Edges

section Matchings

variable {V V₁ V₂ : Type*}

/-- `M` is a **matching** in `K_V`: distinct edges in `M` share no vertex. -/
def IsMatching (M : Finset (CompleteEdge V)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v, v ∈ e₁.val → v ∈ e₂.val → e₁ = e₂

/-- `M` is a **perfect matching** in `K_V`: a matching covering every vertex of `V`. -/
def IsPerfectMatching (M : Finset (CompleteEdge V)) : Prop :=
  IsMatching M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e.val

/-- Unfolding lemma for `IsMatching`. -/
theorem isMatching_iff {M : Finset (CompleteEdge V)} :
    IsMatching M ↔ ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v, v ∈ e₁.val → v ∈ e₂.val → e₁ = e₂ := by rfl

/-- Unfolding lemma for `IsPerfectMatching`. -/
theorem isPerfectMatching_iff {M : Finset (CompleteEdge V)} :
    IsPerfectMatching M ↔ IsMatching M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e.val := by rfl

/-- Two edges in a matching sharing a vertex coincide. -/
theorem IsMatching.eq_of_mem {M : Finset (CompleteEdge V)} (hM : IsMatching M)
    {e₁ e₂ : CompleteEdge V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) {v : V}
    (hv₁ : v ∈ e₁.val) (hv₂ : v ∈ e₂.val) : e₁ = e₂ :=
  hM e₁ h₁ e₂ h₂ v hv₁ hv₂

/-- The empty edge set is a matching. -/
@[simp]
theorem isMatching_empty : IsMatching (∅ : Finset (CompleteEdge V)) := fun _ h =>
  (Finset.notMem_empty _ h).elim

/-- Every subset of a matching is a matching. -/
theorem IsMatching.subset {M₁ M₂ : Finset (CompleteEdge V)} (hsub : M₁ ⊆ M₂)
    (hM : IsMatching M₂) : IsMatching M₁ := fun e₁ h₁ e₂ h₂ v hv₁ hv₂ =>
  hM e₁ (hsub h₁) e₂ (hsub h₂) v hv₁ hv₂

/-- Every perfect matching is a matching. -/
theorem IsPerfectMatching.isMatching {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) :
    IsMatching M := hM.1

/-- Every vertex is covered by a unique edge of a perfect matching. -/
theorem IsPerfectMatching.existsUnique_mem {M : Finset (CompleteEdge V)}
    (hM : IsPerfectMatching M) (v : V) : ∃! e, e ∈ M ∧ v ∈ e.val := by
  obtain ⟨e, he, hv⟩ := hM.2 v
  exact ⟨e, ⟨he, hv⟩, fun e' ⟨he', hv'⟩ => hM.1 e' he' e he v hv' hv⟩

/-- Distinct edges in a matching have disjoint endpoint sets. -/
theorem IsMatching.pairwiseDisjoint_toFinset [DecidableEq V] {M : Finset (CompleteEdge V)}
    (hM : IsMatching M) : (M : Set (CompleteEdge V)).PairwiseDisjoint fun e => e.val.toFinset := by
  intro e₁ h₁ e₂ h₂ hne
  exact Finset.disjoint_left.2 fun v hv₁ hv₂ =>
    hne (hM e₁ h₁ e₂ h₂ v (Sym2.mem_toFinset.1 hv₁) (Sym2.mem_toFinset.1 hv₂))

/-- The number of vertices covered by a matching `M` is `2 * M.card`. -/
theorem IsMatching.card_incidentVertices [DecidableEq V] {M : Finset (CompleteEdge V)}
    (hM : IsMatching M) : (incidentVertices M).card = 2 * M.card := by
  rw [incidentVertices, Finset.card_biUnion hM.pairwiseDisjoint_toFinset]
  simp [mul_comm]

/-- Any matching on a finite vertex set `V` satisfies `2 * M.card ≤ |V|`. -/
theorem IsMatching.two_mul_card_le [Fintype V] {M : Finset (CompleteEdge V)} (hM : IsMatching M) :
    2 * M.card ≤ Fintype.card V := by
  classical
  rw [← hM.card_incidentVertices]
  exact Finset.card_le_univ _

/-- Union of two matchings with disjoint incident vertex sets is a matching. -/
theorem IsMatching.union [DecidableEq V] {M₁ M₂ : Finset (CompleteEdge V)}
    (h₁ : IsMatching M₁) (h₂ : IsMatching M₂)
    (hdisj : Disjoint (incidentVertices M₁) (incidentVertices M₂)) :
    IsMatching (M₁ ∪ M₂) := by
  intro e₁ he₁ e₂ he₂ v hv₁ hv₂
  rcases Finset.mem_union.1 he₁ with h1 | h1 <;> rcases Finset.mem_union.1 he₂ with h2 | h2
  · exact h₁ e₁ h1 e₂ h2 v hv₁ hv₂
  · exact (Finset.disjoint_left.1 hdisj (mem_incidentVertices_iff.2 ⟨e₁, h1, hv₁⟩)
      (mem_incidentVertices_iff.2 ⟨e₂, h2, hv₂⟩)).elim
  · exact (Finset.disjoint_left.1 hdisj (mem_incidentVertices_iff.2 ⟨e₂, h2, hv₂⟩)
      (mem_incidentVertices_iff.2 ⟨e₁, h1, hv₁⟩)).elim
  · exact h₂ e₁ h1 e₂ h2 v hv₁ hv₂

/-- A perfect matching covers every vertex: `incidentVertices M = univ`. -/
@[simp]
theorem IsPerfectMatching.incidentVertices_eq_univ [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) :
    incidentVertices M = Finset.univ := by
  ext v
  simp [mem_incidentVertices_iff, hM.2 v]

/-- Every perfect matching on `V` has `2 * M.card = |V|`. -/
theorem IsPerfectMatching.two_mul_card [Fintype V] {M : Finset (CompleteEdge V)}
    (hM : IsPerfectMatching M) : 2 * M.card = Fintype.card V := by
  classical
  rw [← hM.1.card_incidentVertices, hM.incidentVertices_eq_univ, Finset.card_univ]

/-- If `K_V` has a perfect matching, then `|V|` is even. -/
theorem IsPerfectMatching.even_card [Fintype V] {M : Finset (CompleteEdge V)}
    (hM : IsPerfectMatching M) : Even (Fintype.card V) := by
  have := hM.two_mul_card
  exact ⟨M.card, by omega⟩

/-- A matching is perfect iff `2 * M.card = |V|`. -/
theorem isPerfectMatching_iff_isMatching_and_two_mul_card [Fintype V]
    {M : Finset (CompleteEdge V)} :
    IsPerfectMatching M ↔ IsMatching M ∧ 2 * M.card = Fintype.card V := by
  classical
  refine ⟨fun h => ⟨h.1, h.two_mul_card⟩, fun ⟨hM, hcard⟩ => ⟨hM, fun v => ?_⟩⟩
  have huniv : incidentVertices M = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hM.card_incidentVertices, hcard])
  exact mem_incidentVertices_iff.1 (huniv ▸ Finset.mem_univ v)

/-- `mapEdgesEmb` preserves `IsMatching`. -/
theorem isMatching_mapEdgesEmb_iff {f : V₁ ↪ V₂} {M : Finset (CompleteEdge V₁)} :
    IsMatching (mapEdgesEmb f M) ↔ IsMatching M := by
  constructor
  · intro hM e₁ h₁ e₂ h₂ v hv₁ hv₂
    let emb := (SimpleGraph.Embedding.completeGraph f).mapEdgeSet
    have heq := hM (emb e₁) (Finset.mem_map_of_mem emb h₁)
      (emb e₂) (Finset.mem_map_of_mem emb h₂) (f v)
      (Sym2.mem_map.2 ⟨v, hv₁, rfl⟩) (Sym2.mem_map.2 ⟨v, hv₂, rfl⟩)
    exact emb.injective heq
  · intro hM e₁ h₁ e₂ h₂ w hw₁ hw₂
    obtain ⟨a₁, ha₁, hval₁⟩ := mem_mapEdgesEmb_iff.1 h₁
    obtain ⟨a₂, ha₂, hval₂⟩ := mem_mapEdgesEmb_iff.1 h₂
    obtain ⟨u₁, hu₁, heq₁⟩ := Sym2.mem_map.1 (hval₁ ▸ hw₁)
    obtain ⟨u₂, hu₂, heq₂⟩ := Sym2.mem_map.1 (hval₂ ▸ hw₂)
    obtain rfl : u₂ = u₁ := f.injective (heq₂.trans heq₁.symm)
    have ha := hM a₁ ha₁ a₂ ha₂ u₂ hu₁ hu₂
    exact Subtype.ext (hval₁.symm.trans ((congrArg (fun x => Sym2.map f x.val) ha).trans hval₂))

/-- `mapEdges` preserves `IsMatching`. -/
@[simp, scoped grind =]
theorem isMatching_mapEdges_iff {e : V₁ ≃ V₂} {M : Finset (CompleteEdge V₁)} :
    IsMatching (mapEdges e M) ↔ IsMatching M :=
  isMatching_mapEdgesEmb_iff

/-- `mapEdges` preserves `IsPerfectMatching`. -/
@[simp, scoped grind =]
theorem isPerfectMatching_mapEdges_iff {e : V₁ ≃ V₂} {M : Finset (CompleteEdge V₁)} :
    IsPerfectMatching (mapEdges e M) ↔ IsPerfectMatching M := by
  refine and_congr isMatching_mapEdges_iff ⟨fun h v => ?_, fun h w => ?_⟩
  · obtain ⟨a, ha, hv⟩ := h (e v)
    obtain ⟨a', ha', hval⟩ := mem_mapEdges_iff.1 ha
    obtain ⟨v', hv', hv'eq⟩ := Sym2.mem_map.1 (hval ▸ hv)
    exact ⟨a', ha', e.injective hv'eq ▸ hv'⟩
  · obtain ⟨a', ha', hv⟩ := h (e.symm w)
    refine ⟨(SimpleGraph.Embedding.completeGraph e.toEmbedding).mapEdgeSet a',
      mem_mapEdges_iff.2 ⟨a', ha', rfl⟩, Sym2.mem_map.2 ⟨e.symm w, hv, e.apply_symm_apply w⟩⟩

private theorem card_toFinset_inter_eq [Fintype V] [DecidableEq V] (U : Finset V)
    (e : CompleteEdge V) :
    (e.val.toFinset ∩ U).card =
      (if e ∈ internalEdges U then 2 else 0) + (if e ∈ cutEdges U then 1 else 0) := by
  induction e using CompleteEdge.ind with
  | h u v huv =>
    have hto : (mkEdge huv).val.toFinset = {u, v} := by
      ext w
      simp [Sym2.mem_toFinset]
    rw [hto]
    simp only [mkEdge_mem_internalEdges_iff, mkEdge_mem_cutEdges_iff]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · have : ({u, v} : Finset V) ∩ U = {u, v} := by
        ext w
        simp [hu, hv]
      simp [hu, hv, this, Finset.card_pair huv]
    · have : ({u, v} : Finset V) ∩ U = {u} := by
        ext w
        simp [hu, hv]
      simp [hu, hv, this]
    · have : ({u, v} : Finset V) ∩ U = {v} := by
        ext w
        simp [hu, hv]
      simp [hu, hv, this]
    · have : ({u, v} : Finset V) ∩ U = ∅ := by
        ext w
        simp [hu, hv]
      simp [hu, hv, this]

private theorem card_biUnion_inter_eq_two_mul_internal_add_cut [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsMatching M) (U : Finset V) :
    (M.biUnion fun e => e.val.toFinset ∩ U).card =
      2 * (M ∩ internalEdges U).card + (M ∩ cutEdges U).card := by
  have hdisj : (M : Set (CompleteEdge V)).PairwiseDisjoint fun e => e.val.toFinset ∩ U :=
    fun _ h₁ _ h₂ hne =>
      (hM.pairwiseDisjoint_toFinset h₁ h₂ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
  calc (M.biUnion fun e => e.val.toFinset ∩ U).card
      = ∑ e ∈ M, (e.val.toFinset ∩ U).card := Finset.card_biUnion hdisj
    _ = ∑ e ∈ M, ((if e ∈ internalEdges U then 2 else 0) + (if e ∈ cutEdges U then 1 else 0)) :=
          Finset.sum_congr rfl fun e _ => card_toFinset_inter_eq U e
    _ = 2 * (M ∩ internalEdges U).card + (M ∩ cutEdges U).card := by
          rw [Finset.sum_add_distrib]
          simp [mul_comm]

/-- **Exact parity identity** for a perfect matching `M` and vertex subset `U`:
`|U| = 2 * |M ∩ E(U)| + |M ∩ δ(U)|` [Edmonds1965]. -/
theorem IsPerfectMatching.card_eq_two_mul_internal_add_cut [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) (U : Finset V) :
    U.card = 2 * (M ∩ internalEdges U).card + (M ∩ cutEdges U).card := by
  have hpart : U = M.biUnion fun e => e.val.toFinset ∩ U := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter, Sym2.mem_toFinset]
    exact ⟨fun hv =>
        let ⟨e, he, hve⟩ := hM.2 v
        ⟨e, he, hve, hv⟩,
      fun ⟨_, _, _, hv⟩ => hv⟩
  conv_lhs => rw [hpart]
  exact card_biUnion_inter_eq_two_mul_internal_add_cut hM.1 U

/-- For any perfect matching `M` and odd vertex set `U`, `|M ∩ δ(U)|` is odd. -/
theorem IsPerfectMatching.odd_card_cut [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) {U : Finset V} (hU : Odd U.card) :
    Odd (M ∩ cutEdges U).card := by
  have hid := hM.card_eq_two_mul_internal_add_cut U
  obtain ⟨r, hr⟩ := hU
  exact ⟨r - (M ∩ internalEdges U).card, by omega⟩

/-- **Edmonds odd-cut lower bound**: every perfect matching `M` crosses every odd subset `U` in at
least one edge (`1 ≤ |M ∩ δ(U)|`) [Edmonds1965]. -/
theorem IsPerfectMatching.one_le_card_cut [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) {U : Finset V} (hU : Odd U.card) :
    1 ≤ (M ∩ cutEdges U).card := by
  obtain ⟨k, hk⟩ := hM.odd_card_cut hU
  omega

/-- For any matching `M`, the number of edges crossing `U` is at most `|U|`. -/
theorem IsMatching.card_cut_le_card_set [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsMatching M) (U : Finset V) :
    (M ∩ cutEdges U).card ≤ U.card := by
  have hsub : (M.biUnion fun e => e.val.toFinset ∩ U) ⊆ U :=
    Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right
  have hcard := card_biUnion_inter_eq_two_mul_internal_add_cut hM U
  have hle := Finset.card_le_card hsub
  omega

/-- For any matching `M`, the number of edges crossing `U` is at most `|V|`. -/
theorem IsMatching.card_cut_le_card [Fintype V] [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsMatching M) (U : Finset V) :
    (M ∩ cutEdges U).card ≤ Fintype.card V :=
  (hM.card_cut_le_card_set U).trans (Finset.card_le_univ U)

private def canonicalPerfectMatching (k : ℕ) : Finset (CompleteEdge (Fin (2 * k))) :=
  Finset.univ.image fun i : Fin k =>
    mkEdge (u := ⟨2 * i.val, by omega⟩) (v := ⟨2 * i.val + 1, by omega⟩)
      (by simp [Fin.ext_iff])

private theorem isPerfectMatching_canonical (k : ℕ) :
    IsPerfectMatching (canonicalPerfectMatching k) := by
  constructor
  · intro e₁ h₁ e₂ h₂ v hv₁ hv₂
    simp only [canonicalPerfectMatching, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨i₁, rfl⟩ := h₁
    obtain ⟨i₂, rfl⟩ := h₂
    simp only [mem_mkEdge_iff, Fin.ext_iff] at hv₁ hv₂
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    rfl
  · intro v
    refine ⟨mkEdge (u := ⟨2 * (v.val / 2), by omega⟩) (v := ⟨2 * (v.val / 2) + 1, by omega⟩)
      (by simp [Fin.ext_iff]),
      Finset.mem_image.2 ⟨⟨v.val / 2, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    simp only [mem_mkEdge_iff, Fin.ext_iff]
    omega

/-- Every finite set `V` of even cardinality admits a perfect matching. -/
theorem exists_isPerfectMatching_of_even_card [Fintype V] (hV : Even (Fintype.card V)) :
    ∃ M : Finset (CompleteEdge V), IsPerfectMatching M := by
  obtain ⟨k, hk⟩ := hV
  have hcard : Fintype.card (Fin (2 * k)) = Fintype.card V := by
    rw [Fintype.card_fin]
    omega
  let e : Fin (2 * k) ≃ V := Fintype.equivOfCardEq hcard
  exact ⟨mapEdges e (canonicalPerfectMatching k),
    isPerfectMatching_mapEdges_iff.2 (isPerfectMatching_canonical k)⟩

/-- Every even-cardinality subset `S ⊆ V` admits a matching inside `E(S)` covering exactly `S`. -/
theorem exists_isMatching_incidentVertices_eq [DecidableEq V] {S : Finset V}
    (hS : Even S.card) :
    ∃ M : Finset (CompleteEdge V), IsMatching M ∧ M ⊆ internalEdges S ∧
      incidentVertices M = S := by
  have heven : Even (Fintype.card {v : V // v ∈ S}) := by simpa [Fintype.card_coe] using hS
  obtain ⟨M₀, hM₀⟩ := exists_isPerfectMatching_of_even_card heven
  let M := mapEdgesEmb (Function.Embedding.subtype fun v : V => v ∈ S) M₀
  refine ⟨M, isMatching_mapEdgesEmb_iff.2 hM₀.1, ?_, ?_⟩
  · intro e he
    obtain ⟨e', _, hval⟩ := mem_mapEdgesEmb_iff.1 he
    rw [mem_internalEdges_iff, ← hval]
    intro v hv
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := Sym2.mem_map.1 hv
    exact hu
  · rw [incidentVertices_mapEdgesEmb, hM₀.incidentVertices_eq_univ]
    ext v
    simp

/-- Any finite vertex set `V` of even cardinality `≥ 4` admits two distinct perfect matchings. -/
theorem exists_two_isPerfectMatching_of_even_card [Fintype V] (hV : Even (Fintype.card V))
    (h4 : 4 ≤ Fintype.card V) :
    ∃ M₁ M₂ : Finset (CompleteEdge V), IsPerfectMatching M₁ ∧ IsPerfectMatching M₂ ∧ M₁ ≠ M₂ := by
  obtain ⟨k, hk⟩ := hV
  have hk2 : 2 ≤ k := by omega
  have hcard : Fintype.card (Fin (2 * k)) = Fintype.card V := by
    rw [Fintype.card_fin]
    omega
  let e : Fin (2 * k) ≃ V := Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm (Fin (2 * k)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  refine ⟨mapEdges e (canonicalPerfectMatching k),
    mapEdges (σ.trans e) (canonicalPerfectMatching k),
    isPerfectMatching_mapEdges_iff.2 (isPerfectMatching_canonical k),
    isPerfectMatching_mapEdges_iff.2 (isPerfectMatching_canonical k), fun h => ?_⟩
  have hcanon : canonicalPerfectMatching k = mapEdges σ (canonicalPerfectMatching k) :=
    mapEdges_injective e (by simpa [mapEdges_trans] using h)
  have h02 : mkEdge (u := (⟨0, by omega⟩ : Fin (2 * k))) (v := ⟨2, by omega⟩)
      (by simp [Fin.ext_iff]) ∈ canonicalPerfectMatching k := by
    have h01 : mkEdge (u := (⟨0, by omega⟩ : Fin (2 * k))) (v := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]) ∈ mapEdges σ (canonicalPerfectMatching k) :=
      hcanon ▸ Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hσ2 : σ ⟨2, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
    have h02ne : (⟨0, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hmk : mkEdge (u := (⟨0, by omega⟩ : Fin (2 * k))) (v := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]) = mkEdge (σ.injective.ne h02ne) :=
      Subtype.ext (by simp [mkEdge, hσ0, hσ2])
    exact (mkEdge_mem_mapEdges_iff h02ne).1 (hmk ▸ h01)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h02
  simp only [mkEdge_eq_iff, Fin.ext_iff] at hi
  omega

/-- On a 2-vertex set, any two perfect matchings coincide. -/
theorem IsPerfectMatching.subsingleton_of_card_eq_two [Fintype V] (hV : Fintype.card V = 2)
    {M₁ M₂ : Finset (CompleteEdge V)} (h₁ : IsPerfectMatching M₁) (h₂ : IsPerfectMatching M₂) :
    M₁ = M₂ := by
  have h2m1 := h₁.two_mul_card
  have h2m2 := h₂.two_mul_card
  have hc1 : M₁.card = 1 := by omega
  have hc2 : M₂.card = 1 := by omega
  obtain ⟨e₁, rfl⟩ := Finset.card_eq_one.1 hc1
  obtain ⟨e₂, rfl⟩ := Finset.card_eq_one.1 hc2
  classical
  have hto1 : e₁.val.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [e₁.card_toFinset, hV])
  congr 1
  induction e₁ using CompleteEdge.ind with
  | h u₁ v₁ h1 =>
    induction e₂ using CompleteEdge.ind with
    | h u₂ v₂ h2 =>
      have hu₂ : u₂ ∈ s(u₁, v₁) := Sym2.mem_toFinset.1 (hto1 ▸ Finset.mem_univ u₂)
      have hv₂ : v₂ ∈ s(u₁, v₁) := Sym2.mem_toFinset.1 (hto1 ▸ Finset.mem_univ v₂)
      simp only [Sym2.mem_iff] at hu₂ hv₂
      apply Subtype.ext
      rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact (h2 rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h2 rfl).elim

end Matchings

section Polytopes

variable (K : Type*) [Semiring K] {V : Type*} [DecidableEq V]

/-- Characteristic vector `χ_M ∈ K^{E(K_V)}` of an edge set `M`. -/
def matchingVertex (M : Finset (CompleteEdge V)) : CompleteEdge V → K :=
  fun e => if e ∈ M then 1 else 0

/-- Evaluation of `matchingVertex K M` at an edge `e`. -/
@[simp, scoped grind =]
theorem matchingVertex_apply (M : Finset (CompleteEdge V)) (e : CompleteEdge V) :
    matchingVertex K M e = if e ∈ M then 1 else 0 := by rfl

/-- `matchingVertex K` is injective when `K` is nontrivial. -/
theorem matchingVertex_injective [Nontrivial K] :
    Function.Injective (matchingVertex K (V := V)) := by
  intro M₁ M₂ h
  ext e
  have he := congrFun h e
  simp only [matchingVertex_apply] at he
  by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp [h1, h2] at he ⊢

/-- The dot product of two edge characteristic vectors counts their common edges. -/
@[simp, scoped grind =]
theorem matchingVertex_dotProduct_matchingVertex [Fintype V]
    (M₁ M₂ : Finset (CompleteEdge V)) :
    matchingVertex K M₁ ⬝ᵥ matchingVertex K M₂ = ((M₁ ∩ M₂).card : K) := by
  have hterm (e : CompleteEdge V) :
      matchingVertex K M₁ e * matchingVertex K M₂ e = if e ∈ M₁ ∩ M₂ then 1 else 0 := by
    simp only [matchingVertex_apply, Finset.mem_inter]
    by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp [h1, h2]
  calc matchingVertex K M₁ ⬝ᵥ matchingVertex K M₂
      = ∑ e, if e ∈ M₁ ∩ M₂ then (1 : K) else 0 := Finset.sum_congr rfl fun e _ => hterm e
    _ = ((M₁ ∩ M₂).card : K) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The **perfect matching polytope** `P_PM(V)` in `K_V` [Edmonds1965]. -/
def perfectMatchingPolytope [PartialOrder K] (V : Type*) [DecidableEq V] :
    Set (CompleteEdge V → K) :=
  convexHull K (Set.range fun M : {M : Finset (CompleteEdge V) // IsPerfectMatching M} =>
    matchingVertex K M.val)

/-- The **matching polytope** `P_M(V)` in `K_V` [Edmonds1965]. -/
def matchingPolytope [PartialOrder K] (V : Type*) [DecidableEq V] :
    Set (CompleteEdge V → K) :=
  convexHull K (Set.range fun M : {M : Finset (CompleteEdge V) // IsMatching M} =>
    matchingVertex K M.val)

/-- Unfolding lemma for `perfectMatchingPolytope K V`. -/
theorem perfectMatchingPolytope_eq_convexHull [PartialOrder K] (V : Type*) [DecidableEq V] :
    perfectMatchingPolytope K V =
      convexHull K (Set.range fun M : {M : Finset (CompleteEdge V) // IsPerfectMatching M} =>
        matchingVertex K M.val) := by rfl

/-- Unfolding lemma for `matchingPolytope K V`. -/
theorem matchingPolytope_eq_convexHull [PartialOrder K] (V : Type*) [DecidableEq V] :
    matchingPolytope K V =
      convexHull K (Set.range fun M : {M : Finset (CompleteEdge V) // IsMatching M} =>
        matchingVertex K M.val) := by rfl

/-- Every perfect matching vertex belongs to `perfectMatchingPolytope K V`. -/
theorem matchingVertex_mem_perfectMatchingPolytope [PartialOrder K]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) :
    matchingVertex K M ∈ perfectMatchingPolytope K V :=
  subset_convexHull K _ ⟨⟨M, hM⟩, rfl⟩

/-- Every matching vertex belongs to `matchingPolytope K V`. -/
theorem matchingVertex_mem_matchingPolytope [PartialOrder K]
    {M : Finset (CompleteEdge V)} (hM : IsMatching M) :
    matchingVertex K M ∈ matchingPolytope K V :=
  subset_convexHull K _ ⟨⟨M, hM⟩, rfl⟩

/-- On an odd number of vertices, `perfectMatchingPolytope K V` is empty. -/
theorem perfectMatchingPolytope_eq_empty_of_odd_card [PartialOrder K] [Fintype V]
    (hV : Odd (Fintype.card V)) : perfectMatchingPolytope K V = ∅ := by
  have : IsEmpty {M : Finset (CompleteEdge V) // IsPerfectMatching M} :=
    ⟨fun ⟨_, hM⟩ => (Nat.not_even_iff_odd.2 hV) hM.even_card⟩
  rw [perfectMatchingPolytope, Set.range_eq_empty, convexHull_empty]

/-- On a 2-vertex set, `perfectMatchingPolytope K V` is a singleton (dimension `0`). -/
theorem perfectMatchingPolytope_subsingleton_of_card_eq_two [PartialOrder K] [Fintype V]
    (hV : Fintype.card V = 2) : (perfectMatchingPolytope K V).Subsingleton := by
  have hsub : (Set.range fun M : {M : Finset (CompleteEdge V) // IsPerfectMatching M} =>
      matchingVertex K M.val).Subsingleton := by
    rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
    exact congrArg (matchingVertex K) (M₁.prop.subsingleton_of_card_eq_two hV M₂.prop)
  rw [perfectMatchingPolytope, hsub.convex.convexHull_eq]
  exact hsub

/-- For even `|V| ≥ 4`, `perfectMatchingPolytope K V` is nontrivial (`dim ≥ 1`). -/
theorem perfectMatchingPolytope_nontrivial [PartialOrder K] [Nontrivial K] [Fintype V]
    (hV : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V) :
    (perfectMatchingPolytope K V).Nontrivial := by
  obtain ⟨M₁, M₂, h₁, h₂, hne⟩ := exists_two_isPerfectMatching_of_even_card hV h4
  exact ⟨matchingVertex K M₁, matchingVertex_mem_perfectMatchingPolytope K h₁,
    matchingVertex K M₂, matchingVertex_mem_perfectMatchingPolytope K h₂,
    fun h => hne (matchingVertex_injective K h)⟩

/-- For `|V| ≥ 2`, `matchingPolytope K V` is nontrivial (`dim ≥ 1`). -/
theorem matchingPolytope_nontrivial [PartialOrder K] [Nontrivial K] [Fintype V]
    (h2 : 2 ≤ Fintype.card V) : (matchingPolytope K V).Nontrivial := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hsing : IsMatching ({mkEdge huv} : Finset (CompleteEdge V)) := by
    intro e₁ h₁ e₂ h₂ _ _ _
    simp only [Finset.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  refine ⟨matchingVertex K (∅ : Finset (CompleteEdge V)),
    matchingVertex_mem_matchingPolytope K isMatching_empty,
    matchingVertex K {mkEdge huv}, matchingVertex_mem_matchingPolytope K hsing, fun h => ?_⟩
  exact (Finset.singleton_nonempty (mkEdge huv)).ne_empty (matchingVertex_injective K h).symm

end Polytopes

section OddCutDefs

variable (K : Type*) [Ring K]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Edmonds odd-cut inequality vector `-χ_{δ(U)}` encoding `-∑_{e ∈ δ(U)} x_e ≤ -1`. -/
def oddCutVec (U : Finset V) : CompleteEdge V → K :=
  fun e => if e ∈ cutEdges U then -1 else 0

/-- Evaluation of `oddCutVec K U` at an edge `e`. -/
@[simp, scoped grind =]
theorem oddCutVec_apply (U : Finset V) (e : CompleteEdge V) :
    oddCutVec K U e = if e ∈ cutEdges U then -1 else 0 := by rfl

/-- The matrix of Edmonds odd-cut valid inequalities indexed by odd subsets `U ⊆ V`. -/
def oddCutMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix {U : Finset V // Odd U.card} (CompleteEdge V) K :=
  Matrix.of fun U => oddCutVec K U.val

/-- Row evaluation of `oddCutMatrix K V` at an odd subset `U`. -/
@[simp, scoped grind =]
theorem oddCutMatrix_row (U : {U : Finset V // Odd U.card}) :
    oddCutMatrix K V U = oddCutVec K U.val := by rfl

/-- Entry evaluation of `oddCutMatrix K V` at an odd subset `U` and edge `e`. -/
@[scoped grind =]
theorem oddCutMatrix_apply (U : {U : Finset V // Odd U.card}) (e : CompleteEdge V) :
    oddCutMatrix K V U e = oddCutVec K U.val e := by rfl

/-- The Edmonds odd-cut slack matrix `S(U, M) = |M ∩ δ(U)| - 1` (Rothvoss, Section 2, p. 6). -/
def oddCutSlack (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix {U : Finset V // Odd U.card}
      {M : Finset (CompleteEdge V) // IsPerfectMatching M} K :=
  slackMatrix (oddCutMatrix K V) (fun _ => -1) (fun M => matchingVertex K M.val)

/-- Evaluating `oddCutVec K U` on `matchingVertex K M` gives `-|M ∩ δ(U)|`. -/
theorem oddCutVec_dotProduct_matchingVertex (U : Finset V) (M : Finset (CompleteEdge V)) :
    oddCutVec K U ⬝ᵥ matchingVertex K M = -((M ∩ cutEdges U).card : K) := by
  have hneg : oddCutVec K U = -matchingVertex K (cutEdges U) := by
    ext e
    by_cases h : e ∈ cutEdges U <;> simp [oddCutVec_apply, matchingVertex_apply, h]
  rw [hneg, neg_dotProduct, matchingVertex_dotProduct_matchingVertex, Finset.inter_comm]

/-- Exact formula for the Edmonds odd-cut slack matrix: `S(U, M) = |M ∩ δ(U)| - 1`. -/
@[simp, scoped grind =]
theorem oddCutSlack_apply (U : {U : Finset V // Odd U.card})
    (M : {M : Finset (CompleteEdge V) // IsPerfectMatching M}) :
    oddCutSlack K V U M = ((M.val ∩ cutEdges U.val).card : K) - 1 := by
  rw [oddCutSlack, slackMatrix_apply, oddCutMatrix_row, oddCutVec_dotProduct_matchingVertex,
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Every entry of `oddCutSlack K V` is nonnegative. -/
theorem oddCutSlack_nonneg [PartialOrder K] [IsOrderedRing K]
    (U : {U : Finset V // Odd U.card})
    (M : {M : Finset (CompleteEdge V) // IsPerfectMatching M}) :
    0 ≤ oddCutSlack K V U M := by
  rw [oddCutSlack_apply, sub_nonneg, ← Nat.cast_one]
  exact Nat.mono_cast (M.prop.one_le_card_cut U.prop)

/-- Every entry of `oddCutSlack K V` is at most `|V|`. -/
theorem oddCutSlack_le_card [PartialOrder K] [IsOrderedRing K]
    (U : {U : Finset V // Odd U.card})
    (M : {M : Finset (CompleteEdge V) // IsPerfectMatching M}) :
    oddCutSlack K V U M ≤ (Fintype.card V : K) := by
  rw [oddCutSlack_apply]
  have hle : ((M.val ∩ cutEdges U.val).card : K) ≤ (Fintype.card V : K) :=
    Nat.mono_cast (M.prop.isMatching.card_cut_le_card U.val)
  exact (sub_le_self _ zero_le_one).trans hle

end OddCutDefs

section OddCutSlack

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Validity of Edmonds' odd-cut inequality `-x(δ(U)) ≤ -1` on `perfectMatchingPolytope K V`. -/
theorem oddCutVec_dotProduct_le_neg_one {U : Finset V} (hU : Odd U.card)
    {x : CompleteEdge V → K} (hx : x ∈ perfectMatchingPolytope K V) :
    oddCutVec K U ⬝ᵥ x ≤ -1 := by
  refine dotProduct_le_of_mem_convexHull (fun M => ?_) hx
  rw [oddCutVec_dotProduct_matchingVertex, neg_le_neg_iff]
  exact_mod_cast M.prop.one_le_card_cut hU

/-- The matrix inequality `oddCutMatrix K V *ᵥ x ≤ -1` holds on `perfectMatchingPolytope K V`. -/
theorem oddCutMatrix_mulVec_le {x : CompleteEdge V → K} (hx : x ∈ perfectMatchingPolytope K V) :
    oddCutMatrix K V *ᵥ x ≤ fun _ => -1 := fun U =>
  oddCutVec_dotProduct_le_neg_one K U.prop hx

/-- Yannakakis's valid-inequality nonnegative-rank lower bound on `perfectMatchingPolytope K V`:
`rank₊ (oddCutSlack K V) ≤ xc (P_PM(V))`. -/
theorem nonnegRank_oddCutSlack_le_extensionComplexity :
    (oddCutSlack K V).nonnegRank ≤ extensionComplexity (perfectMatchingPolytope K V) := by
  by_cases h : Even (Fintype.card V) ∧ 4 ≤ Fintype.card V
  · exact nonnegRank_slackMatrix_le_extensionComplexity_of_forall_le
      (fun _ hx => oddCutMatrix_mulVec_le K hx) rfl
      (perfectMatchingPolytope_nontrivial K h.1 h.2)
  · have hzero : oddCutSlack K V = 0 := by
      ext U M
      have hVe : Even (Fintype.card V) := M.prop.even_card
      have hlt4 : Fintype.card V < 4 := lt_of_not_ge fun h4 => h ⟨hVe, h4⟩
      have hUle : U.val.card ≤ Fintype.card V := Finset.card_le_univ U.val
      obtain ⟨r, hr⟩ := U.prop
      obtain ⟨k, hk⟩ := hVe
      have hU1 : U.val.card = 1 := by omega
      have hcut1 : (M.val ∩ cutEdges U.val).card = 1 :=
        le_antisymm ((M.prop.isMatching.card_cut_le_card_set U.val).trans_eq hU1)
          (M.prop.one_le_card_cut U.prop)
      simp [oddCutSlack_apply, hcut1]
    simp [hzero]

end OddCutSlack

section SumHelpers

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Restrict an edge set on `V ⊕ W` to its edges inside the left summand `V`. -/
private def restrictLeft [Fintype V] (M : Finset (CompleteEdge (V ⊕ W))) :
    Finset (CompleteEdge V) :=
  Finset.univ.filter fun e =>
    (SimpleGraph.Embedding.completeGraph Function.Embedding.inl).mapEdgeSet e ∈ M

private theorem isMatching_restrictLeft [Fintype V] {M : Finset (CompleteEdge (V ⊕ W))}
    (hM : IsMatching M) : IsMatching (restrictLeft M) := by
  intro e₁ h₁ e₂ h₂ v hv₁ hv₂
  simp only [restrictLeft, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact (SimpleGraph.Embedding.completeGraph Function.Embedding.inl).mapEdgeSet.injective
    (hM _ h₁ _ h₂ (Sum.inl v) (Sym2.mem_map.2 ⟨v, hv₁, rfl⟩) (Sym2.mem_map.2 ⟨v, hv₂, rfl⟩))

omit [DecidableEq V] [DecidableEq W] in
private theorem mkEdge_inl_not_mem_mapEdgesEmb_inr {u v : V} (huv : u ≠ v)
    (M : Finset (CompleteEdge W)) :
    mkEdge (u := Sum.inl u) (v := Sum.inl v) (Sum.inl_injective.ne huv) ∉
      mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inr M := by
  rw [mem_mapEdgesEmb_iff]
  rintro ⟨e, _, hval⟩
  induction e using CompleteEdge.ind with
  | h a b _ => simp [mkEdge_val] at hval

private theorem disjoint_incidentVertices_inl_inr (M₁ : Finset (CompleteEdge V))
    (M₂ : Finset (CompleteEdge W)) :
    Disjoint (incidentVertices (mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inl M₁))
      (incidentVertices (mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inr M₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [incidentVertices_mapEdgesEmb, Finset.mem_map, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  exact Sum.inr_ne_inl h

/-- Lift any matching `M₀` on `V` to a perfect matching on `V ⊕ V` whose left restriction is `M₀`
by mirroring `M₀` on the right copy and pairing unmatched vertices across copies. -/
private def doubleMatching [Fintype V] (M₀ : Finset (CompleteEdge V)) :
    Finset (CompleteEdge (V ⊕ V)) :=
  mapEdgesEmb Function.Embedding.inl M₀ ∪
    mapEdgesEmb Function.Embedding.inr M₀ ∪
    (Finset.univ \ incidentVertices M₀).image fun v =>
      mkEdge (u := Sum.inl v) (v := Sum.inr v) Sum.inl_ne_inr

private theorem isPerfectMatching_doubleMatching [Fintype V] {M₀ : Finset (CompleteEdge V)}
    (hM₀ : IsMatching M₀) : IsPerfectMatching (doubleMatching M₀) := by
  set ML := mapEdgesEmb (V₂ := V ⊕ V) Function.Embedding.inl M₀
  set MR := mapEdgesEmb (V₂ := V ⊕ V) Function.Embedding.inr M₀
  set MC := (Finset.univ \ incidentVertices M₀).image fun v =>
    mkEdge (u := Sum.inl v) (v := Sum.inr v) Sum.inl_ne_inr
  have hMC : IsMatching MC := by
    intro e₁ h₁ e₂ h₂ w hw₁ hw₂
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.1 h₂
    simp only [mem_mkEdge_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  have hLRC : Disjoint (incidentVertices (ML ∪ MR)) (incidentVertices MC) := by
    rw [incidentVertices_union, Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨e, he, hw⟩ := mem_incidentVertices_iff.1 h2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    have hv' : v ∉ incidentVertices M₀ := (Finset.mem_sdiff.1 hv).2
    simp only [Finset.mem_union, ML, MR, incidentVertices_mapEdgesEmb, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h1
    rcases (mem_mkEdge_iff _).1 hw with rfl | rfl <;>
      rcases h1 with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
    · exact hv' (Sum.inl.inj heq ▸ hu)
    · exact Sum.inr_ne_inl heq
    · exact Sum.inl_ne_inr heq
    · exact hv' (Sum.inr.inj heq ▸ hu)
  refine ⟨((isMatching_mapEdgesEmb_iff.2 hM₀).union (isMatching_mapEdgesEmb_iff.2 hM₀)
    (disjoint_incidentVertices_inl_inr M₀ M₀)).union hMC hLRC, fun w => ?_⟩
  let embL :=
    (SimpleGraph.Embedding.completeGraph (Function.Embedding.inl (α := V) (β := V))).mapEdgeSet
  let embR :=
    (SimpleGraph.Embedding.completeGraph (Function.Embedding.inr (α := V) (β := V))).mapEdgeSet
  rcases w with v | v <;> by_cases hv : v ∈ incidentVertices M₀
  · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
    exact ⟨embL e,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map_of_mem embL he)),
      Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩
  · exact ⟨mkEdge (u := Sum.inl v) (v := Sum.inr v) Sum.inl_ne_inr,
      Finset.mem_union_right _
        (Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩), by simp⟩
  · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
    exact ⟨embR e,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map_of_mem embR he)),
      Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩
  · exact ⟨mkEdge (u := Sum.inl v) (v := Sum.inr v) Sum.inl_ne_inr,
      Finset.mem_union_right _
        (Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩), by simp⟩

private theorem restrictLeft_union [Fintype V] (M₁ M₂ : Finset (CompleteEdge (V ⊕ W))) :
    restrictLeft (M₁ ∪ M₂) = restrictLeft M₁ ∪ restrictLeft M₂ := by
  ext e
  simp [restrictLeft]

private theorem restrictLeft_mapEdgesEmb_inl [Fintype V] (M : Finset (CompleteEdge V)) :
    restrictLeft (mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inl M) = M := by
  ext e
  simp only [restrictLeft, mapEdgesEmb, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map]
  exact ⟨fun ⟨e', he', h⟩ =>
      ((SimpleGraph.Embedding.completeGraph Function.Embedding.inl).mapEdgeSet.injective h) ▸ he',
    fun he => ⟨e, he, rfl⟩⟩

omit [DecidableEq V] [DecidableEq W] in
private theorem mapEdgeSet_inl_mkEdge {u v : V} (huv : u ≠ v) :
    (SimpleGraph.Embedding.completeGraph (Function.Embedding.inl (α := V) (β := W))).mapEdgeSet
      (mkEdge huv) = mkEdge ((Function.Embedding.inl (α := V) (β := W)).injective.ne huv) :=
  Subtype.ext (by simp [mkEdge])

private theorem restrictLeft_mapEdgesEmb_inr [Fintype V] (M : Finset (CompleteEdge W)) :
    restrictLeft (mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inr M) = ∅ := by
  ext e
  induction e using CompleteEdge.ind with
  | h u v huv =>
    simp only [restrictLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rw [mapEdgeSet_inl_mkEdge]
    exact mkEdge_inl_not_mem_mapEdgesEmb_inr huv M

private theorem funLeft_inl_matchingVertex {K : Type*} [Semiring K] [Fintype V]
    (M : Finset (CompleteEdge (V ⊕ W))) :
    LinearMap.funLeft K K
        (SimpleGraph.Embedding.completeGraph (Function.Embedding.inl (α := V) (β := W))).mapEdgeSet
        (matchingVertex K M) =
      matchingVertex K (restrictLeft M) := by
  ext e
  simp [restrictLeft, matchingVertex_apply]

private theorem restrictLeft_doubleMatching [Fintype V] (M₀ : Finset (CompleteEdge V)) :
    restrictLeft (doubleMatching M₀) = M₀ := by
  rw [doubleMatching, restrictLeft_union, restrictLeft_union, restrictLeft_mapEdgesEmb_inl,
    restrictLeft_mapEdgesEmb_inr, Finset.union_empty]
  refine Finset.union_eq_left.2 fun e he => ?_
  induction e using CompleteEdge.ind with
  | h u v huv =>
    simp only [restrictLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at he
    obtain ⟨w, _, hval⟩ := he
    rw [mapEdgeSet_inl_mkEdge, mkEdge_eq_iff] at hval
    simp at hval

private theorem isPerfectMatching_restrictLeft_of_right_subset [Fintype V]
    {M : Finset (CompleteEdge (V ⊕ W))} {M₂ : Finset (CompleteEdge W)}
    (hM : IsPerfectMatching M) (hM₂ : IsPerfectMatching M₂)
    (hsub : mapEdgesEmb (V₂ := V ⊕ W) Function.Embedding.inr M₂ ⊆ M) :
    IsPerfectMatching (restrictLeft M) := by
  refine ⟨isMatching_restrictLeft hM.1, fun v => ?_⟩
  obtain ⟨e, heM, hve⟩ := hM.2 (Sum.inl v)
  induction e using CompleteEdge.ind with
  | h a b hab =>
    have hnotR : ∀ w : W, Sum.inr w ∉ (mkEdge hab).val := by
      intro w hw
      obtain ⟨er, her, hwr⟩ := hM₂.2 w
      let emb :=
        (SimpleGraph.Embedding.completeGraph (Function.Embedding.inr (α := V) (β := W))).mapEdgeSet
      have heq := hM.1 (mkEdge hab) heM (emb er) (hsub (Finset.mem_map_of_mem emb her))
        (Sum.inr w) hw (Sym2.mem_map.2 ⟨w, hwr, rfl⟩)
      obtain ⟨_, _, hu⟩ := Sym2.mem_map.1 (heq ▸ hve)
      exact Sum.inr_ne_inl hu
    cases a with
    | inr w => exact (hnotR w (by simp)).elim
    | inl va =>
      cases b with
      | inr w => exact (hnotR w (by simp)).elim
      | inl vb =>
        have hne : va ≠ vb := fun h => hab (congrArg Sum.inl h)
        refine ⟨mkEdge hne, ?_, ?_⟩
        · simp only [restrictLeft, Finset.mem_filter, Finset.mem_univ, true_and]
          convert heM using 1
          exact Subtype.ext (by simp [mkEdge])
        · rcases (mem_mkEdge_iff hab).1 hve with h | h
          · exact (mem_mkEdge_iff hne).2 (.inl (Sum.inl.inj h))
          · exact (mem_mkEdge_iff hne).2 (.inr (Sum.inl.inj h))

private theorem isPerfectMatching_sum_union {M₁ : Finset (CompleteEdge V)}
    {M₂ : Finset (CompleteEdge W)} (hM₁ : IsPerfectMatching M₁) (hM₂ : IsPerfectMatching M₂) :
    IsPerfectMatching (mapEdgesEmb Function.Embedding.inl M₁ ∪
      mapEdgesEmb Function.Embedding.inr M₂) := by
  refine ⟨(isMatching_mapEdgesEmb_iff.2 hM₁.1).union (isMatching_mapEdgesEmb_iff.2 hM₂.1)
    (disjoint_incidentVertices_inl_inr M₁ M₂), fun w => ?_⟩
  let embL :=
    (SimpleGraph.Embedding.completeGraph (Function.Embedding.inl (α := V) (β := W))).mapEdgeSet
  let embR :=
    (SimpleGraph.Embedding.completeGraph (Function.Embedding.inr (α := V) (β := W))).mapEdgeSet
  rcases w with v | v
  · obtain ⟨e, he, hve⟩ := hM₁.2 v
    exact ⟨embL e, Finset.mem_union_left _ (Finset.mem_map_of_mem embL he),
      Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩
  · obtain ⟨e, he, hve⟩ := hM₂.2 v
    exact ⟨embR e, Finset.mem_union_right _ (Finset.mem_map_of_mem embR he),
      Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩

private theorem restrictLeft_sum_union [Fintype V] (M₁ : Finset (CompleteEdge V))
    (M₂ : Finset (CompleteEdge W)) :
    restrictLeft (mapEdgesEmb Function.Embedding.inl M₁ ∪
      mapEdgesEmb Function.Embedding.inr M₂) = M₁ := by
  rw [restrictLeft_union, restrictLeft_mapEdgesEmb_inl, restrictLeft_mapEdgesEmb_inr,
    Finset.union_empty]

end SumHelpers

section LinearReductions

variable {K : Type*} [CommRing K] [PartialOrder K]
variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
  [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]

omit [PartialOrder K] [Fintype V₁] [Fintype V₂] in
private theorem funLeft_matchingVertex_mapEdges (e : V₁ ≃ V₂) (M : Finset (CompleteEdge V₂)) :
    LinearMap.funLeft K K (SimpleGraph.Iso.completeGraph e).mapEdgeSet (matchingVertex K M) =
      matchingVertex K (mapEdges e.symm M) := by
  ext a
  induction a using CompleteEdge.ind with
  | h u v huv =>
    change matchingVertex K M (mkEdge (e.injective.ne huv)) = matchingVertex K _ (mkEdge huv)
    simp only [matchingVertex_apply]
    refine if_congr ?_ rfl rfl
    have heq : mkEdge huv = mkEdge (e.symm.injective.ne (e.injective.ne huv)) :=
      Subtype.ext (by simp [mkEdge])
    rw [heq, mkEdge_mem_mapEdges_iff]

omit [Fintype V₁] [Fintype V₂] in
private theorem image_convexHull_matchingVertex_funLeft (e : V₁ ≃ V₂)
    (P₁ : Finset (CompleteEdge V₁) → Prop) (P₂ : Finset (CompleteEdge V₂) → Prop)
    (hP : ∀ M, P₂ (mapEdges e M) ↔ P₁ M) :
    LinearMap.funLeft K K (SimpleGraph.Iso.completeGraph e).mapEdgeSet ''
        convexHull K (Set.range fun M : {M // P₂ M} => matchingVertex K M.val) =
      convexHull K (Set.range fun M : {M // P₁ M} => matchingVertex K M.val) := by
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    have hM' : P₁ (mapEdges e.symm M) := (hP _).1 (by rwa [mapEdges_mapEdges_symm])
    exact ⟨mapEdges e.symm M, hM', (funLeft_matchingVertex_mapEdges e M).symm⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨_, ⟨mapEdges e M, (hP M).2 hM, rfl⟩, by
      rw [funLeft_matchingVertex_mapEdges, mapEdges_symm_mapEdges]⟩

private theorem extensionComplexity_convexHull_matchingVertex_congr (e : V₁ ≃ V₂)
    (P₁ : Finset (CompleteEdge V₁) → Prop) (P₂ : Finset (CompleteEdge V₂) → Prop)
    (h12 : ∀ M, P₂ (mapEdges e M) ↔ P₁ M) (h21 : ∀ M, P₁ (mapEdges e.symm M) ↔ P₂ M) :
    extensionComplexity
        (convexHull K (Set.range fun M : {M // P₁ M} => matchingVertex K M.val)) =
      extensionComplexity
        (convexHull K (Set.range fun M : {M // P₂ M} => matchingVertex K M.val)) :=
  extensionComplexity_eq_of_linearMaps
    (LinearMap.funLeft K K (SimpleGraph.Iso.completeGraph e).mapEdgeSet)
    (LinearMap.funLeft K K (SimpleGraph.Iso.completeGraph e.symm).mapEdgeSet)
    (image_convexHull_matchingVertex_funLeft e P₁ P₂ h12)
    (image_convexHull_matchingVertex_funLeft e.symm P₂ P₁ h21)

/-- Vertex-relabeling invariance of `xc(P_PM(V))`. -/
theorem extensionComplexity_perfectMatchingPolytope_congr (e : V₁ ≃ V₂) :
    extensionComplexity (perfectMatchingPolytope K V₁) =
      extensionComplexity (perfectMatchingPolytope K V₂) :=
  extensionComplexity_convexHull_matchingVertex_congr e IsPerfectMatching IsPerfectMatching
    (fun _ => isPerfectMatching_mapEdges_iff) (fun _ => isPerfectMatching_mapEdges_iff)

/-- Vertex-relabeling invariance of `xc(P_M(V))`. -/
theorem extensionComplexity_matchingPolytope_congr (e : V₁ ≃ V₂) :
    extensionComplexity (matchingPolytope K V₁) = extensionComplexity (matchingPolytope K V₂) :=
  extensionComplexity_convexHull_matchingVertex_congr e IsMatching IsMatching
    (fun _ => isMatching_mapEdges_iff) (fun _ => isMatching_mapEdges_iff)

/-- `P_M(V)` is a coordinate projection of `P_PM(V ⊕ V)`, so `xc(P_M(V)) ≤ xc(P_PM(V ⊕ V))`
(Rothvoss, Section 1, p. 3, footnote 1). -/
theorem extensionComplexity_matchingPolytope_le_perfectMatchingPolytope_sum :
    extensionComplexity (matchingPolytope K V) ≤
      extensionComplexity (perfectMatchingPolytope K (V ⊕ V)) := by
  let π : (CompleteEdge (V ⊕ V) → K) →ₗ[K] (CompleteEdge V → K) :=
    LinearMap.funLeft K K (SimpleGraph.Embedding.completeGraph Function.Embedding.inl).mapEdgeSet
  have hproj : π '' perfectMatchingPolytope K (V ⊕ V) = matchingPolytope K V := by
    rw [perfectMatchingPolytope, LinearMap.image_convexHull, matchingPolytope]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      exact ⟨restrictLeft M, isMatching_restrictLeft hM.1, (funLeft_inl_matchingVertex M).symm⟩
    · rintro ⟨M₀, hM₀, rfl⟩
      exact ⟨_, ⟨doubleMatching M₀, isPerfectMatching_doubleMatching hM₀, rfl⟩, by
        rw [funLeft_inl_matchingVertex, restrictLeft_doubleMatching]⟩
  rw [← hproj]
  exact extensionComplexity_image_linearMap_le _ π

/-- `xc(P_M(Fin n)) ≤ xc(P_PM(Fin (2 * n)))` (Rothvoss, Section 1, p. 3, footnote 1). -/
theorem extensionComplexity_matchingPolytope_le_perfectMatchingPolytope_two_mul (n : ℕ) :
    extensionComplexity (matchingPolytope K (Fin n)) ≤
      extensionComplexity (perfectMatchingPolytope K (Fin (2 * n))) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [two_mul])
  exact (extensionComplexity_matchingPolytope_le_perfectMatchingPolytope_sum
    (K := K) (V := Fin n)).trans_eq (extensionComplexity_perfectMatchingPolytope_congr e)

end LinearReductions

section FaceReductions

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P_PM(V)` is a face of `P_M(V)` (or empty when `|V|` is odd), hence `xc(P_PM(V)) ≤ xc(P_M(V))`
(Rothvoss, Section 1, p. 3). -/
theorem extensionComplexity_perfectMatchingPolytope_le_matchingPolytope :
    extensionComplexity (perfectMatchingPolytope K V) ≤
      extensionComplexity (matchingPolytope K V) := by
  rcases Nat.even_or_odd (Fintype.card V) with hV | hV
  · obtain ⟨k, hk⟩ := hV
    let ones : CompleteEdge V → K := fun _ => 1
    have hdot (M : Finset (CompleteEdge V)) : ones ⬝ᵥ matchingVertex K M = (M.card : K) := by
      simp [ones, dotProduct, matchingVertex_apply]
    have hvalid (M : {M : Finset (CompleteEdge V) // IsMatching M}) :
        ones ⬝ᵥ matchingVertex K M.val ≤ (k : K) := by
      rw [hdot]
      have hcard : M.val.card ≤ k := by
        have := M.prop.two_mul_card_le
        omega
      exact_mod_cast hcard
    have hface : matchingPolytope K V ∩ {x | ones ⬝ᵥ x = (k : K)} =
        perfectMatchingPolytope K V := by
      rw [matchingPolytope, convexHull_inter_dotProduct_eq hvalid, perfectMatchingPolytope]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, hdot,
        Nat.cast_inj]
      refine ⟨fun ⟨M, hM, hc, hx⟩ =>
        ⟨M, isPerfectMatching_iff_isMatching_and_two_mul_card.2 ⟨hM, by omega⟩, hx⟩,
        fun ⟨M, hM, hx⟩ => ?_⟩
      have h2m := hM.two_mul_card
      exact ⟨M, hM.1, by omega, hx⟩
    rw [← hface]
    exact extensionComplexity_inter_dotProduct_eq_le _ _ _
  · rw [perfectMatchingPolytope_eq_empty_of_odd_card K hV, extensionComplexity_empty]
    exact zero_le

/-- `P_PM(V)` is a coordinate projection of an exposed face of `P_PM(V ⊕ Fin (2 * d))`,
giving `xc(P_PM(V)) ≤ xc(P_PM(V ⊕ Fin (2 * d)))` (Rothvoss, Section 2, p. 7, footnote 3). -/
theorem extensionComplexity_perfectMatchingPolytope_le_sum (d : ℕ) :
    extensionComplexity (perfectMatchingPolytope K V) ≤
      extensionComplexity (perfectMatchingPolytope K (V ⊕ Fin (2 * d))) := by
  let Mfix : Finset (CompleteEdge (V ⊕ Fin (2 * d))) :=
    mapEdgesEmb Function.Embedding.inr (canonicalPerfectMatching d)
  have hMfix_card : Mfix.card = d := by
    rw [card_mapEdgesEmb]
    have := (isPerfectMatching_canonical d).two_mul_card
    rw [Fintype.card_fin] at this
    omega
  let c : CompleteEdge (V ⊕ Fin (2 * d)) → K := matchingVertex K Mfix
  have hdot (M : Finset (CompleteEdge (V ⊕ Fin (2 * d)))) :
      c ⬝ᵥ matchingVertex K M = ((M ∩ Mfix).card : K) := by
    rw [matchingVertex_dotProduct_matchingVertex, Finset.inter_comm]
  have hvalid (M : {M : Finset (CompleteEdge (V ⊕ Fin (2 * d))) // IsPerfectMatching M}) :
      c ⬝ᵥ matchingVertex K M.val ≤ (d : K) := by
    rw [hdot]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hMfix_card
  let π : (CompleteEdge (V ⊕ Fin (2 * d)) → K) →ₗ[K] (CompleteEdge V → K) :=
    LinearMap.funLeft K K (SimpleGraph.Embedding.completeGraph Function.Embedding.inl).mapEdgeSet
  have hproj : π '' (perfectMatchingPolytope K (V ⊕ Fin (2 * d)) ∩ {x | c ⬝ᵥ x = (d : K)}) =
      perfectMatchingPolytope K V := by
    rw [perfectMatchingPolytope, convexHull_inter_dotProduct_eq hvalid, LinearMap.image_convexHull,
      perfectMatchingPolytope]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, hdot, Nat.cast_inj]
    constructor
    · rintro ⟨_, ⟨M, hM, htight, rfl⟩, rfl⟩
      have hsub : Mfix ⊆ M :=
        (Finset.eq_of_subset_of_card_le (s := M ∩ Mfix) (t := Mfix) Finset.inter_subset_right
          (by rw [htight, hMfix_card])) ▸ Finset.inter_subset_left
      exact ⟨restrictLeft M,
        isPerfectMatching_restrictLeft_of_right_subset hM (isPerfectMatching_canonical d) hsub,
        (funLeft_inl_matchingVertex M).symm⟩
    · rintro ⟨M₁, hM₁, rfl⟩
      let M := mapEdgesEmb Function.Embedding.inl M₁ ∪ Mfix
      have htight : (M ∩ Mfix).card = d := by
        rw [Finset.inter_eq_right.2 Finset.subset_union_right, hMfix_card]
      exact ⟨_, ⟨M, isPerfectMatching_sum_union hM₁ (isPerfectMatching_canonical d), htight, rfl⟩,
        by rw [funLeft_inl_matchingVertex, restrictLeft_sum_union]⟩
  rw [← hproj]
  exact (extensionComplexity_image_linearMap_le _ π).trans
    (extensionComplexity_inter_dotProduct_eq_le _ _ _)

/-- Monotonicity of perfect matching extension complexity: for `n₁ ≤ n₂` with `Even n₂`,
`xc(P_PM(Fin n₁)) ≤ xc(P_PM(Fin n₂))` (Rothvoss, Section 2, p. 7, footnote 3). -/
theorem extensionComplexity_perfectMatchingPolytope_mono_fin {n₁ n₂ : ℕ}
    (h₂ : Even n₂) (hle : n₁ ≤ n₂) :
    extensionComplexity (perfectMatchingPolytope K (Fin n₁)) ≤
      extensionComplexity (perfectMatchingPolytope K (Fin n₂)) := by
  rcases Nat.even_or_odd n₁ with h₁ | h₁
  · obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    let d := k₂ - k₁
    have hcard : Fintype.card (Fin n₁ ⊕ Fin (2 * d)) = Fintype.card (Fin n₂) := by
      simp only [Fintype.card_sum, Fintype.card_fin, d]
      omega
    let e : Fin n₁ ⊕ Fin (2 * d) ≃ Fin n₂ := Fintype.equivOfCardEq hcard
    exact (extensionComplexity_perfectMatchingPolytope_le_sum (K := K) (V := Fin n₁) d).trans_eq
      (extensionComplexity_perfectMatchingPolytope_congr e)
  · rw [perfectMatchingPolytope_eq_empty_of_odd_card K (by simpa using h₁),
      extensionComplexity_empty]
    exact zero_le

end FaceReductions

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
