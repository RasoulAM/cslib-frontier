/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.CycleCover
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toroidal Embeddings of `K_5`, `K_{3,3}`, and `K_7`, and the Five Platonic Solids

Establishes nonplanarity and exact minimal toroidal genus `1` for `K_5`, `K_{3,3}`, and `K_7`
(Heffter 1891), and gives the complete Schläfli classification (`iff`) and explicit realizations
of all five Platonic regular spherical maps: tetrahedron `{3, 3}`, octahedron `{3, 4}`, cube
`{4, 3}`, icosahedron `{3, 5}`, and dodecahedron `{5, 3}`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.k5ToroidalRot`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.k33ToroidalRot`,
  `Cslib.Combinatorics.PlanarAndRotationSystems.k7ToroidalRot`: explicit genus-`1` combinatorial
  rotation systems for `K_5`, `K_{3,3}`, and `K_7`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.IsPlatonicSphericalMap`: `Prop`-valued structure
  characterizing a connected `q`-regular planar rotation system with uniform `p`-gonal faces.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.nonplanarity_and_exact_toroidal_genus_k5_k33_k7`:
  nonplanarity and exact toroidal face-length and genus certificates for `K_5`, `K_{3,3}`, and
  `K_7`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.platonic_spherical_maps_classification_iff`:
  complete `iff` classification of Schläfli pairs `(p, q)` with `p, q ≥ 3` admitting a Platonic
  spherical map, together with exact `(V, E, F)` parameters for every realization.

## Implementation notes

`IsPlatonicSphericalMap` is formulated as a `Prop`-valued `structure` with named fields
(`connected`, `orientableGenus_eq_zero`, `regular`, `face_card_eq`). All finite map certificates use
`faceSet_of_cycle_cover` and flat `Bool` checkers so kernel `decide` stays fast.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

universe u

/-! ### Nonplanarity and toroidal `g = 1` embeddings of `K_5`, `K_{3,3}`, and `K_7` -/

section ToroidalK5K33K7

/-- Explicit toroidal (`orientableGenus = 1`, `eulerGenus = 2`) rotation system for `K_5`
(`(u, v) ↦ (u, u + 2 * (v - u))`). -/
def k5ToroidalRot : GraphRotationSystem (⊤ : SimpleGraph (Fin 5)) :=
  rotOfNext
    (fun u v => u + 2 * (v - u))
    (fun u v => u + 3 * (v - u))
    (by decide) (by decide) (by decide) (by decide)
    (fun u v w huv huw =>
      let ⟨k, _, hk⟩ := (by decide : ∀ u v w : Fin 5, u ≠ v → u ≠ w →
        ∃ k < 4, (fun v => u + 2 * (v - u))^[k] v = w) u v w huv huw
      ⟨k, hk⟩)

/-- Explicit toroidal (`orientableGenus = 1`, `eulerGenus = 2`) rotation system for `K_{3, 3}` on
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
def k33ToroidalRot : GraphRotationSystem (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  rotOfNext
    (fun u v => match u, v with
      | Sum.inl _, Sum.inr j => Sum.inr (j + 1)
      | Sum.inr _, Sum.inl i => Sum.inl (i + 1)
      | _, w => w)
    (fun u v => match u, v with
      | Sum.inl _, Sum.inr j => Sum.inr (j + 2)
      | Sum.inr _, Sum.inl i => Sum.inl (i + 2)
      | _, w => w)
    (by decide) (by decide) (by decide) (by decide)
    (fun u v w huv huw =>
      let ⟨k, _, hk⟩ := (by decide : ∀ u v w : Fin 3 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u w →
        ∃ k < 3, (fun v => match u, v with
          | Sum.inl _, Sum.inr j => Sum.inr (j + 1)
          | Sum.inr _, Sum.inl i => Sum.inl (i + 1)
          | _, w => w)^[k] v = w) u v w huv huw
      ⟨k, hk⟩)

/-- L. Heffter's (1891) `ℤ_7`-circulant `14`-triangle toroidal rotation system for `K_7`
(`(u, v) ↦ (u, u + 3(v - u))`). -/
def k7ToroidalRot : GraphRotationSystem (⊤ : SimpleGraph (Fin 7)) :=
  rotOfNext
    (fun u v => u + 3 * (v - u))
    (fun u v => u + 5 * (v - u))
    (by decide) (by decide) (by decide) (by decide)
    (fun u v w huv huw =>
      let ⟨k, _, hk⟩ := (by decide : ∀ u v w : Fin 7, u ≠ v → u ≠ w →
        ∃ k < 6, (fun v => u + 3 * (v - u))^[k] v = w) u v w huv huw
      ⟨k, hk⟩)

private def k5Faces : List (List (Fin 5)) :=
  [[0, 1, 4, 3], [0, 2, 3, 1], [0, 4, 1, 2], [0, 3, 2, 4], [1, 3, 4, 2]]

private def k33Faces : List (List (Fin 3 ⊕ Fin 3)) :=
  [[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2],
   [Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 0],
   [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1]]

private def k7Faces : List (List (Fin 7)) :=
  [[0, 1, 5], [0, 3, 1], [0, 2, 3], [0, 6, 2], [0, 4, 6], [0, 5, 4], [1, 2, 6],
   [1, 4, 2], [1, 3, 4], [1, 6, 5], [2, 5, 3], [2, 4, 5], [3, 6, 4], [3, 5, 6]]

private lemma uniform_faces_of_cycle_cover {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : GraphRotationSystem G)
    (facePair : V × V → V × V)
    (hface : ∀ d : G.Dart, facePair d.toProd = (faceNext R d).toProd)
    (faces : List (List V))
    (hvalid : ∀ c ∈ faces, validFaceCycleBool facePair c = true)
    (hadj : ∀ c ∈ faces, ∀ p ∈ cyclePairs c, G.Adj p.fst p.snd)
    (hcover : ∀ d : G.Dart, ∃ c ∈ faces, d.toProd ∈ cyclePairs c)
    (hsum : (faces.map List.length).sum = Fintype.card G.Dart)
    (hiso : isoCount G = 0) (hcomp : graphCompCount G = 1)
    {k F E Vn g : ℕ} (hlen : ∀ c ∈ faces, c.length = k)
    (hF : faces.length = F) (hE : G.edgeFinset.card = E) (hV : Fintype.card V = Vn)
    (hg : (E + 2 * 1 - (Vn + F)) / 2 = g) :
    orientableGenus R = g ∧ faceCount R = F ∧ ∀ O ∈ dartFaceSet R, O.card = k := by
  have hcov := faceSet_of_cycle_cover R facePair hface faces hvalid hadj hcover hsum
  have hfc : faceCount R = F := by
    unfold faceCount
    rw [hcov.orbit_count, hiso, hF]
    omega
  refine ⟨?_, hfc, fun O hO => ?_⟩
  · unfold orientableGenus eulerGenus
    rw [hE, hcomp, hfc, hV]
    exact hg
  · obtain ⟨c, hc, -, hclen⟩ := hcov.face_eq O hO
    exact hclen.trans (hlen c hc)

/-- Nonplanarity (`g ≠ 0`) of the Kuratowski graphs `K_5` and `K_{3, 3}` (Kuratowski 1930; here
proved directly via Euler bounds rather than the full subdivision theorem) and exact minimal
toroidal orientable genus (`g = 1`, Euler genus `2`) of `K_5` (`5` quadrilateral faces),
`K_{3, 3}` (`3` hexagonal faces), and `K_7` (`21` edges, `14` triangular faces; Heffter 1891). -/
theorem nonplanarity_and_exact_toroidal_genus_k5_k33_k7 :
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 5)) ∧
    ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 7)) ∧
    orientableGenus k5ToroidalRot = 1 ∧ faceCount k5ToroidalRot = 5 ∧
    (∀ O ∈ dartFaceSet k5ToroidalRot, O.card = 4) ∧
    orientableGenus k33ToroidalRot = 1 ∧ faceCount k33ToroidalRot = 3 ∧
    (∀ O ∈ dartFaceSet k33ToroidalRot, O.card = 6) ∧
    orientableGenus k7ToroidalRot = 1 ∧ (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 ∧
    faceCount k7ToroidalRot = 14 ∧ (∀ O ∈ dartFaceSet k7ToroidalRot, O.card = 3) := by
  -- Edge counts and nonplanarity via planar sparsity bounds.
  have hE5 : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hE33 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset.card = 9 := by decide
  have hE7 : (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 := by decide
  have hV6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hnot_top : ∀ {n : ℕ}, 3 ≤ n → 3 * n - 6 < (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      ¬ IsCombPlanar (⊤ : SimpleGraph (Fin n)) := by
    rintro n hn hgt ⟨R, hR⟩
    have hn' : 3 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact hn
    have hbd := ((planar_and_genus_edge_and_degree_bounds
      (⊤ : SimpleGraph (Fin n))).left R hR hn').left
    rw [Fintype.card_fin] at hbd
    omega
  have hnot5 : ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 5)) := hnot_top (by decide) (by omega)
  have hnot7 : ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 7)) := hnot_top (by decide) (by omega)
  have htri33 : (completeBipartiteGraph (Fin 3) (Fin 3)).CliqueFree 3 := by
    intro s hs
    obtain ⟨hcl, hsc⟩ := hs
    have hle : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (x.isLeft ≠ y.isLeft) := by
      intro x hx y hy hxy
      have hadj := hcl hx hy hxy
      cases x <;> cases y <;> simp_all [completeBipartiteGraph]
    have hcard_le2 : s.card ≤ 2 := by
      have hinj : Set.InjOn Sum.isLeft (s : Set (Fin 3 ⊕ Fin 3)) :=
        fun x hx y hy h => by_contra fun hne => hle x hx y hy hne h
      have h1 := Finset.card_image_of_injOn hinj
      have h2 : (s.image Sum.isLeft).card ≤ Fintype.card Bool := Finset.card_le_univ _
      rw [h1, Fintype.card_bool] at h2
      exact h2
    omega
  have hnot33 : ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
    intro hP
    have hbd := (planar_and_genus_edge_and_degree_bounds
      (completeBipartiteGraph (Fin 3) (Fin 3))).right.left hP (by decide) htri33
    rw [hE33, hV6] at hbd
    omega
  -- Certify exact toroidal embeddings of `K_5`, `K_{3,3}`, and `K_7`.
  have htop_tor : ∀ {n : ℕ} (k F : ℕ) {E : ℕ}
      (R : GraphRotationSystem (⊤ : SimpleGraph (Fin n)))
      (c : Fin n) (faces : List (List (Fin n))),
      (∀ d : (⊤ : SimpleGraph (Fin n)).Dart,
        (d.snd, d.snd + c * (d.fst - d.snd)) = (faceNext R d).toProd) →
      (∀ f ∈ faces, validFaceCycleBool (fun p => (p.snd, p.snd + c * (p.fst - p.snd))) f = true) →
      (∀ f ∈ faces, ∀ p ∈ cyclePairs f, (⊤ : SimpleGraph (Fin n)).Adj p.fst p.snd) →
      (∀ d : (⊤ : SimpleGraph (Fin n)).Dart, ∃ f ∈ faces, d.toProd ∈ cyclePairs f) →
      (faces.map List.length).sum = Fintype.card (⊤ : SimpleGraph (Fin n)).Dart →
      isoCount (⊤ : SimpleGraph (Fin n)) = 0 →
      graphCompCount (⊤ : SimpleGraph (Fin n)) = 1 →
      (∀ f ∈ faces, f.length = k) → faces.length = F →
      (⊤ : SimpleGraph (Fin n)).edgeFinset.card = E → (E + 2 * 1 - (n + F)) / 2 = 1 →
      orientableGenus R = 1 ∧ faceCount R = F ∧ ∀ O ∈ dartFaceSet R, O.card = k :=
    fun {n} _ _ _ R c faces hf hv ha hc hs hi hco hlen hF hE hg =>
      uniform_faces_of_cycle_cover R (fun p => (p.snd, p.snd + c * (p.fst - p.snd))) hf faces
        hv ha hc hs hi hco hlen hF hE (Fintype.card_fin n) hg
  obtain ⟨hk5_g, hk5_F, hk5_len⟩ := htop_tor 4 5 k5ToroidalRot 2 k5Faces (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hE5 rfl
  obtain ⟨hk33_g, hk33_F, hk33_len⟩ := uniform_faces_of_cycle_cover k33ToroidalRot
    (fun p => match p.snd, p.fst with
      | Sum.inl i, Sum.inr j => (Sum.inl i, Sum.inr (j + 1))
      | Sum.inr j, Sum.inl i => (Sum.inr j, Sum.inl (i + 1))
      | a, b => (a, b))
    (fun d => by
      rcases d with ⟨⟨a, b⟩, hab⟩
      cases a <;> cases b <;> rfl)
    k33Faces (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 6) (F := 3) (g := 1) (by decide) rfl hE33 hV6 rfl
  obtain ⟨hk7_g, hk7_F, hk7_len⟩ := htop_tor 3 14 k7ToroidalRot 3 k7Faces (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hE7 rfl
  exact ⟨hnot5, hnot33, hnot7, hk5_g, hk5_F, hk5_len, hk33_g, hk33_F, hk33_len,
    hk7_g, hE7, hk7_F, hk7_len⟩

private example :
    orientableGenus k5ToroidalRot = 1 ∧ orientableGenus k5ToroidalRot ≠ 2 ∧
    eulerGenus k5ToroidalRot = 2 ∧ eulerGenus k5ToroidalRot ≠ 1 ∧
    orientableGenus k33ToroidalRot = 1 ∧ eulerGenus k33ToroidalRot = 2 ∧
    orientableGenus k7ToroidalRot = 1 ∧ eulerGenus k7ToroidalRot = 2 ∧
    eulerGenus k7ToroidalRot ≠ 1 := by
  obtain ⟨_, _, _, hk5, _, _, hk33, _, _, hk7, _, _, _⟩ :=
    nonplanarity_and_exact_toroidal_genus_k5_k33_k7
  obtain ⟨_, he5, _⟩ := euler_poincare_and_deleteEdge_laws k5ToroidalRot
  obtain ⟨_, he33, _⟩ := euler_poincare_and_deleteEdge_laws k33ToroidalRot
  obtain ⟨_, he7, _⟩ := euler_poincare_and_deleteEdge_laws k7ToroidalRot
  omega

end ToroidalK5K33K7

/-! ### Complete classification (`iff`) and realizations of the five Platonic spherical maps -/

section PlatonicMaps

/-- Predicate that `(G, R)` is a Schläfli-type `{p, q}` Platonic spherical map: a connected
`q`-regular simple planar rotation system whose dart-face boundaries all have length `p`. -/
structure IsPlatonicSphericalMap {V : Type u} [Fintype V] [DecidableEq V]
    (p q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (R : GraphRotationSystem G) : Prop where
  /-- The underlying graph is connected. -/
  connected : G.Connected
  /-- The rotation system has orientable genus `0` (equivalently Euler genus `0`). -/
  orientableGenus_eq_zero : orientableGenus R = 0
  /-- Every vertex has degree `q`. -/
  regular : ∀ v : V, G.degree v = q
  /-- Every dart-face boundary orbit has length `p`. -/
  face_card_eq : ∀ O ∈ dartFaceSet R, O.card = p

private def graphOfTable {n : ℕ} (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u) : SimpleGraph (Fin n) where
  Adj u v := v ∈ tbl u
  symm := ⟨hsym⟩
  loopless := ⟨hirr⟩

private instance instDecidableRelGraphOfTable {n : ℕ} (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u) :
    DecidableRel (graphOfTable tbl hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ tbl u))

private lemma connected_of_parent_tree {n : ℕ} (hn_pos : 0 < n)
    (G : SimpleGraph (Fin n)) (par : Fin n → Fin n) (dist : Fin n → ℕ)
    (hpar : ∀ u : Fin n, u = ⟨0, hn_pos⟩ ∨ (G.Adj u (par u) ∧ dist (par u) < dist u)) :
    G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hreach0 : ∀ d : ℕ, ∀ u : Fin n, dist u ≤ d → G.Reachable u ⟨0, hn_pos⟩ := by
    intro d
    induction d with
    | zero =>
      intro u hu
      rcases hpar u with rfl | ⟨_, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · omega
    | succ d ih =>
      intro u hu
      rcases hpar u with rfl | ⟨hadj, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable.trans (ih (par u) (by omega))
  exact ⟨fun u v => (hreach0 (dist u) u le_rfl).trans (hreach0 (dist v) v le_rfl).symm⟩

/-- Flat `Bool` verifier for a cyclic adjacency table and face-cycle cover of uniform face length
`p`. Avoids deep `Decidable` instance trees during kernel `decide`. -/
private def checkTableFacesBool {n : ℕ} (p : ℕ) (tbl : Fin n → List (Fin n))
    (faces : List (List (Fin n))) : Bool :=
  let facePair : Fin n × Fin n → Fin n × Fin n :=
    fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)
  faces.all (fun c =>
    validFaceCycleBool facePair c &&
    decide (c.length = p) &&
    (cyclePairs c).all (fun pr => (tbl pr.fst).any fun x => decide (x = pr.snd))) &&
  (List.finRange n).all (fun u =>
    (tbl u).all (fun v => faces.any (fun c =>
      (cyclePairs c).any fun pr => decide (pr = (u, v)))))

private def tetTbl : Fin 4 → List (Fin 4)
  | 0 => [1, 2, 3]
  | 1 => [0, 3, 2]
  | 2 => [0, 1, 3]
  | 3 => [0, 2, 1]

private def octaTbl : Fin 6 → List (Fin 6)
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 4, 5, 2]
  | 2 => [0, 1, 5, 3]
  | 3 => [0, 2, 5, 4]
  | 4 => [0, 3, 5, 1]
  | 5 => [1, 4, 3, 2]

private def cubeTbl : Fin 8 → List (Fin 8)
  | 0 => [1, 3, 4]
  | 1 => [2, 0, 5]
  | 2 => [3, 1, 6]
  | 3 => [0, 2, 7]
  | 4 => [0, 7, 5]
  | 5 => [1, 4, 6]
  | 6 => [2, 5, 7]
  | 7 => [3, 6, 4]

private def icosaTbl : Fin 12 → List (Fin 12)
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 10, 6, 2]
  | 2 => [0, 1, 6, 7, 3]
  | 3 => [0, 2, 7, 8, 4]
  | 4 => [0, 3, 8, 9, 5]
  | 5 => [0, 4, 9, 10, 1]
  | 6 => [1, 10, 11, 7, 2]
  | 7 => [2, 6, 11, 8, 3]
  | 8 => [3, 7, 11, 9, 4]
  | 9 => [4, 8, 11, 10, 5]
  | 10 => [5, 9, 11, 6, 1]
  | 11 => [6, 10, 9, 8, 7]

private def dodecTbl (u : Fin 20) : List (Fin 20) :=
  match u.val with
  | 0 => [1, 5, 4]
  | 1 => [2, 6, 0]
  | 2 => [3, 7, 1]
  | 3 => [4, 8, 2]
  | 4 => [0, 9, 3]
  | 5 => [0, 10, 14]
  | 6 => [1, 11, 10]
  | 7 => [2, 12, 11]
  | 8 => [3, 13, 12]
  | 9 => [4, 14, 13]
  | 10 => [5, 6, 15]
  | 11 => [6, 7, 16]
  | 12 => [7, 8, 17]
  | 13 => [8, 9, 18]
  | 14 => [9, 5, 19]
  | 15 => [10, 16, 19]
  | 16 => [11, 17, 15]
  | 17 => [12, 18, 16]
  | 18 => [13, 19, 17]
  | _ => [14, 15, 18]

private def tetFaces : List (List (Fin 4)) :=
  [[0, 1, 3], [0, 2, 1], [0, 3, 2], [1, 2, 3]]

private def octaFaces : List (List (Fin 6)) :=
  [[0, 1, 4], [0, 2, 1], [0, 3, 2], [0, 4, 3], [1, 5, 4], [1, 2, 5], [2, 3, 5], [3, 4, 5]]

private def cubeFaces : List (List (Fin 8)) :=
  [[0, 1, 5, 4], [0, 3, 2, 1], [0, 4, 7, 3], [1, 2, 6, 5], [2, 3, 7, 6], [4, 5, 6, 7]]

private def icosaFaces : List (List (Fin 12)) :=
  [[0, 1, 5], [0, 2, 1], [0, 3, 2], [0, 4, 3], [0, 5, 4], [1, 10, 5], [1, 6, 10], [1, 2, 6],
   [2, 7, 6], [2, 3, 7], [3, 8, 7], [3, 4, 8], [4, 9, 8], [4, 5, 9], [5, 10, 9], [6, 11, 10],
   [6, 7, 11], [7, 8, 11], [8, 9, 11], [9, 10, 11]]

private def dodecFaces : List (List (Fin 20)) :=
  [[0, 1, 2, 3, 4], [0, 5, 10, 6, 1], [0, 4, 9, 14, 5], [1, 6, 11, 7, 2], [2, 7, 12, 8, 3],
   [3, 8, 13, 9, 4], [5, 14, 19, 15, 10], [6, 10, 15, 16, 11], [7, 11, 16, 17, 12],
   [8, 12, 17, 18, 13], [9, 13, 18, 19, 14], [15, 19, 18, 17, 16]]

private lemma platonic_witness_of_table {n p q E F : ℕ} (hn_pos : 0 < n)
    (tbl : Fin n → List (Fin n))
    (hsym : ∀ u v : Fin n, v ∈ tbl u → u ∈ tbl v)
    (hirr : ∀ u : Fin n, u ∉ tbl u)
    (hnodup : ∀ u : Fin n, (tbl u).Nodup)
    (hlen : ∀ u : Fin n, (tbl u).length = q)
    (hq_pos : 1 ≤ q)
    (hnxt : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) v ∈ tbl u)
    (hprv : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) v ∈ tbl u)
    (hleft : ∀ u v : Fin n, v ∈ tbl u → listCyclicPrev (tbl u) (listCyclicNext (tbl u) v) = v)
    (hright : ∀ u v : Fin n, v ∈ tbl u → listCyclicNext (tbl u) (listCyclicPrev (tbl u) v) = v)
    (horb : ∀ u v w : Fin n, v ∈ tbl u → w ∈ tbl u →
      ∃ k < q, (listCyclicNext (tbl u))^[k] v = w)
    (faces : List (List (Fin n)))
    (hchk : checkTableFacesBool p tbl faces = true)
    (hF : faces.length = F)
    (par : Fin n → Fin n) (dist : Fin n → ℕ)
    (hpar : ∀ u : Fin n, u = ⟨0, hn_pos⟩ ∨ (par u ∈ tbl u ∧ dist (par u) < dist u))
    (h2E : n * q = 2 * E)
    (hpF : p * F = 2 * E)
    (heul : n + F = E + 2) :
    ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance p q G inst R := by
  simp only [checkTableFacesBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hchk
  have hvalid : ∀ c ∈ faces,
      validFaceCycleBool (fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)) c = true :=
    fun c hc => ((hchk.left c hc).left).left
  have hflens : ∀ c ∈ faces, c.length = p := fun c hc => ((hchk.left c hc).left).right
  have hadj : ∀ c ∈ faces, ∀ pr ∈ cyclePairs c, pr.snd ∈ tbl pr.fst := by
    intro c hc pr hpr
    obtain ⟨x, hx, rfl⟩ := (hchk.left c hc).right pr hpr
    exact hx
  have hcover : ∀ u : Fin n, ∀ v ∈ tbl u, ∃ c ∈ faces, (u, v) ∈ cyclePairs c := by
    intro u v hv
    obtain ⟨c, hc, pr, hpr, rfl⟩ := hchk.right u (List.mem_finRange u) v hv
    exact ⟨c, hc, hpr⟩
  let G := graphOfTable tbl hsym hirr
  let R := rotOfNext (G := G)
    (fun u v => listCyclicNext (tbl u) v)
    (fun u v => listCyclicPrev (tbl u) v)
    hnxt hprv hleft hright (fun u v w huv huw => let ⟨k, _, hk⟩ := horb u v w huv huw; ⟨k, hk⟩)
  -- Verify connectedness, `q`-regularity, edge count, and uniform `p`-gonal faces.
  have hconnG : G.Connected := connected_of_parent_tree hn_pos G par dist hpar
  have hdeg : ∀ u : Fin n, G.degree u = q := fun u => by
    rw [degree_eq_card_filter_adj]
    change (Finset.univ.filter fun w : Fin n => w ∈ tbl u).card = q
    have hf : (Finset.univ.filter fun w : Fin n => w ∈ tbl u) = (tbl u).toFinset := by
      ext w
      simp
    rw [hf, List.toFinset_card_of_nodup (hnodup u), hlen u]
  have hcardD : Fintype.card G.Dart = 2 * E := by
    rw [SimpleGraph.dart_card_eq_sum_degrees]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2E]
  have hE : G.edgeFinset.card = E := by
    have h2E := G.dart_card_eq_sum_degrees.trans G.sum_degrees_eq_twice_card_edges
    omega
  have hsum_faces : (faces.map List.length).sum = Fintype.card G.Dart := by
    have hmap : faces.map List.length = List.replicate F p := by
      rw [List.eq_replicate_iff]
      exact ⟨by simp [hF], fun k hk => by
        rcases List.mem_map.mp hk with ⟨c, hc, rfl⟩
        exact hflens c hc⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm, hpF, hcardD]
  have hcov := faceSet_of_cycle_cover R
    (fun pr => (pr.snd, listCyclicNext (tbl pr.snd) pr.fst)) (fun _ => rfl) faces
    hvalid hadj (fun d => hcover d.fst d.snd d.adj) hsum_faces
  have hiso : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun u => by
    have hne : (tbl u).length ≠ 0 := by
      rw [hlen u]
      omega
    cases ht : tbl u with
    | nil => simp [ht] at hne
    | cons w _ =>
      exact ⟨w, by
        change w ∈ tbl u
        rw [ht]
        exact List.mem_cons_self⟩
  have hF_eq : faceCount R = F := by
    unfold faceCount
    rw [hcov.orbit_count, hF, hiso, add_zero]
  have hcomp1 : graphCompCount G = 1 :=
    (rotationSystem_basic_and_bridge_laws G).right.left.mpr hconnG
  refine ⟨G, inferInstance, R, ⟨hconnG, ?_, hdeg, fun O hO => ?_⟩⟩
  · unfold orientableGenus eulerGenus
    rw [hE, hcomp1, hF_eq, Fintype.card_fin]
    omega
  · obtain ⟨c, hc, -, hclen⟩ := hcov.face_eq O hO
    exact hclen.trans (hflens c hc)

private lemma platonic_params_unique.{v} {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : GraphRotationSystem G) (hmap : IsPlatonicSphericalMap p q G R) :
    (p = 3 ∧ q = 3 ∧ Fintype.card V = 4 ∧ G.edgeFinset.card = 6 ∧ faceCount R = 4) ∨
    (p = 3 ∧ q = 4 ∧ Fintype.card V = 6 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 8) ∨
    (p = 4 ∧ q = 3 ∧ Fintype.card V = 8 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 6) ∨
    (p = 3 ∧ q = 5 ∧ Fintype.card V = 12 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 20) ∨
    (p = 5 ∧ q = 3 ∧ Fintype.card V = 20 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 12) := by
  obtain ⟨hconn, hplan, hreg, hface⟩ := hmap
  have hbasic := rotationSystem_basic_and_bridge_laws G
  have hcomp1 : graphCompCount G = 1 := hbasic.right.left.mpr hconn
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  -- Double counting gives `q V = 2 E`, `p F = 2 E`, and Euler gives `V + F = E + 2`.
  have hqV : q * Fintype.card V = 2 * G.edgeFinset.card := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_pos_degree G fun v => by
    rw [hreg v]
    omega
  have hF_eq : faceCount R = (dartFaceSet R).card :=
    (hbasic.right.right.right R).right hiso0
  have hpF : p * faceCount R = 2 * G.edgeFinset.card := by
    have hsumF := (hbasic.right.right.right R).left
    rw [hF_eq, ← hsumF]
    calc
      p * (dartFaceSet R).card = ∑ _O ∈ dartFaceSet R, p := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ O ∈ dartFaceSet R, O.card := Finset.sum_congr rfl fun O hO => (hface O hO).symm
  have heuler := (euler_poincare_and_deleteEdge_laws R).right.right.left
  rw [hplan, hcomp1, mul_zero, add_zero] at heuler
  -- Solve `(p - 2)(q - 2) < 4` over integers `p, q ≥ 3`.
  set nV := Fintype.card V
  set nE := G.edgeFinset.card
  set nF := faceCount R
  have hE_pos : 1 ≤ nE := by nlinarith
  have hkey : p * q * (nV + nF) = 2 * nE * (p + q) := by
    calc
      p * q * (nV + nF) = p * (q * nV) + q * (p * nF) := by ring
      _ = p * (2 * nE) + q * (2 * nE) := by rw [hqV, hpF]
      _ = 2 * nE * (p + q) := by ring
  have hkey2 : p * q * (nE + 2) = 2 * nE * (p + q) := by
    rw [← heuler]
    exact hkey
  have hp2 : p = (p - 2) + 2 := by omega
  have hq2 : q = (q - 2) + 2 := by omega
  have hprod_lt : (p - 2) * (q - 2) < 4 := by
    set a := p - 2
    set b := q - 2
    rw [hp2, hq2] at hkey2
    nlinarith
  have hp_le5 : p ≤ 5 := by nlinarith
  have hq_le5 : q ≤ 5 := by nlinarith
  rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5) with rfl | rfl | rfl <;>
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl
  · left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right
    right
    right
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · right
    right
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · omega
  · omega
  · right
    right
    right
    right
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · omega
  · omega

/-- Complete classification (`iff`) and explicit realizations of all five Platonic regular
spherical maps (`{3, 3}` tetrahedron, `{3, 4}` octahedron, `{4, 3}` cube, `{3, 5}` icosahedron,
and `{5, 3}` dodecahedron). -/
theorem platonic_spherical_maps_classification_iff (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ((∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
        (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
        @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance p q G inst R) ↔
      (p, q) ∈ ([(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)] : List (ℕ × ℕ))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G),
      IsPlatonicSphericalMap p q G R →
        ((p = 3 ∧ q = 3 ∧ Fintype.card V = 4 ∧ G.edgeFinset.card = 6 ∧ faceCount R = 4) ∨
         (p = 3 ∧ q = 4 ∧ Fintype.card V = 6 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 8) ∨
         (p = 4 ∧ q = 3 ∧ Fintype.card V = 8 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 6) ∨
         (p = 3 ∧ q = 5 ∧ Fintype.card V = 12 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 20) ∨
         (p = 5 ∧ q = 3 ∧ Fintype.card V = 20 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 12))) := by
  refine ⟨⟨?_, ?_⟩, fun G _ R hmap => platonic_params_unique hp hq G R hmap⟩
  · rintro ⟨n, G, inst, R, hmap⟩
    have hres :=
      @platonic_params_unique.{0} p q hp hq (Fin n) inferInstance inferInstance G inst R hmap
    rcases hres with
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      decide
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨4, platonic_witness_of_table (p := 3) (q := 3) (E := 6) (F := 4) (by decide) tetTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) tetFaces
        (by decide) (by decide)
        (fun _ => 0) (fun u => if u.val = 0 then 0 else 1) (by decide)
        (by decide) (by decide) (by decide)⟩
    · exact ⟨6, platonic_witness_of_table (p := 3) (q := 4) (E := 12) (F := 8) (by decide) octaTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) octaFaces
        (by decide) (by decide)
        (fun u => if u.val = 5 then 1 else 0)
        (fun u => if u.val = 0 then 0 else if u.val = 5 then 2 else 1) (by decide)
        (by decide) (by decide) (by decide)⟩
    · exact ⟨8, platonic_witness_of_table (p := 4) (q := 3) (E := 12) (F := 6) (by decide) cubeTbl
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) cubeFaces
        (by decide) (by decide)
        (fun u => match u.val with | 2 => 1 | 5 => 1 | 6 => 2 | 7 => 3 | _ => 0)
        (fun u => match u.val with | 0 => 0 | 1 | 3 | 4 => 1 | 2 | 5 | 7 => 2 | _ => 3)
        (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨12, platonic_witness_of_table (p := 3) (q := 5) (E := 30) (F := 20) (by decide)
        icosaTbl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) icosaFaces
        (by decide) (by decide)
        (fun u => match u.val with
          | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 1 | 11 => 10 | _ => 0)
        (fun u => if u.val = 0 then 0 else if u.val ≤ 5 then 1 else if u.val ≤ 10 then 2 else 3)
        (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨20, platonic_witness_of_table (p := 5) (q := 3) (E := 30) (F := 12) (by decide)
        dodecTbl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) dodecFaces
        (by decide) (by decide)
        (fun u => match u.val with
          | 2 => 1 | 3 => 4 | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 5 | 11 => 6 | 12 => 7
          | 13 => 9 | 14 => 5 | 15 => 10 | 16 => 11 | 17 => 12 | 18 => 19 | 19 => 14 | _ => 0)
        (fun u => match u.val with
          | 0 => 0 | 1 | 4 | 5 => 1 | 2 | 3 | 6 | 9 | 10 | 14 => 2
          | 7 | 8 | 11 | 13 | 15 | 19 => 3 | 12 | 16 | 18 => 4 | _ => 5)
        (by decide) (by decide) (by decide) (by decide)⟩

end PlatonicMaps

end Cslib.Combinatorics.PlanarAndRotationSystems
