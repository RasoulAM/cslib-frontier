/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Databases.Relational.Yannakakis
public import CslibFrontier.Foundations.Data.List.SortBy
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide

/-!
# Acyclic query recognition and join-tree construction via GYO reduction

A full conjunctive query is given by a finite family of relation-occurrence schemas
`bag : ι → Finset Attr` (indexed by occurrence identifiers `ι`, so repeated schemas remain
distinct). It admits a *join tree* (`HasJoinTree bag`) when there is a tree `T` on `ι` satisfying
the running-intersection property (`IsJoinTree bag T`): for every attribute `a`, the occurrences
whose bags contain `a` induce a preconnected subgraph of `T`.

The Graham-Yu-Ozsoyoglu (GYO) reduction iteratively identifies an *ear* (`IsEar`): a distinct pair
`(i, j)` of active occurrences such that every attribute shared by `i` with any other active
occurrence lies in `bag j`. Removing an arbitrary ear (even one that is not a leaf of a given
witnessing tree) preserves join-tree existence in both directions
(`hasJoinTree_erase_iff_of_isEar`), and every nontrivial join tree supplies an ear via a leaf
(`exists_ear_of_isJoinTree`).

Using structural fuel recursion on a duplicate-free enumeration of occurrences, GYO both decides
acyclicity (`isAcyclicQuery`, `decidableHasJoinTree`) and incrementally reconstructs an inductive
`JoinTree` paired with a bag-preserving node bijection (`JoinTreePresentation`,
`buildJoinTreeOfList`, `buildJoinTree`). Cast-free table transport via `project` feeds any
occurrence-indexed database instance directly into Yannakakis's full-reducer evaluation
(`JoinTree.reduce` and `JoinTree.evaluate`), characterizing the output rows directly in terms of
membership in every original relation (`JoinTreePresentation.mem_evaluateTables`,
`mem_evaluateAcyclic`).

The algorithm is classical, originating with Graham [Graham1979], Yu and Ozsoyoglu
[YuOzsoyoglu1979], and Beeri, Fagin, Maier, and Yannakakis [BeeriFaginMaierYannakakis1983], paired
here with Yannakakis's algorithm [Yannakakis1981]. The definitions and proofs below are this
library's own set-semantics formulation for full conjunctive queries; the texts of the papers were
not consulted, and no running-time or intermediate-size bounds are claimed.

## Main definitions

* `IsJoinTree`, `HasJoinTree`: graph-theoretic join trees and join-tree existence on occurrence
  identifiers.
* `IsEar`: the GYO ear condition on a finite set of active occurrences.
* `fullSchema`: the union of all occurrence bags in a finite query.
* `JoinTreePresentation`: an inductive `JoinTree` paired with a bag- and root-preserving node
  bijection to the original occurrence index type.
* `buildJoinTreeOfList`, `buildJoinTree`: computable GYO join-tree constructors.
* `isAcyclicQuery`, `decidableHasJoinTree`: order-independent computable acyclicity recognition.
* `JoinTreePresentation.transportTables`, `JoinTreePresentation.evaluateTables`, `evaluateAcyclic`:
  cast-free transport of occurrence-indexed tables into Yannakakis's algorithm.

## Main results

* `exists_ear_of_isJoinTree`, `exists_isEar_of_hasJoinTree`: every nontrivial finite join tree
  supplies a GYO ear.
* `hasJoinTree_subtype_ne_iff_of_ear`, `hasJoinTree_erase_iff_of_isEar`: removing any ear
  preserves join-tree existence in both directions.
* `buildJoinTreeOfList_isSome_iff`, `buildJoinTree_isSome_iff`, `isAcyclicQuery_eq_true_iff`:
  soundness and completeness of executable GYO recognition and join-tree construction.
* `JoinTreePresentation.mem_evaluateTables`, `mem_evaluateAcyclic`: end-to-end correctness of
  GYO join-tree construction followed by Yannakakis's algorithm.
* `JoinTreePresentation.table_reduce_transportTables`: full-reducer property transported back to
  each occurrence's bag.

## References

* [C. Beeri, R. Fagin, D. Maier, and M. Yannakakis, *On the Desirability of Acyclic Database
  Schemes*][BeeriFaginMaierYannakakis1983]
* [M. H. Graham, *On the Universal Relation*][Graham1979]
* [M. Yannakakis, *Algorithms for Acyclic Database Schemes*][Yannakakis1981]
* [C. T. Yu and M. Z. Ozsoyoglu, *An Algorithm for Tree-Query Membership of a Distributed
  Query*][YuOzsoyoglu1979]
-/

public section

namespace Cslib.Database

open Cslib.ForMathlib.SimpleGraph

variable {Attr : Type*} {ι ι' : Type*}

/-! ### Graph-theoretic join trees -/

/-- A graph `T` on relation occurrences `ι` is a join tree for `bag` when `T` is a tree and every
attribute induces a preconnected subgraph on the occurrences whose bags contain it. -/
@[expose] def IsJoinTree (bag : ι → Finset Attr) (T : SimpleGraph ι) : Prop :=
  T.IsTree ∧ ∀ a : Attr, (T.induce {i | a ∈ bag i}).Preconnected

/-- A family of relation-occurrence schemas admits a join tree. Because a tree is connected and
therefore nonempty, an empty occurrence type has no join tree. -/
@[expose] def HasJoinTree (bag : ι → Finset Attr) : Prop :=
  ∃ T : SimpleGraph ι, IsJoinTree bag T

private theorem isJoinTree_comap {bag : ι → Finset Attr} {T : SimpleGraph ι}
    (h : IsJoinTree bag T) (e : ι' ≃ ι) : IsJoinTree (bag ∘ e) (T.comap e) := by
  obtain ⟨hT, hbag⟩ := h
  let iso : T.comap e ≃g T := ⟨e, Iff.rfl⟩
  refine ⟨iso.isTree_iff.mpr hT, fun a => ?_⟩
  let eInd : (T.comap e).induce {j | a ∈ bag (e j)} ≃g T.induce {i | a ∈ bag i} :=
    ⟨Equiv.subtypeEquiv e (fun _ => Iff.rfl), Iff.rfl⟩
  exact eInd.preconnected_iff.mpr (hbag a)

/-- Join-tree existence is invariant under reindexing the relation occurrences by an equivalence. -/
theorem HasJoinTree.iff_of_equiv (e : ι' ≃ ι) (bag : ι → Finset Attr) :
    HasJoinTree (bag ∘ e) ↔ HasJoinTree bag := by
  refine ⟨fun ⟨T, h⟩ => ⟨T.comap e.symm, ?_⟩, fun ⟨T, h⟩ => ⟨T.comap e, isJoinTree_comap h e⟩⟩
  have h' := isJoinTree_comap h e.symm
  have hcomp : (bag ∘ e) ∘ e.symm = bag := by
    funext i
    simp
  rwa [hcomp] at h'

private theorem not_hasJoinTree_of_isEmpty [IsEmpty ι] (bag : ι → Finset Attr) :
    ¬ HasJoinTree bag := by
  rintro ⟨_, hT, _⟩
  exact IsEmpty.elim ‹IsEmpty ι› hT.connected.nonempty.some

private theorem hasJoinTree_of_subsingleton [Subsingleton ι] [Nonempty ι]
    (bag : ι → Finset Attr) : HasJoinTree bag := by
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, fun _ x y => ?_⟩
  rw [Subsingleton.elim x y]

/-! ### GYO ears and ear-removal invariance -/

/-- Occurrence `i` is a GYO ear of `active` with parent `j` when `i` and `j` are distinct active
occurrences and every attribute shared by `i` with any other active occurrence lies in `bag j`. -/
@[expose] def IsEar [DecidableEq Attr] (active : Finset ι) (bag : ι → Finset Attr)
    (i j : ι) : Prop :=
  i ∈ active ∧ j ∈ active ∧ i ≠ j ∧ ∀ k ∈ active, k ≠ i → bag i ∩ bag k ⊆ bag j

/-- The GYO ear predicate on a finite active occurrence set is decidable. -/
instance decidableIsEar [DecidableEq ι] [DecidableEq Attr]
    (active : Finset ι) (bag : ι → Finset Attr) (i j : ι) :
    Decidable (IsEar active bag i j) :=
  inferInstanceAs (Decidable
    (i ∈ active ∧ j ∈ active ∧ i ≠ j ∧ ∀ k ∈ active, k ≠ i → bag i ∩ bag k ⊆ bag j))

/-- Every nontrivial finite join tree has a leaf whose unique neighbor covers every attribute
shared by the leaf with any other occurrence. -/
theorem exists_ear_of_isJoinTree [Finite ι] [Nontrivial ι] [DecidableEq Attr]
    {bag : ι → Finset Attr} {T : SimpleGraph ι} (h : IsJoinTree bag T) :
    ∃ i j : ι, i ≠ j ∧ ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hT, hbag⟩ := h
  obtain ⟨i, hi⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨j, hij, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hi
  refine ⟨i, j, hij.ne, fun k hki a ha => ?_⟩
  obtain ⟨hai, hak⟩ := Finset.mem_inter.mp ha
  obtain ⟨w⟩ := hbag a ⟨i, hai⟩ ⟨k, hak⟩
  cases w with
  | nil => exact (hki rfl).elim
  | @cons _ y _ hiy _ =>
    have hyj : y.val = j := huniq y.val hiy
    exact hyj ▸ y.property

/-- Any active set of at least two occurrences admitting a join tree contains a GYO ear. -/
theorem exists_isEar_of_hasJoinTree [DecidableEq Attr] {active : Finset ι}
    {bag : ι → Finset Attr} (hcard : 2 ≤ active.card)
    (h : HasJoinTree (fun k : active => bag k.val)) :
    ∃ i j : ι, IsEar active bag i j := by
  have : Nontrivial active := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
    omega
  obtain ⟨T, hT⟩ := h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hcov⟩ := exists_ear_of_isJoinTree hT
  refine ⟨i, j, hi, hj, fun hEq => hij (Subtype.ext hEq), fun k hk hki => ?_⟩
  exact hcov ⟨k, hk⟩ (fun hEq => hki (congrArg Subtype.val hEq))

/-- In a join tree rooted at `j`, any attribute shared by an ear `i` with another occurrence lies
in the bag of `i`'s parent `hT.parent j i`. -/
private theorem mem_bag_parent_of_ear [DecidableEq Attr] {bag : ι → Finset Attr}
    {T : SimpleGraph ι} (hT : T.IsTree)
    (hbag : ∀ a : Attr, (T.induce {k | a ∈ bag k}).Preconnected)
    {i j u : ι} (hij : i ≠ j) (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j)
    (hui : u ≠ i) {a : Attr} (ha : a ∈ bag i ∩ bag u) :
    a ∈ bag (hT.parent j i) := by
  have haj : a ∈ bag j := hcov u hui ha
  have hai : a ∈ bag i := (Finset.mem_inter.mp ha).1
  obtain ⟨w⟩ := hbag a ⟨i, hai⟩ ⟨j, haj⟩
  have hadj : T.Adj i (hT.parent j i) := hT.adj_parent j hij
  have hi_side : i ∈ hT.treeSide i (hT.parent j i) := hT.self_mem_treeSide_of_adj hadj
  have hj_not : j ∉ hT.treeSide i (hT.parent j i) := by
    rw [hT.mem_treeSide]
    have hlen := hT.length_pathTo_parent j hij
    omega
  exact (mem_of_induce_walk_crosses_treeSide hT hadj w hi_side hj_not).2

/-- Re-parent every child of `i` to `hT.parent j i` after deleting `i` from a tree rooted at `j`. -/
private noncomputable def contractParent {T : SimpleGraph ι} (hT : T.IsTree)
    {i j : ι} (hij : i ≠ j) (x : {k : ι // k ≠ i}) : {k : ι // k ≠ i} :=
  letI := Classical.decEq ι
  if h : hT.parent j x.val = i then
    ⟨hT.parent j i, (hT.adj_parent j hij).ne.symm⟩
  else
    ⟨hT.parent j x.val, h⟩

private theorem contractParent_root {T : SimpleGraph ι} (hT : T.IsTree) {i j : ι} (hij : i ≠ j) :
    contractParent hT hij ⟨j, hij.symm⟩ = ⟨j, hij.symm⟩ := by
  apply Subtype.ext
  simp [contractParent, hij.symm]

private theorem rank_contractParent_lt {T : SimpleGraph ι} (hT : T.IsTree)
    {i j : ι} (hij : i ≠ j) (x : {k : ι // k ≠ i}) (hx : x ≠ ⟨j, hij.symm⟩) :
    (hT.pathTo j (contractParent hT hij x).val).length < (hT.pathTo j x.val).length := by
  have hxj : x.val ≠ j := fun h => hx (Subtype.ext h)
  have hlen₁ := hT.length_pathTo_parent j hxj
  by_cases hpi : hT.parent j x.val = i
  · have hlen₂ := hT.length_pathTo_parent j hij
    have hval : (contractParent hT hij x).val = hT.parent j i := by
      simp [contractParent, hpi]
    rw [hval]
    rw [hpi] at hlen₁
    omega
  · have hval : (contractParent hT hij x).val = hT.parent j x.val := by
      simp [contractParent, hpi]
    rw [hval]
    omega

private noncomputable def contractLift {bag : ι → Finset Attr} {T : SimpleGraph ι}
    (hT : T.IsTree) {i j : ι} (hij : i ≠ j) {a : Attr}
    (hp0 : a ∈ bag i → a ∈ bag (hT.parent j i))
    (k : {k : ι // a ∈ bag k}) : {x : {k : ι // k ≠ i} // a ∈ bag x.val} :=
  letI := Classical.decEq ι
  if hk : k.val = i then
    ⟨⟨hT.parent j i, (hT.adj_parent j hij).ne.symm⟩, hp0 (hk ▸ k.property)⟩
  else
    ⟨⟨k.val, hk⟩, k.property⟩

private theorem reachable_contractParent_step {bag : ι → Finset Attr}
    {T : SimpleGraph ι} (hT : T.IsTree) {i j : ι} (hij : i ≠ j) {a : Attr}
    (hp0 : a ∈ bag i → a ∈ bag (hT.parent j i))
    {x y : {k : ι // a ∈ bag k}} (hxj : x.val ≠ j) (hpx : hT.parent j x.val = y.val) :
    ((SimpleGraph.parentGraph (contractParent hT hij)).induce
      {z : {k : ι // k ≠ i} | a ∈ bag z.val}).Reachable
      (contractLift hT hij hp0 x) (contractLift hT hij hp0 y) := by
  classical
  let T' := SimpleGraph.parentGraph (contractParent hT hij)
  let S' : Set {k : ι // k ≠ i} := {z | a ∈ bag z.val}
  by_cases hxi : x.val = i
  · have hyval : y.val = hT.parent j i := by rw [← hpx, hxi]
    have hne : hT.parent j i ≠ i := (hT.adj_parent j hij).ne.symm
    have heq : contractLift hT hij hp0 x = contractLift hT hij hp0 y := by
      apply Subtype.ext
      apply Subtype.ext
      simp [contractLift, hxi, hyval, hne]
    rw [heq]
  · have hne : (⟨x.val, hxi⟩ : {k : ι // k ≠ i}) ≠ ⟨j, hij.symm⟩ :=
      fun h => hxj (congrArg Subtype.val h)
    have hadj : T'.Adj ⟨x.val, hxi⟩ (contractParent hT hij ⟨x.val, hxi⟩) :=
      (SimpleGraph.parentGraph_adj_of_rank
        (rk := fun z : {k : ι // k ≠ i} => (hT.pathTo j z.val).length)
        (contractParent_root hT hij) (rank_contractParent_lt hT hij)).mpr (Or.inl ⟨hne, rfl⟩)
    have hcp : contractParent hT hij ⟨x.val, hxi⟩ = (contractLift hT hij hp0 y).val := by
      by_cases hyi : y.val = i
      · apply Subtype.ext
        simp [contractParent, hpx, hyi, contractLift]
      · apply Subtype.ext
        simp [contractParent, hpx, hyi, contractLift]
    have hreach : (T'.induce S').Adj (contractLift hT hij hp0 x) (contractLift hT hij hp0 y) := by
      change T'.Adj (contractLift hT hij hp0 x).val (contractLift hT hij hp0 y).val
      rw [← hcp]
      have hlx : (contractLift hT hij hp0 x).val = ⟨x.val, hxi⟩ := by simp [contractLift, hxi]
      rw [hlx]
      exact hadj
    exact hreach.reachable

private theorem preconnected_parentGraph_contractParent [DecidableEq Attr]
    {bag : ι → Finset Attr} {T : SimpleGraph ι} (hT : T.IsTree)
    (hbag : ∀ a : Attr, (T.induce {k | a ∈ bag k}).Preconnected)
    {i j : ι} (hij : i ≠ j) (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j) (a : Attr) :
    ((SimpleGraph.parentGraph (contractParent hT hij)).induce
      {x : {k : ι // k ≠ i} | a ∈ bag x.val}).Preconnected := by
  intro u v
  have hp0 : a ∈ bag i → a ∈ bag (hT.parent j i) := fun hai =>
    mem_bag_parent_of_ear hT hbag hij hcov u.val.property (Finset.mem_inter.mpr ⟨hai, u.property⟩)
  have hlift {x y : {k : ι // a ∈ bag k}} (w : (T.induce {k | a ∈ bag k}).Walk x y) :
      ((SimpleGraph.parentGraph (contractParent hT hij)).induce
        {z : {k : ι // k ≠ i} | a ∈ bag z.val}).Reachable
        (contractLift hT hij hp0 x) (contractLift hT hij hp0 y) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      rcases (hT.adj_iff_parent j).mp hxy with ⟨hxj, hpx⟩ | ⟨hyj, hpy⟩
      · exact (reachable_contractParent_step hT hij hp0 hxj hpx).trans ih
      · exact (reachable_contractParent_step hT hij hp0 hyj hpy).symm.trans ih
  obtain ⟨w⟩ := hbag a ⟨u.val.val, u.property⟩ ⟨v.val.val, v.property⟩
  have hself (z : {x : {k : ι // k ≠ i} // a ∈ bag x.val}) :
      contractLift hT hij hp0 ⟨z.val.val, z.property⟩ = z :=
    Subtype.ext (by simp [contractLift, z.val.property])
  simpa only [hself u, hself v] using hlift w

private theorem isAcyclic_map_subtype {P : ι → Prop} {G : SimpleGraph {k : ι // P k}}
    (hG : G.IsAcyclic) : (G.map (Function.Embedding.subtype P)).IsAcyclic := fun _ c hc => by
  classical
  have hP : ∀ u ∈ c.support, P u := fun u hu => by
    obtain ⟨a, -, -, rfl, -⟩ :=
      (SimpleGraph.map_adj ..).mp ((c.rotate u hu).adj_snd (hc.rotate hu).not_nil)
    exact a.property
  let f : (G.map (Function.Embedding.subtype P)).induce {k | P k} →g G :=
    ⟨id, fun h => by
      obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp h
      rwa [← Subtype.ext ha, ← Subtype.ext hb]⟩
  exact hG _ ((SimpleGraph.Walk.IsCycle.of_map
    (f := (SimpleGraph.Embedding.induce _).toHom) (p := c.induce {k | P k} hP)
    (by rwa [SimpleGraph.Walk.map_induce])).map (f := f) Function.injective_id)

/-- Removing an ear `i` (with parent `j`) preserves join-tree existence in both directions on an
arbitrary occurrence index type, even when `i` is an internal (non-leaf) node of a witnessing join
tree. -/
theorem hasJoinTree_subtype_ne_iff_of_ear [DecidableEq Attr]
    {bag : ι → Finset Attr} {i j : ι} (hij : i ≠ j)
    (hcov : ∀ k : ι, k ≠ i → bag i ∩ bag k ⊆ bag j) :
    HasJoinTree (fun k : {k : ι // k ≠ i} => bag k.val) ↔ HasJoinTree bag := by
  classical
  constructor
  · rintro ⟨T₀, hT₀, hbag₀⟩
    let T₀' : SimpleGraph ι := T₀.map (Function.Embedding.subtype (· ≠ i))
    let T : SimpleGraph ι := T₀' ⊔ SimpleGraph.edge i j
    let emb : T₀ →g T :=
      ⟨Subtype.val, fun h => Or.inl ((SimpleGraph.map_adj ..).mpr ⟨_, _, h, rfl, rfl⟩)⟩
    have hadj_ij : T.Adj i j := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hij⟩)
    have hreach (u : ι) : T.Reachable u j :=
      if hu : u = i then hu ▸ hadj_ij.reachable else (hT₀.connected ⟨u, hu⟩ ⟨j, hij.symm⟩).map emb
    have hnreach : ¬ T₀'.Reachable i j := fun ⟨w⟩ => by
      cases w with
      | nil => exact hij rfl
      | cons hadj _ =>
        obtain ⟨a, -, -, ha, -⟩ := (SimpleGraph.map_adj ..).mp hadj
        exact a.property ha
    refine ⟨T, ⟨{ preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨j⟩ },
      (isAcyclic_map_subtype hT₀.isAcyclic).sup_edge_of_not_reachable hnreach⟩, fun a u v => ?_⟩
    let embA : (T₀.induce {x : {k : ι // k ≠ i} | a ∈ bag x.val}) →g (T.induce {k | a ∈ bag k}) :=
      ⟨fun x => ⟨x.val.val, x.property⟩,
        fun h => Or.inl ((SimpleGraph.map_adj ..).mpr ⟨_, _, h, rfl, rfl⟩)⟩
    have hfrom_i {u w : {k : ι // a ∈ bag k}} (hu : u.val = i) (hw : w.val ≠ i) :
        (T.induce {k | a ∈ bag k}).Reachable u w :=
      let haj := hcov w.val hw (Finset.mem_inter.mpr ⟨hu ▸ u.property, w.property⟩)
      (SimpleGraph.Adj.reachable (G := T.induce {k | a ∈ bag k})
        (v := ⟨j, haj⟩) (hu.symm ▸ hadj_ij : T.Adj u.val j)).trans
        ((hbag₀ a ⟨⟨j, hij.symm⟩, haj⟩ ⟨⟨w.val, hw⟩, w.property⟩).map embA)
    by_cases hu : u.val = i <;> by_cases hv : v.val = i
    · rw [Subtype.ext (hu.trans hv.symm)]
    · exact hfrom_i hu hv
    · exact (hfrom_i hv hu).symm
    · exact (hbag₀ a ⟨⟨u.val, hu⟩, u.property⟩ ⟨⟨v.val, hv⟩, v.property⟩).map embA
  · rintro ⟨T, hT, hbag⟩
    exact ⟨SimpleGraph.parentGraph (contractParent hT hij),
      SimpleGraph.parentGraph_isTree_of_rank
        (rk := fun x : {k : ι // k ≠ i} => (hT.pathTo j x.val).length)
        (contractParent_root hT hij) (rank_contractParent_lt hT hij),
      preconnected_parentGraph_contractParent hT hbag hij hcov⟩

/-- Active-`Finset` form of ear-removal invariance: erasing any GYO ear from `active` preserves
join-tree existence in both directions. -/
theorem hasJoinTree_erase_iff_of_isEar [DecidableEq ι] [DecidableEq Attr]
    {active : Finset ι} {bag : ι → Finset Attr} {i j : ι} (hear : IsEar active bag i j) :
    HasJoinTree (fun k : active.erase i => bag k.val) ↔
      HasJoinTree (fun k : active => bag k.val) := by
  obtain ⟨hi, hj, hij, hcov⟩ := hear
  let e : {k : active // k ≠ ⟨i, hi⟩} ≃ active.erase i :=
    { toFun := fun k =>
        ⟨k.val.val, Finset.mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩⟩
      invFun := fun k =>
        ⟨⟨k.val, Finset.mem_of_mem_erase k.property⟩,
          fun h => (Finset.mem_erase.mp k.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : HasJoinTree (fun k : active.erase i => bag k.val) ↔
      HasJoinTree (fun k : {k : active // k ≠ ⟨i, hi⟩} => bag k.val.val) :=
    (HasJoinTree.iff_of_equiv e (fun k : active.erase i => bag k.val)).symm
  refine h1.trans (hasJoinTree_subtype_ne_iff_of_ear
    (bag := fun k : active => bag k.val) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun h => hij (congrArg Subtype.val h)) ?_)
  intro k hki
  exact hcov k.val k.property (fun h => hki (Subtype.ext h))

/-! ### Full schema and join-tree presentations -/

/-- The full schema of a finite query: the union of all occurrence bags. -/
@[expose] def fullSchema [Fintype ι] [DecidableEq Attr] (bag : ι → Finset Attr) : Finset Attr :=
  Finset.univ.biUnion bag

/-- Every occurrence's bag is contained in `fullSchema bag`. -/
theorem subset_fullSchema [Fintype ι] [DecidableEq Attr] (bag : ι → Finset Attr) (i : ι) :
    bag i ⊆ fullSchema bag :=
  Finset.subset_biUnion_of_mem bag (Finset.mem_univ i)

/-- An attribute belongs to `fullSchema bag` if and only if it belongs to some occurrence's bag. -/
@[simp] theorem mem_fullSchema [Fintype ι] [DecidableEq Attr]
    {bag : ι → Finset Attr} {a : Attr} :
    a ∈ fullSchema bag ↔ ∃ i : ι, a ∈ bag i := by
  simp [fullSchema]

/-- An inductive `JoinTree` presenting a relation-occurrence family `bag : ι → Finset Attr`,
paired with a bijection between tree nodes and occurrences preserving bags and the root. -/
structure JoinTreePresentation [DecidableEq Attr] (bag : ι → Finset Attr) where
  /-- The relation occurrence placed at the root of `tree`. -/
  root : ι
  /-- The union of all bags in `tree`. -/
  schema : Finset Attr
  /-- The inductive join tree rooted at `bag root`. -/
  tree : JoinTree (bag root) schema
  /-- Bijection between tree nodes and relation occurrences. -/
  equiv : tree.Node ≃ ι
  /-- Each tree node carries the bag of its corresponding relation occurrence. -/
  bag_eq : ∀ x : tree.Node, tree.bag x = bag (equiv x)
  /-- The root node corresponds to `root`. -/
  root_eq : equiv tree.rootNode = root

namespace JoinTreePresentation

variable [DecidableEq Attr] {bag : ι → Finset Attr}

/-- Evaluating `tree.bag` at the node corresponding to occurrence `i` recovers `bag i`. -/
@[simp, scoped grind =]
theorem bag_symm (pres : JoinTreePresentation bag) (i : ι) :
    pres.tree.bag (pres.equiv.symm i) = bag i := by
  simp [pres.bag_eq]

/-- Every `JoinTreePresentation` witnesses graph-theoretic join-tree existence. -/
theorem hasJoinTree (pres : JoinTreePresentation bag) : HasJoinTree bag := by
  refine (HasJoinTree.iff_of_equiv pres.equiv bag).mp ⟨pres.tree.graph, pres.tree.isTree_graph, ?_⟩
  intro a
  have hset : {x : pres.tree.Node | a ∈ (bag ∘ pres.equiv) x} =
      {x : pres.tree.Node | a ∈ pres.tree.bag x} := by
    ext x
    simp [pres.bag_eq]
  rw [hset]
  exact pres.tree.preconnected_bag a

/-- The schema accumulated by a `JoinTreePresentation` equals `fullSchema bag`. -/
theorem schema_eq_fullSchema [Fintype ι] (pres : JoinTreePresentation bag) :
    pres.schema = fullSchema bag := by
  ext a
  rw [mem_fullSchema]
  refine ⟨fun ha => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := pres.tree.exists_mem_bag ha
    exact ⟨pres.equiv x, (pres.bag_eq x).subset hx⟩
  · exact pres.tree.bag_subset (pres.equiv.symm i) (by simpa using hi)

/-- Reindex a join-tree presentation along an equivalence of relation occurrences. -/
@[expose] def reindex {e : ι' ≃ ι} (pres : JoinTreePresentation (bag ∘ e)) :
    JoinTreePresentation bag where
  root := e pres.root
  schema := pres.schema
  tree := pres.tree
  equiv := pres.equiv.trans e
  bag_eq x := pres.bag_eq x
  root_eq := congrArg e pres.root_eq

end JoinTreePresentation

/-! ### Computable GYO recognition and incremental `JoinTree` construction -/

private theorem sep_attach_left [DecidableEq Attr] {R S₁ T U B : Finset Attr}
    {p₁ : JoinTree R S₁} {x₁ : p₁.Node} (sep : S₁ ∩ U ⊆ R ∩ T)
    (hsep : (S₁ ∪ U) ∩ B ⊆ p₁.bag x₁) : (S₁ ∪ B) ∩ U ⊆ R ∩ T := by
  intro a ha
  obtain ⟨ha₁, haU⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp ha₁ with haS₁ | haB
  · exact sep (Finset.mem_inter.mpr ⟨haS₁, haU⟩)
  · have hax : a ∈ p₁.bag x₁ :=
      hsep (Finset.mem_inter.mpr ⟨Finset.mem_union_right S₁ haU, haB⟩)
    exact sep (Finset.mem_inter.mpr ⟨p₁.bag_subset x₁ hax, haU⟩)

private theorem sep_attach_right [DecidableEq Attr] {R S₁ T U B : Finset Attr}
    {p₂ : JoinTree T U} {x₂ : p₂.Node} (sep : S₁ ∩ U ⊆ R ∩ T)
    (hsep : (S₁ ∪ U) ∩ B ⊆ p₂.bag x₂) : S₁ ∩ (U ∪ B) ⊆ R ∩ T := by
  intro a ha
  obtain ⟨haS₁, ha₂⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp ha₂ with haU | haB
  · exact sep (Finset.mem_inter.mpr ⟨haS₁, haU⟩)
  · have hax : a ∈ p₂.bag x₂ :=
      hsep (Finset.mem_inter.mpr ⟨Finset.mem_union_left U haS₁, haB⟩)
    exact sep (Finset.mem_inter.mpr ⟨haS₁, p₂.bag_subset x₂ hax⟩)

private theorem findEar_eq_some [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr} {i j : ι}
    (hf : (active.findSome? fun u =>
      (active.find? fun v =>
        decide (u ≠ v) &&
          active.all fun k => decide (k = u ∨ bag u ∩ bag k ⊆ bag v)).map (u, ·)) =
      some (i, j)) :
    IsEar active.toFinset bag i j := by
  obtain ⟨i', hi', hmap⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨j', hj', heq⟩ := Option.map_eq_some_iff.mp hmap
  cases heq
  have hj_mem : j ∈ active := List.mem_of_find?_eq_some hj'
  have hpred := List.find?_some hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpred
  refine ⟨List.mem_toFinset.mpr hi', List.mem_toFinset.mpr hj_mem, hpred.1, fun k hk hki => ?_⟩
  exact (hpred.2 k (List.mem_toFinset.mp hk)).resolve_left hki

private theorem findEar_eq_none [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr}
    (hf : (active.findSome? fun u =>
      (active.find? fun v =>
        decide (u ≠ v) &&
          active.all fun k => decide (k = u ∨ bag u ∩ bag k ⊆ bag v)).map (u, ·)) = none)
    {i j : ι} : ¬ IsEar active.toFinset bag i j := by
  rintro ⟨hi, hj, hij, hcov⟩
  have hnone := List.findSome?_eq_none_iff.mp hf i (List.mem_toFinset.mp hi)
  have hfnone := Option.map_eq_none_iff.mp hnone
  have hfalse := List.find?_eq_none.mp hfnone j (List.mem_toFinset.mp hj)
  apply hfalse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hij, fun k hk => ?_⟩
  by_cases hki : k = i
  · exact Or.inl hki
  · exact Or.inr (hcov k (List.mem_toFinset.mpr hk) hki)

private theorem ear_attach_sep [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} (hnd : active.Nodup) {bag : ι → Finset Attr}
    {i j : ι} (hear : IsEar active.toFinset bag i j)
    (pres : JoinTreePresentation (fun k : {k : ι // k ∈ active.erase i} => bag k.val)) :
    pres.schema ∩ bag i ⊆
      pres.tree.bag (pres.equiv.symm
        ⟨j, hnd.mem_erase_iff.mpr ⟨hear.2.2.1.symm, List.mem_toFinset.mp hear.2.1⟩⟩) := by
  intro attr ha
  obtain ⟨haS, hai⟩ := Finset.mem_inter.mp ha
  obtain ⟨y, hy⟩ := pres.tree.exists_mem_bag haS
  have hay : attr ∈ bag (pres.equiv y).val := (pres.bag_eq y).subset hy
  obtain ⟨hyi, hymem⟩ := hnd.mem_erase_iff.mp (pres.equiv y).property
  have haj : attr ∈ bag j :=
    hear.2.2.2 (pres.equiv y).val (List.mem_toFinset.mpr hymem) hyi
      (Finset.mem_inter.mpr ⟨hai, hay⟩)
  simpa only [pres.bag_symm] using haj

private theorem ear_erase_length_le [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr} {i j : ι} {n : ℕ}
    (hear : IsEar active.toFinset bag i j) (hlen : active.length ≤ n + 1) :
    (active.erase i).length ≤ n := by
  have := List.length_erase_of_mem (List.mem_toFinset.mp hear.1)
  omega

private theorem attachLeafAt_inl_bag_eq [DecidableEq Attr] {R S₁ T U B schema₁ : Finset Attr}
    {p₁ : JoinTree R S₁} {p₂ : JoinTree T U} {tree₁ : JoinTree R schema₁}
    {e₁ : tree₁.Node ≃ p₁.Node ⊕ Unit}
    (hbag₁ : ∀ y : tree₁.Node, tree₁.bag y = Sum.elim p₁.bag (fun _ => B) (e₁ y))
    {hsep' : schema₁ ∩ U ⊆ R ∩ T}
    (y : (JoinTree.attach tree₁ p₂ hsep').Node) :
    (JoinTree.attach tree₁ p₂ hsep').bag y =
      Sum.elim (Sum.elim p₁.bag p₂.bag) (fun _ => B)
        (((e₁.sumCongr (Equiv.refl p₂.Node)).trans
          ((Equiv.sumAssoc p₁.Node Unit p₂.Node).trans
            (((Equiv.refl p₁.Node).sumCongr (Equiv.sumComm Unit p₂.Node)).trans
              (Equiv.sumAssoc p₁.Node p₂.Node Unit).symm))) y) := by
  cases y with
  | inl y₁ =>
    change tree₁.bag y₁ = _
    rw [hbag₁ y₁]
    cases h : e₁ y₁ <;> simp [h]
  | inr _ => rfl

private theorem attachLeafAt_inr_bag_eq [DecidableEq Attr] {R S₁ T U B schema₂ : Finset Attr}
    {p₁ : JoinTree R S₁} {p₂ : JoinTree T U} {tree₂ : JoinTree T schema₂}
    {e₂ : tree₂.Node ≃ p₂.Node ⊕ Unit}
    (hbag₂ : ∀ y : tree₂.Node, tree₂.bag y = Sum.elim p₂.bag (fun _ => B) (e₂ y))
    {hsep' : S₁ ∩ schema₂ ⊆ R ∩ T}
    (y : (JoinTree.attach p₁ tree₂ hsep').Node) :
    (JoinTree.attach p₁ tree₂ hsep').bag y =
      Sum.elim (Sum.elim p₁.bag p₂.bag) (fun _ => B)
        ((((Equiv.refl p₁.Node).sumCongr e₂).trans
          (Equiv.sumAssoc p₁.Node p₂.Node Unit).symm) y) := by
  cases y with
  | inl _ => rfl
  | inr y₂ =>
    change tree₂.bag y₂ = Sum.elim (Sum.elim p₁.bag p₂.bag) (fun _ => B)
      ((Equiv.sumAssoc p₁.Node p₂.Node Unit).symm (.inr (e₂ y₂)))
    rw [hbag₂ y₂]
    cases e₂ y₂ <;> rfl

private theorem ear_attach_bag_eq [DecidableEq ι] [DecidableEq Attr]
    {active : List ι} {bag : ι → Finset Attr} {i : ι}
    {pres : JoinTreePresentation (fun k : {k : ι // k ∈ active.erase i} => bag k.val)}
    {attSchema : Finset Attr} {attTree : JoinTree (bag pres.root.val) attSchema}
    {attEquiv : attTree.Node ≃ pres.tree.Node ⊕ Unit}
    (attBag : ∀ y : attTree.Node,
      attTree.bag y = Sum.elim pres.tree.bag (fun _ => bag i) (attEquiv y))
    {eSub : {k : ι // k ∈ active.erase i} ⊕ Unit ≃ {k : ι // k ∈ active}}
    (heL : ∀ k : {k : ι // k ∈ active.erase i}, (eSub (.inl k)).val = k.val)
    (heR : (eSub (.inr ())).val = i)
    (y : attTree.Node) :
    attTree.bag y =
      bag ((attEquiv.trans ((pres.equiv.sumCongr (Equiv.refl Unit)).trans eSub)) y).val := by
  have hb := attBag y
  cases h : attEquiv y with
  | inl z => simp [hb, h, pres.bag_eq, heL]
  | inr u => simp [hb, h, heR]

/-- Run GYO ear removal along a duplicate-free enumeration `occ` of all relation occurrences,
returning a `JoinTreePresentation` when the query is acyclic and `none` otherwise. -/
@[expose] def buildJoinTreeOfList [DecidableEq ι] [DecidableEq Attr]
    (occ : List ι) (hnd : occ.Nodup) (hmem : ∀ i : ι, i ∈ occ)
    (bag : ι → Finset Attr) : Option (JoinTreePresentation bag) :=
  let e : {k : ι // k ∈ occ} ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, hmem i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (go bag occ.length occ hnd le_rfl).map (JoinTreePresentation.reindex (e := e))
where
  /-- Attach a new leaf bag `B` below node `x` of `p` satisfying `S ∩ B ⊆ p.bag x`, returning the
  extended schema, tree, and bag- and root-preserving node equivalence. -/
  attachLeafAt :
      {R S : Finset Attr} → (p : JoinTree R S) → (B : Finset Attr) → (x : p.Node) →
      (S ∩ B ⊆ p.bag x) →
      Σ (schema : Finset Attr) (tree : JoinTree R schema),
        { e : tree.Node ≃ p.Node ⊕ Unit //
          schema = S ∪ B ∧
          (∀ y : tree.Node, tree.bag y = Sum.elim p.bag (fun _ => B) (e y)) ∧
          e tree.rootNode = Sum.inl p.rootNode }
    | R, _, .leaf _, B, _, _ =>
        ⟨R ∪ B, JoinTree.attach (.leaf R) (.leaf B) (Finset.Subset.refl _),
          ⟨Equiv.refl _, rfl, fun y => by cases y <;> rfl, rfl⟩⟩
    | R, _, .attach (S := S₁) (T := T) (U := U) p₁ p₂ sep, B, x, hsep =>
        match x, hsep with
        | .inl x₁, hsep =>
          let ⟨schema₁, tree₁, ⟨e₁, hschema₁, hbag₁, hroot₁⟩⟩ :=
            attachLeafAt p₁ B x₁
              ((Finset.inter_subset_inter_right (Finset.subset_union_left (s₂ := U))).trans hsep)
          let swapRight : (p₁.Node ⊕ Unit) ⊕ p₂.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
            (Equiv.sumAssoc p₁.Node Unit p₂.Node).trans
              (((Equiv.refl p₁.Node).sumCongr (Equiv.sumComm Unit p₂.Node)).trans
                (Equiv.sumAssoc p₁.Node p₂.Node Unit).symm)
          let e : tree₁.Node ⊕ p₂.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
            (e₁.sumCongr (Equiv.refl p₂.Node)).trans swapRight
          have hsep' : schema₁ ∩ U ⊆ R ∩ T := by exact hschema₁.symm ▸ sep_attach_left sep hsep
          ⟨schema₁ ∪ U, JoinTree.attach tree₁ p₂ hsep',
            ⟨e, by rw [hschema₁, Finset.union_right_comm],
              by exact attachLeafAt_inl_bag_eq hbag₁,
              by exact congrArg (swapRight ∘ Sum.inl) hroot₁⟩⟩
        | .inr x₂, hsep =>
          let ⟨schema₂, tree₂, ⟨e₂, hschema₂, hbag₂, _⟩⟩ :=
            attachLeafAt p₂ B x₂
              ((Finset.inter_subset_inter_right (Finset.subset_union_right (s₁ := S₁))).trans hsep)
          let e : p₁.Node ⊕ tree₂.Node ≃ (p₁.Node ⊕ p₂.Node) ⊕ Unit :=
            ((Equiv.refl p₁.Node).sumCongr e₂).trans
              (Equiv.sumAssoc p₁.Node p₂.Node Unit).symm
          have hsep' : S₁ ∩ schema₂ ⊆ R ∩ T := by exact hschema₂.symm ▸ sep_attach_right sep hsep
          ⟨S₁ ∪ schema₂, JoinTree.attach p₁ tree₂ hsep',
            ⟨e, by rw [hschema₂, Finset.union_assoc],
              by exact attachLeafAt_inr_bag_eq hbag₂, rfl⟩⟩
  /-- Sufficient-fuel structural recursion implementing GYO ear removal and join-tree
  reconstruction on `active` (`active.length ≤ n`). -/
  go (bag : ι → Finset Attr) :
      (n : ℕ) → (active : List ι) → active.Nodup → active.length ≤ n →
      Option (JoinTreePresentation (fun k : {k : ι // k ∈ active} => bag k.val))
    | 0, _, _, _ => none
    | _ + 1, [], _, _ => none
    | _ + 1, [r], _, _ =>
        some
          { root := ⟨r, List.mem_singleton_self r⟩
            schema := bag r
            tree := .leaf (bag r)
            equiv :=
              { toFun := fun _ => ⟨r, List.mem_singleton_self r⟩
                invFun := fun _ => ()
                left_inv := fun _ => rfl
                right_inv := fun ⟨_, hk⟩ => Subtype.ext (List.mem_singleton.mp hk).symm }
            bag_eq := fun _ => rfl
            root_eq := rfl }
    | n + 1, a :: b :: rest, hnd, hlen =>
        match hf : ((a :: b :: rest).findSome? fun u =>
          ((a :: b :: rest).find? fun v =>
            decide (u ≠ v) &&
              (a :: b :: rest).all fun k =>
                decide (k = u ∨ bag u ∩ bag k ⊆ bag v)).map (u, ·)) with
        | none => none
        | some (i, j) =>
            have hear : IsEar (a :: b :: rest).toFinset bag i j := by exact findEar_eq_some hf
            have hlen' : ((a :: b :: rest).erase i).length ≤ n := by
              exact ear_erase_length_le hear hlen
            (go bag n ((a :: b :: rest).erase i) (hnd.erase i) hlen').map fun pres =>
              let hi : i ∈ a :: b :: rest := List.mem_toFinset.mp hear.1
              let j' : {k : ι // k ∈ (a :: b :: rest).erase i} :=
                ⟨j, hnd.mem_erase_iff.mpr ⟨hear.2.2.1.symm, List.mem_toFinset.mp hear.2.1⟩⟩
              let ⟨attSchema, attTree, ⟨attEquiv, _, attBag, attRoot⟩⟩ :=
                attachLeafAt pres.tree (bag i) (pres.equiv.symm j')
                  (by exact ear_attach_sep hnd hear pres)
              let i' : {k : ι // k ∈ a :: b :: rest} := ⟨i, hi⟩
              let eErase :
                  {k : ι // k ∈ (a :: b :: rest).erase i} ≃
                    {x : {k : ι // k ∈ a :: b :: rest} // x ≠ i'} :=
                (Equiv.subtypeEquivRight fun _ => hnd.mem_erase_iff.trans and_comm).trans
                  ((Equiv.subtypeSubtypeEquivSubtypeInter
                      (· ∈ a :: b :: rest) (· ≠ i'.val)).symm.trans
                    (Equiv.subtypeEquivRight fun _ => Subtype.coe_ne_coe))
              let eSub :
                  {k : ι // k ∈ (a :: b :: rest).erase i} ⊕ Unit ≃
                    {k : ι // k ∈ a :: b :: rest} :=
                (eErase.sumCongr (Equiv.refl Unit)).trans (Equiv.subtypeNeSumPUnit.{0} i')
              let E : attTree.Node ≃ {k : ι // k ∈ a :: b :: rest} :=
                attEquiv.trans ((pres.equiv.sumCongr (Equiv.refl Unit)).trans eSub)
              { root := ⟨pres.root.val, List.mem_of_mem_erase pres.root.property⟩
                schema := attSchema
                tree := attTree
                equiv := E
                bag_eq := by exact ear_attach_bag_eq attBag (fun _ => rfl) rfl
                root_eq :=
                  (congrArg ((pres.equiv.sumCongr (Equiv.refl Unit)).trans eSub) attRoot).trans
                    (congrArg (eSub ∘ Sum.inl) pres.root_eq) }

private theorem isSome_buildJoinTreeOfList_go_iff [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) :
    ∀ (n : ℕ) (active : List ι) (hnd : active.Nodup) (hlen : active.length ≤ n),
      ((buildJoinTreeOfList.go bag n active hnd hlen).isSome ↔
        HasJoinTree (fun k : active.toFinset => bag k.val))
  | 0, active, _, hlen => by
    have hnil : active = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have : IsEmpty ([] : List ι).toFinset := ⟨fun ⟨_, h⟩ => by simp at h⟩
    exact iff_of_false (by simp [buildJoinTreeOfList.go]) (not_hasJoinTree_of_isEmpty _)
  | _ + 1, [], _, _ => by
    have : IsEmpty ([] : List ι).toFinset := ⟨fun ⟨_, h⟩ => by simp at h⟩
    exact iff_of_false (by simp [buildJoinTreeOfList.go]) (not_hasJoinTree_of_isEmpty _)
  | _ + 1, [r], _, _ => by
    have : Subsingleton [r].toFinset := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
      simp only [List.mem_toFinset, List.mem_singleton] at hx hy
      exact hx.trans hy.symm)⟩
    have : Nonempty [r].toFinset := ⟨⟨r, by simp⟩⟩
    exact iff_of_true (by simp [buildJoinTreeOfList.go]) (hasJoinTree_of_subsingleton _)
  | n + 1, a :: b :: rest, hnd, hlen => by
    unfold buildJoinTreeOfList.go
    split
    · rename_i hf
      refine iff_of_false (by simp) fun h => ?_
      have hcard : 2 ≤ (a :: b :: rest).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]
        simp
      obtain ⟨i, j, hear⟩ := exists_isEar_of_hasJoinTree hcard h
      exact findEar_eq_none hf hear
    · rename_i i j hf
      have hear : IsEar (a :: b :: rest).toFinset bag i j := findEar_eq_some hf
      have hi : i ∈ a :: b :: rest := List.mem_toFinset.mp hear.1
      have hlen' : ((a :: b :: rest).erase i).length ≤ n := by
        have := List.length_erase_of_mem hi
        omega
      have htf : ((a :: b :: rest).erase i).toFinset = (a :: b :: rest).toFinset.erase i := by
        ext k
        simp [hnd.mem_erase_iff]
      simp only [Option.isSome_map]
      rw [isSome_buildJoinTreeOfList_go_iff bag n ((a :: b :: rest).erase i) (hnd.erase i) hlen']
      have heq : HasJoinTree (fun k : ((a :: b :: rest).erase i).toFinset => bag k.val) ↔
          HasJoinTree (fun k : (a :: b :: rest).toFinset.erase i => bag k.val) :=
        HasJoinTree.iff_of_equiv (Equiv.subtypeEquivRight fun k => by rw [htf])
          (fun k : (a :: b :: rest).toFinset.erase i => bag k.val)
      exact heq.trans (hasJoinTree_erase_iff_of_isEar hear)

/-- `buildJoinTreeOfList` succeeds if and only if the query admits a join tree. -/
theorem buildJoinTreeOfList_isSome_iff [DecidableEq ι] [DecidableEq Attr]
    (occ : List ι) (hnd : occ.Nodup) (hmem : ∀ i : ι, i ∈ occ)
    (bag : ι → Finset Attr) :
    (buildJoinTreeOfList occ hnd hmem bag).isSome ↔ HasJoinTree bag := by
  simp only [buildJoinTreeOfList, Option.isSome_map]
  rw [isSome_buildJoinTreeOfList_go_iff bag occ.length occ hnd le_rfl]
  exact HasJoinTree.iff_of_equiv
    (Equiv.subtypeUnivEquiv fun i => List.mem_toFinset.mpr (hmem i)) bag

/-- Run GYO ear removal on all occurrences in sorted order, returning a `JoinTreePresentation`
when the query is acyclic and `none` otherwise. -/
@[expose] def buildJoinTree [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Option (JoinTreePresentation bag) :=
  let le : ι → ι → Bool := fun a b => decide (a ≤ b)
  have htrans : ∀ a b c : ι, le a b → le b c → le a c := fun _ _ _ hab hbc =>
    decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal : ∀ a b : ι, le a b || le b a := fun a b => by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a b
  have hpw : ∀ l : List ι, (List.sortBy le l).Pairwise (· ≤ ·) := fun l =>
    (List.pairwise_sortBy le htrans htotal l).imp fun h => of_decide_eq_true h
  let sortedUniv : List ι :=
    Quot.liftOn (Finset.univ : Finset ι).val (List.sortBy le) fun l₁ l₂ h =>
      ((List.perm_sortBy le l₁).trans (h.trans (List.perm_sortBy le l₂).symm)).eq_of_pairwise'
        (hpw l₁) (hpw l₂)
  have hnd : sortedUniv.Nodup := by
    obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
    have hnd' : l.Nodup := by
      have : (Finset.univ : Finset ι).val.Nodup := Finset.univ.nodup
      rwa [← hl] at this
    simpa only [sortedUniv, ← hl] using (List.perm_sortBy le l).nodup_iff.mpr hnd'
  have hmem : ∀ i : ι, i ∈ sortedUniv := fun i => by
    obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
    have hi : i ∈ l := by
      have : i ∈ (Finset.univ : Finset ι).val := Finset.mem_univ i
      rwa [← hl] at this
    simpa only [sortedUniv, ← hl] using (List.perm_sortBy le l).mem_iff.mpr hi
  buildJoinTreeOfList sortedUniv hnd hmem bag

/-- `buildJoinTree` succeeds if and only if the query admits a join tree. -/
theorem buildJoinTree_isSome_iff [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) :
    (buildJoinTree bag).isSome ↔ HasJoinTree bag :=
  buildJoinTreeOfList_isSome_iff ..

/-- Order-independent computable GYO recognition of acyclic queries, requiring only `[Fintype ι]`
and `[DecidableEq ι]` without any linear order on occurrence identifiers. -/
@[expose] def isAcyclicQuery [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Bool :=
  Quot.liftOn (Finset.univ : Finset ι).val
    (fun l =>
      (buildJoinTreeOfList l.dedup.attach l.nodup_dedup.attach
        (fun x => List.mem_attach _ x) (fun k => bag k.val)).isSome)
    (fun l₁ l₂ hperm => by
      rw [Bool.eq_iff_iff, buildJoinTreeOfList_isSome_iff, buildJoinTreeOfList_isSome_iff]
      exact HasJoinTree.iff_of_equiv
        (Equiv.subtypeEquivRight fun k => by simp [hperm.mem_iff])
        (fun k : {k : ι // k ∈ l₂.dedup} => bag k.val))

/-- `isAcyclicQuery` returns `true` if and only if the query admits a join tree. -/
theorem isAcyclicQuery_eq_true_iff [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) :
    isAcyclicQuery bag = true ↔ HasJoinTree bag := by
  unfold isAcyclicQuery
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset ι).val
  rw [← hl]
  change (buildJoinTreeOfList l.dedup.attach l.nodup_dedup.attach _ _).isSome = true ↔
    HasJoinTree bag
  rw [buildJoinTreeOfList_isSome_iff]
  have hmem : ∀ i : ι, i ∈ l.dedup := fun i => by
    rw [List.mem_dedup]
    have hi : i ∈ (Finset.univ : Finset ι).val := Finset.mem_univ i
    rwa [← hl] at hi
  exact HasJoinTree.iff_of_equiv (Equiv.subtypeUnivEquiv hmem) bag

/-- Join-tree existence is decidable for finite relation-occurrence families via GYO reduction. -/
instance decidableHasJoinTree [Fintype ι] [DecidableEq ι] [DecidableEq Attr]
    (bag : ι → Finset Attr) : Decidable (HasJoinTree bag) :=
  decidable_of_iff (isAcyclicQuery bag = true) (isAcyclicQuery_eq_true_iff bag)

/-! ### Cast-free table transport and Yannakakis evaluation -/

private theorem mem_project_eq {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    {S T : Finset Attr} (h : S = T) {R : Table D T} {r : Row D S} :
    r ∈ project h.subset R ↔ Finset.restrict₂ h.symm.subset r ∈ R := by
  rw [mem_project]
  refine ⟨?_, fun hr => ⟨Finset.restrict₂ h.symm.subset r, hr, funext fun _ => rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  have hcomp : Finset.restrict₂ h.symm.subset (Finset.restrict₂ h.subset u) = u :=
    funext fun _ => rfl
  rwa [hcomp]

namespace JoinTreePresentation

variable [DecidableEq Attr] {D : Attr → Type*} [∀ a, DecidableEq (D a)] {bag : ι → Finset Attr}

/-- Transport occurrence-indexed tables onto `pres.tree` via `project`, avoiding dependent casts
so evaluation remains kernel-reducible. -/
@[expose] def transportTables (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) : pres.tree.Tables D where
  table x := project (pres.bag_eq x).subset (tables (pres.equiv x))

/-- Evaluate an occurrence-indexed database instance via Yannakakis's full-reducer passes
(`JoinTree.reduce`) and join (`JoinTree.evaluate`), projecting onto `fullSchema bag`. -/
@[expose] def evaluateTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) : Table D (fullSchema bag) :=
  project pres.schema_eq_fullSchema.symm.subset
    (pres.tree.evaluate (pres.tree.reduce (pres.transportTables tables)))

/-- Evaluating `tables` via Yannakakis's algorithm along a `JoinTreePresentation` returns exactly
the rows over `fullSchema bag` whose restriction to each occurrence's bag belongs to that
occurrence's input table. -/
theorem mem_evaluateTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) (t : Row D (fullSchema bag)) :
    t ∈ pres.evaluateTables tables ↔
      ∀ i : ι, Finset.restrict₂ (subset_fullSchema bag i) t ∈ tables i := by
  rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm, JoinTree.mem_evaluate_reduce]
  refine (forall_congr' fun x => ?_).trans pres.equiv.surjective.forall.symm
  rw [transportTables, mem_project_eq (pres.bag_eq x)]
  rfl

/-- Transported full-reducer property: after Yannakakis's two semijoin passes on
`pres.transportTables tables`, each node's reduced table projects back to the projection of
`pres.evaluateTables tables` onto that occurrence's bag. -/
theorem table_reduce_transportTables [Fintype ι] (pres : JoinTreePresentation bag)
    (tables : (i : ι) → Table D (bag i)) (x : pres.tree.Node) :
    project (pres.bag_eq x).symm.subset
        ((pres.tree.reduce (pres.transportTables tables)).table x) =
      project (subset_fullSchema bag (pres.equiv x)) (pres.evaluateTables tables) := by
  ext r
  rw [mem_project_eq (pres.bag_eq x).symm, pres.tree.table_reduce, mem_project, mem_project]
  refine ⟨fun ⟨t, ht, htr⟩ => ?_, fun ⟨t, ht, htr⟩ => ?_⟩
  · refine ⟨Finset.restrict₂ pres.schema_eq_fullSchema.symm.subset t, ?_, ?_⟩
    · rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm, pres.tree.evaluate_reduce]
      have hrt : Finset.restrict₂ pres.schema_eq_fullSchema.subset
          (Finset.restrict₂ pres.schema_eq_fullSchema.symm.subset t) = t := funext fun _ => rfl
      rwa [hrt]
    · funext a
      exact congrFun htr ⟨a.val, (pres.bag_eq x).symm.subset a.property⟩
  · rw [evaluateTables, mem_project_eq pres.schema_eq_fullSchema.symm,
      pres.tree.evaluate_reduce] at ht
    refine ⟨Finset.restrict₂ pres.schema_eq_fullSchema.subset t, ht, ?_⟩
    funext a
    exact congrFun htr ⟨a.val, (pres.bag_eq x).subset a.property⟩

end JoinTreePresentation

/-- Recognize whether `bag` is acyclic via GYO, construct a join tree, and evaluate `tables` with
Yannakakis's algorithm; returns `none` if and only if the query has no join tree. -/
@[expose] def evaluateAcyclic [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    (bag : ι → Finset Attr) (tables : (i : ι) → Table D (bag i)) :
    Option (Table D (fullSchema bag)) :=
  (buildJoinTree bag).map fun pres => pres.evaluateTables tables

/-- `evaluateAcyclic` returns a result table if and only if the query admits a join tree. -/
theorem evaluateAcyclic_isSome_iff [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    (bag : ι → Finset Attr) (tables : (i : ι) → Table D (bag i)) :
    (evaluateAcyclic bag tables).isSome ↔ HasJoinTree bag := by
  simp only [evaluateAcyclic, Option.isSome_map]
  exact buildJoinTree_isSome_iff bag

/-- Whenever `evaluateAcyclic` succeeds with table `R`, `R` consists of exactly the rows over
`fullSchema bag` whose restriction to each occurrence's bag belongs to that occurrence's table. -/
theorem mem_evaluateAcyclic [Fintype ι] [LinearOrder ι] [DecidableEq Attr]
    {D : Attr → Type*} [∀ a, DecidableEq (D a)]
    {bag : ι → Finset Attr} {tables : (i : ι) → Table D (bag i)}
    {R : Table D (fullSchema bag)} (hR : evaluateAcyclic bag tables = some R)
    (t : Row D (fullSchema bag)) :
    t ∈ R ↔ ∀ i : ι, Finset.restrict₂ (subset_fullSchema bag i) t ∈ tables i := by
  obtain ⟨pres, -, rfl⟩ := Option.map_eq_some_iff.mp hR
  exact pres.mem_evaluateTables tables t

end Cslib.Database
