/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateCycles
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMerge
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import CslibFrontier.Tactic.UpdateSimp

/-!
# Joining both ends of two edges

The two endpoint pairs of nonloop marker edges in different components can be identified
by vertex-corner swaps. The first swap joins their components and makes the two opposite
marker darts cofacial. The second identification then preserves numerical genus zero.
Deleting the duplicate marker then yields the actual glued rotation. Its successor is
described in the original dart coordinates by the two swaps and one possible skip.
The clockwise tails at the retained marker use the original dart coordinates.
Joining an ordered list of disjoint pieces reverses the order of the blocks at the
opposite terminal and preserves each block's internal order.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv RotationCertificate Cslib.ForMathlib.Equiv.Perm.CycleSurgery

private theorem faceNext_reverse {G : Graph} (r : RotationSystem G) (d : Dart G) :
    r.faceNext d.reverse = r.rotate.symm d :=
  congrArg r.rotate.symm (Dart.reverse_reverse d)

private theorem faceNext_reverse_vertex {G : Graph} (r : RotationSystem G) (d : Dart G) :
    (r.faceNext d.reverse).vertex = d.vertex := by
  rw [faceNext_reverse, r.vertex_rotate_symm]

private theorem mergeDartEquiv_reverse_vertices {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (a b : Dart G)
    (hb : b.vertex ≠ b.reverse.vertex) (hsep : ¬SameComponent G a.vertex b.vertex) :
    let h := r.faceNext a.reverse
    let k := r.faceNext b.reverse
    let e := mergeDartEquiv h k
    (e a.reverse).vertex = a.reverse.vertex ∧ (e b.reverse).vertex = b.reverse.vertex := by
  have unchanged (d : Dart G) (hd : d.vertex ≠ b.vertex) :
      (mergeDartEquiv (r.faceNext a.reverse) (r.faceNext b.reverse) d).vertex = d.vertex := by
    simp only [vertex_mergeDartEquiv, faceNext_reverse_vertex, Function.update_of_ne hd, id_eq]
  exact ⟨unchanged a.reverse (fun he => hsep (he ▸ sameComponent_reverse hG a)),
    unchanged b.reverse hb.symm⟩

/-- Identify corresponding ends of two nonloop marker edges in different components. The
first join swaps the clockwise successors immediately preceding the forward marker darts.
Their reverse darts then lie on one face, allowing the second join at those darts. Both
indexed markers remain in the result with corresponding endpoints identified, and the
constructed rotation has numerical genus zero. -/
theorem numericalGenusZero_mergeEdgeEnds {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (a b : Dart G) (ha : a.vertex ≠ a.reverse.vertex) (hb : b.vertex ≠ b.reverse.vertex)
    (hsep : ¬SameComponent G a.vertex b.vertex) :
    let h := r.faceNext a.reverse
    let k := r.faceNext b.reverse
    let e := mergeDartEquiv h k
    let a' := e a.reverse
    let b' := e b.reverse
    ∃ (h₁ : h.vertex ≠ k.vertex) (h₂ : a'.vertex ≠ b'.vertex),
      let f := e.trans (mergeDartEquiv a' b')
      ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).NumericalGenusZero ∧
        (f a).vertex = (f b).vertex ∧ (f a.reverse).vertex = (f b.reverse).vertex ∧
        (f a).vertex ≠ (f a.reverse).vertex := by
  dsimp only
  let h := r.faceNext a.reverse
  let k := r.faceNext b.reverse
  let e := mergeDartEquiv h k
  let a' := e a.reverse
  let b' := e b.reverse
  have hh : h.vertex = a.vertex := faceNext_reverse_vertex r a
  have hk : k.vertex = b.vertex := faceNext_reverse_vertex r b
  have hnot : ¬SameComponent G h.vertex k.vertex := hh.symm ▸ hk.symm ▸ hsep
  have h₁ : h.vertex ≠ k.vertex := fun he => hnot (he ▸ .refl (vertex_mem hG h))
  have differentFaces : ¬r.faceNext.SameCycle h k :=
    fun he => hnot (r.sameComponent_of_sameFace hG he)
  obtain ⟨av, bv⟩ := mergeDartEquiv_reverse_vertices r hG a b hb hsep
  have h₂ : a'.vertex ≠ b'.vertex := fun he => hsep ((sameComponent_reverse hG a).trans
    ((av.symm.trans (he.trans bv)).symm ▸ (sameComponent_reverse hG b).symm))
  let s := r.mergeVertices h k h₁
  have hs := r.numericalGenusZero_mergeVertices_of_not_sameComponent hG hr h k h₁ hnot
  have hg : (Equiv.swap h k * r.faceNext).SameCycle h k :=
    sameCycle_swap_mul_of_not_sameCycle differentFaces (r.faceNext.injective.mem_periodicPts h)
  have semiconj : Function.Semiconj e ⇑(Equiv.swap h k * r.faceNext) s.faceNext :=
    fun d => (r.faceNext_mergeVertices h k h₁ d).symm
  have cofacial : s.faceNext.SameCycle a' b' := by
    have fa : s.faceNext a' = e k :=
      (semiconj a.reverse).symm.trans (congrArg e (swap_apply_left h k))
    have fb : s.faceNext b' = e h :=
      (semiconj b.reverse).symm.trans (congrArg e (swap_apply_right h k))
    exact Perm.sameCycle_apply_right.mp <| Perm.sameCycle_apply_left.mp <|
      fa.symm ▸ fb.symm ▸ (hg.map_of_semiconj semiconj).symm
  have hres := s.numericalGenusZero_mergeVertices (mergeGraph_endpoints_declared h k hG)
    (by assumption) a' b' h₂ cofacial
  have endpoint := vertex_mergeDartEquiv a' b'
  refine ⟨h₁, h₂, (by assumption), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint,
      vertex_mergeDartEquiv h k a, vertex_mergeDartEquiv h k b, ← hh, ← hk,
      Function.update_self, Function.update_of_ne h₁, id_eq]
  · rw [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint,
      Function.update_self, Function.update_of_ne h₂, id_eq]
  · have frontA : (e a).vertex = a.vertex := by
      simp only [e, vertex_mergeDartEquiv, Function.update_of_ne (mt hh.trans h₁), id_eq]
    have otherB : a.vertex ≠ b'.vertex :=
      bv.symm ▸ fun he => hsep (he.symm ▸ (sameComponent_reverse hG b).symm)
    rwa [Equiv.trans_apply, Equiv.trans_apply, endpoint, endpoint, frontA,
      Function.update_of_ne otherB, Function.update_of_ne h₂, id_eq, av]

private theorem lifted_sourceTail_eq {G H : Graph} (s : RotationSystem H)
    (lift : Dart H ↪ Dart G) (root : Dart H) (tail : List (Dart G))
    (hn : ((lift root).index :: tail.map Dart.index).Nodup)
    (hstep : ∀ d, d.vertex = root.vertex →
      ((lift root).index :: tail.map Dart.index).formPerm (lift d).index =
        (lift (s.rotate d)).index) :
    (s.sourceTail root).map lift = tail := by
  let word := (lift root).index :: tail.map Dart.index
  have hpow (n : ℕ) :
      (word.formPerm ^ n) (lift root).index = (lift (s.rotate^[n] root)).index := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact hstep _ (Perm.iterate_eq_pow s.rotate n ▸
        (s.sameCycle_iff _ _).mp ((Perm.SameCycle.refl s.rotate root).pow_left (n := n)))
  have hidx : Function.Injective (Dart.index (G := G)) :=
    fun _ _ h => (Dart.indexEquiv G).injective (Fin.ext h)
  have hi : Function.Injective (fun d => (lift d).index) := hidx.comp lift.injective
  have hrecur (n : ℕ) : s.rotate^[n] root = root ↔ word.length ∣ n := by
    rw [← hi.eq_iff, ← hpow n, List.formPerm_pow_apply_head _ _ hn]
    have hm : n % word.length < word.length := Nat.mod_lt n (Nat.zero_lt_succ _)
    change word[n % word.length] = word[0] ↔ _
    rw [hn.getElem_inj_iff, Nat.dvd_iff_mod_eq_zero]
  have hlen : Function.minimalPeriod s.rotate root = word.length :=
    Nat.dvd_antisymm
      (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((hrecur word.length).mpr dvd_rfl))
      ((hrecur _).mp Function.iterate_minimalPeriod)
  have hword : ((List.range (Function.minimalPeriod s.rotate root)).map
      fun n => (lift (s.rotate^[n] root)).index) = word :=
    List.ext_getElem (by simp [hlen]) fun n hn₁ hn₂ => by
      simp only [List.getElem_map, List.getElem_range, ← hpow n,
        List.formPerm_pow_apply_head _ _ hn, word, Nat.mod_eq_of_lt hn₂]
  apply List.map_injective_iff.mpr hidx
  rw [List.map_map]
  simpa only [s.map_range_eq_cons_sourceTail root (fun x => (lift x).index), word,
    List.cons.injEq, true_and, Function.comp_def] using hword

private theorem lifted_sourceTail_of_skip {G H : Graph} (s : RotationSystem H)
    (lift : Dart H ↪ Dart G) {names : ℕ → ℕ} {splice f : Perm (Dart G)}
    {b x y : Dart G} {w : Dart H} {p : Dart G → Prop} {tail : List (Dart G)}
    (hcoords : ∀ d, d.vertex = names (lift d).vertex)
    (hrange : ∀ d, d ∈ Set.range lift ↔ d.1 ≠ b.1)
    (hstep : ∀ u v, s.rotate u = v ↔ splice (lift u) = lift v ∨
      ∃ tag, splice (lift u) = (b.1, tag) ∧ splice (b.1, tag) = lift v)
    (hw : lift w = x) (hname : ∀ d : Dart G, names d.vertex = x.vertex ↔ p d)
    (hpx : p x) (hy_edge : y.1 = b.1) (hpy : p y) (hpy' : ¬p y.reverse)
    (hagree : ∀ d, p d → splice d = f d) (hmem : ∀ d, p d → p (f d))
    (hn : (x.index :: tail.map Dart.index).Nodup)
    (hform : ∀ d c, p d → d ≠ y → c ≠ y → (f d = c ∨ f d = y ∧ f y = c) →
      (x.index :: tail.map Dart.index).formPerm d.index = c.index) :
    (s.sourceTail w).map lift = tail := by
  have hwv : w.vertex = x.vertex := (hcoords w).trans ((hname _).mpr (hw.symm ▸ hpx))
  have hne (d : Dart H) : lift d ≠ y :=
    fun he => (hrange (lift d)).mp ⟨d, rfl⟩ ((congrArg Prod.fst he).trans hy_edge)
  refine lifted_sourceTail_eq s lift w tail (hw.symm ▸ hn) fun d hd => ?_
  have hpd : p (lift d) := (hname _).mp ((hcoords d).symm.trans (hd.trans hwv))
  have hskip : f (lift d) = lift (s.rotate d) ∨ f (lift d) = y ∧ f y = lift (s.rotate d) := by
    rcases (hstep d (s.rotate d)).mp rfl with h1 | ⟨tag, h1, h2⟩
    · exact Or.inl ((hagree _ hpd).symm.trans h1)
    · rw [hagree _ hpd] at h1
      have htag : (b.1, tag) = y :=
        (Dart.eq_or_eq_reverse_of_edge_eq (d := (b.1, tag)) (e := y) hy_edge.symm).resolve_right
          fun hrev => hpy' (hrev ▸ h1 ▸ hmem _ hpd)
      exact Or.inr ⟨h1.trans htag, by rw [← hagree y hpy, ← htag]; exact h2⟩
  rw [hw]
  exact hform (lift d) (lift (s.rotate d)) hpd (hne d) (hne (s.rotate d)) hskip

/-- Indexing the clockwise tail gives the part of the certificate cycle word after its root. -/
theorem sourceTail_map_index {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : Dart G) :
    (r.sourceTail d).map Dart.index = (cycleWord (ofRotation r) d.index).tail := by
  rw [cycleWord_eq_map_range (verifyRotation_ofRotation r hG), decode_ofRotation r hG,
    r.map_range_eq_cons_sourceTail d Dart.index, List.tail_cons]

open Classical in
/-- Glue two nonloop marker edges from different components, retaining `a` and deleting `b`.
The graph identifies the two pairs of endpoint names and keeps the original edge list with
only the selected occurrence removed. In the original dart coordinates, the successor
swaps at the two predecessors of the forward markers and at the two reverse markers;
when the result points to a deleted end, it continues through that end. Every surviving
dart has a unique preimage in the glued rotation. The typed dart tails at the retained
marker list the two old tails in forward order at its first end and reversed block order
at its other end, with the direction of each tail preserved. -/
theorem exists_numericalGenusZero_glueMarkerEdges {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    (a b : Dart G) (ha : a.vertex ≠ a.reverse.vertex) (hb : b.vertex ≠ b.reverse.vertex)
    (hsep : ¬SameComponent G a.vertex b.vertex) :
    let names := Function.update id b.reverse.vertex a.reverse.vertex ∘
      Function.update id b.vertex a.vertex
    let splice := r.rotate * swap (r.faceNext a.reverse) (r.faceNext b.reverse) *
      swap a.reverse b.reverse
    ∃ (H : Graph) (s : RotationSystem H) (lift : Dart H ↪ Dart G),
      H.vertices = (G.relabel names).vertices ∧
      H.edges = (G.relabel names).edges.eraseIdx b.1.val ∧ s.NumericalGenusZero ∧
      (∀ d, d.vertex = names (lift d).vertex ∧ (lift d).2 = d.2 ∧
        (lift d).1.val = if d.1.val < b.1.val then d.1.val else d.1.val + 1) ∧
      (∀ d, d ∈ Set.range lift ↔ d.1 ≠ b.1) ∧
      (∀ x y, s.rotate x = y ↔ splice (lift x) = lift y ∨
        ∃ tag, splice (lift x) = (b.1, tag) ∧ splice (b.1, tag) = lift y) ∧
      ∃ u, lift u = a ∧ lift u.reverse = a.reverse ∧
        (s.sourceTail u).map lift = r.sourceTail a ++ r.sourceTail b ∧
        (s.sourceTail u.reverse).map lift = r.sourceTail b.reverse ++ r.sourceTail a.reverse := by
  dsimp only
  let h := r.faceNext a.reverse
  let k := r.faceNext b.reverse
  let e := mergeDartEquiv h k
  let a' := e a.reverse
  let b' := e b.reverse
  let f := e.trans (mergeDartEquiv a' b')
  let names := Function.update id b.reverse.vertex a.reverse.vertex ∘
    Function.update id b.vertex a.vertex
  let splice := r.rotate * swap h k * swap a.reverse b.reverse
  obtain ⟨h₁, h₂, hgenus, hfront, hback, hnonloop⟩ :=
    r.numericalGenusZero_mergeEdgeEnds hG hr a b ha hb hsep
  have hh : h.vertex = a.vertex := faceNext_reverse_vertex r a
  have hk : k.vertex = b.vertex := faceNext_reverse_vertex r b
  obtain ⟨av, bv⟩ : a'.vertex = a.reverse.vertex ∧ b'.vertex = b.reverse.vertex :=
    mergeDartEquiv_reverse_vertices r hG a b hb hsep
  have hgraph : mergeGraph a' b' = G.relabel names := by
    change (G.relabel (Function.update id k.vertex h.vertex)).relabel
      (Function.update id b'.vertex a'.vertex) = G.relabel names
    rw [hh, hk, av, bv]
    exact Graph.ext (by simp [Graph.relabel, names])
      (by simp [Graph.relabel, names, Function.comp_def])
  have hcoords (d : Dart G) : (f d).vertex = names d.vertex := by
    simp only [f, e, Equiv.trans_apply, vertex_mergeDartEquiv, av, bv, hh, hk, names,
      Function.comp_apply]
  have hrotate (d : Dart G) :
      ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).rotate (f d) = f (splice d) := by
    change ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).rotate
      (mergeDartEquiv a' b' (e d)) = mergeDartEquiv a' b' (e (splice d))
    rw [rotate_mergeVertices, permCongr_apply, symm_apply_apply, Perm.mul_apply,
      (e.injective.map_swap a.reverse b.reverse d).symm,
      rotate_mergeVertices, permCongr_apply, symm_apply_apply]
    rfl
  have hb' : (f b).vertex ≠ (f b.reverse).vertex := hfront ▸ hback ▸ hnonloop
  have htag (tag : Bool) : f (b.1, tag) = ((f b).1, tag) := by cases tag <;> rfl
  have hnb : Dart.vertex (G := mergeGraph a' b') ((f b).1, false) ≠
      Dart.vertex ((f b).1, true) := by
    rw [← htag false, ← htag true]
    rcases b with ⟨i, _ | _⟩ <;> first | exact hb' | exact hb'.symm
  obtain ⟨H, s, e', hV, hEdges, hz, he', hsurvives, hstep⟩ :=
    ((r.mergeVertices h k h₁).mergeVertices a' b' h₂).exists_numericalGenusZero_deleteNonloopEdge
      (mergeGraph_endpoints_declared a' b' (mergeGraph_endpoints_declared h k hG))
      (by assumption) (f b).1 hnb
  let lift := e'.trans f.symm.toEmbedding
  have hLift (d : Dart H) : f (lift d) = e' d := f.apply_symm_apply _
  have coords (d : Dart H) : d.vertex = names (lift d).vertex ∧ (lift d).2 = d.2 ∧
      (lift d).1.val = if d.1.val < b.1.val then d.1.val else d.1.val + 1 := by
    obtain ⟨hv, hside, hidx⟩ := he' d
    rw [← hLift d, hcoords] at hv
    exact ⟨hv.symm, hside, hidx⟩
  have hEdges' : H.edges = (G.relabel names).edges.eraseIdx b.1.val := hgraph ▸ hEdges
  have hrange (d : Dart G) : d ∈ Set.range lift ↔ d.1 ≠ b.1 := by
    have h : d ∈ Set.range lift ↔ f d ∈ Set.range e' := by
      change d ∈ Set.range (f.symm ∘ e') ↔ _
      rw [Set.range_comp, Set.mem_image_equiv, Equiv.symm_symm]
    rw [h, hsurvives]
    exact not_congr <| by
      rw [← Fin.val_inj, ← Fin.val_inj]
      rfl
  have hstep (x y : Dart H) : s.rotate x = y ↔ splice (lift x) = lift y ∨
      ∃ tag, splice (lift x) = (b.1, tag) ∧ splice (b.1, tag) = lift y := by
    simpa only [← hLift, ← htag, hrotate, f.injective.eq_iff] using hstep x y
  -- Each swap acts only at one of the two pairs of endpoint fibers.
  have differentEnds {x y : Dart G} (hx : SameComponent G a.vertex x.vertex)
      (hy : SameComponent G b.vertex y.vertex) : x.vertex ≠ y.vertex :=
    fun he => hsep (hx.trans (he.symm ▸ hy.symm))
  have hab := differentEnds (.refl (vertex_mem hG a)) (.refl (vertex_mem hG b))
  have hab' := differentEnds (.refl (vertex_mem hG a)) (sameComponent_reverse hG b)
  have ha'b := differentEnds (sameComponent_reverse hG a) (.refl (vertex_mem hG b))
  have ha'b' := differentEnds (sameComponent_reverse hG a) (sameComponent_reverse hG b)
  let front (d : Dart G) := d.vertex = a.vertex ∨ d.vertex = b.vertex
  let back (d : Dart G) := d.vertex = a.reverse.vertex ∨ d.vertex = b.reverse.vertex
  have disjoint (d : Dart G) (hf : front d) (hb' : back d) : False := by
    rcases hf with he | he <;> rcases hb' with hr' | hr'
    exacts [ha (he.symm.trans hr'), hab' (he.symm.trans hr'),
      ha'b (hr'.symm.trans he), hb (he.symm.trans hr')]
  have nameFront (d : Dart G) : names d.vertex = a.vertex ↔ front d := by
    by_cases hf : d.vertex = b.vertex <;> by_cases hb' : d.vertex = b.reverse.vertex <;>
      simp [names, front, hf, hb', hb.symm, ha.symm, hab', hab'.symm]
  have nameBack (d : Dart G) : names d.vertex = a.reverse.vertex ↔ back d := by
    by_cases hf : d.vertex = b.vertex <;> by_cases hb' : d.vertex = b.reverse.vertex <;>
      simp [names, back, hf, hb', hab', ha, ha'b.symm, hb, hb.symm]
  let before := r.rotate * swap (r.rotate.symm a) (r.rotate.symm b)
  let after := r.rotate * swap a.reverse b.reverse
  have hswapMem (p : Dart G → Prop) (d x y : Dart G)
      (hx : p x) (hy : p y) (hd : p d) : p (swap x y d) :=
    (Equiv.predicate_swap p x y (iff_of_true hx hy) d).mpr hd
  have hbefore (d : Dart G) (hd : front d) : splice d = before d := by
    change (r.rotate * swap h k) (swap a.reverse b.reverse d) = _
    rw [swap_apply_of_ne_of_ne (fun he => disjoint d hd (Or.inl (congrArg Dart.vertex he)))
      (fun he => disjoint d hd (Or.inr (congrArg Dart.vertex he)))]
    simp only [h, k, faceNext_reverse, before]
  have hafter (d : Dart G) (hd : back d) : splice d = after d := by
    let x := swap a.reverse b.reverse d
    have hx : back x := hswapMem back d a.reverse b.reverse (Or.inl rfl) (Or.inr rfl) hd
    change r.rotate (swap h k x) = r.rotate x
    rw [swap_apply_of_ne_of_ne
      (fun he => disjoint x (Or.inl ((congrArg Dart.vertex he).trans hh)) hx)
      (fun he => disjoint x (Or.inr ((congrArg Dart.vertex he).trans hk)) hx)]
  have beforeMem (d : Dart G) (hd : front d) : front (before d) := by
    simpa only [before, Perm.mul_apply, front, r.vertex_rotate] using
      hswapMem front d (r.rotate.symm a) (r.rotate.symm b)
        (Or.inl (r.vertex_rotate_symm a)) (Or.inr (r.vertex_rotate_symm b)) hd
  have afterMem (d : Dart G) (hd : back d) : back (after d) := by
    simpa only [after, Perm.mul_apply, back, r.vertex_rotate] using
      hswapMem back d a.reverse b.reverse (Or.inl rfl) (Or.inr rfl) hd
  have ret : a.1 ≠ b.1 := fun he =>
    (Dart.eq_or_eq_reverse_of_edge_eq he).elim (fun h => hab (congrArg Dart.vertex h))
      (fun h => hab' (congrArg Dart.vertex h))
  obtain ⟨u, hu⟩ := (hrange a).mpr ret
  have hv : lift u.reverse = a.reverse := hu ▸ lift_reverse_of_index_and_tag lift
    (fun i => if i < b.1.val then i else i + 1)
    (fun d => let ⟨_, _, hidx⟩ := coords d; hidx) (fun d => let ⟨_, hside, _⟩ := coords d; hside) u
  have hc : verifyRotation G (ofRotation r) = true := verifyRotation_ofRotation r hG
  have nodupHeads (x y : Dart G) (hxy : x.vertex ≠ y.vertex) :
      (x.index :: ((r.sourceTail x ++ r.sourceTail y).map Dart.index)).Nodup ∧
      (x.index :: ((r.sourceTail y ++ r.sourceTail x).map Dart.index)).Nodup := by
    rw [List.map_append, List.map_append, r.sourceTail_map_index hG, r.sourceTail_map_index hG]
    have hn : (cycleWord (ofRotation r) x.index ++ (cycleWord (ofRotation r) y.index).tail).Nodup :=
      List.nodup_append'.mpr ⟨nodup_cycleWord hc x,
        (nodup_cycleWord hc y).sublist (List.tail_sublist _),
        List.disjoint_left.mpr fun _ hx hy =>
          List.disjoint_left.mp (disjoint_cycleWord hc x y hxy) hx (List.mem_of_mem_tail hy)⟩
    exact ⟨hn, (List.Perm.cons _ List.perm_append_comm).nodup_iff.mp hn⟩
  refine ⟨H, s, lift, hV.trans (congrArg Graph.vertices hgraph), hEdges', hz, coords, hrange,
    hstep, u, hu, hv, ?_, ?_⟩
  · exact lifted_sourceTail_of_skip s lift (fun d => (coords d).1) hrange hstep hu nameFront
      (Or.inl rfl) rfl (Or.inr rfl) (fun hb' => disjoint b.reverse hb' (Or.inr rfl))
      hbefore beforeMem (nodupHeads a b hab).1 fun d c hfd hd hc' hs => by
        rw [List.map_append, r.sourceTail_map_index hG, r.sourceTail_map_index hG]
        exact (formPerm_cycleWord_join_skip_iff r hG a b d c hab hfd hd hc').1.mpr hs
  · exact lifted_sourceTail_of_skip s lift (y := b.reverse) (fun d => (coords d).1) hrange
      hstep hv nameBack (Or.inl rfl) rfl (Or.inr rfl)
      (fun hb' => disjoint b (Or.inr rfl) (by simpa only [Dart.reverse_reverse] using hb'))
      hafter afterMem (nodupHeads a.reverse b.reverse ha'b').2 fun d c hbd hd hc' hs => by
        rw [List.map_append, r.sourceTail_map_index hG, r.sourceTail_map_index hG]
        exact (formPerm_cycleWord_join_skip_iff r hG a.reverse b.reverse d c ha'b' hbd hd hc').2.mpr
          hs

/-- Glue a marked edge from each of two genus-zero rotations. The surviving darts retain their
source summands and indices, with precisely the two right marker darts omitted. Rotation
successors at interior vertices stay in their original summands. At the retained marker the
left tail precedes the right tail, with the block order reversed at the other end. -/
private theorem exists_numericalGenusZero_glueDisjointMarkerEdges {G H : Graph}
    (r : RotationSystem G)
    (s : RotationSystem H) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hr : r.NumericalGenusZero) (hs : s.NumericalGenusZero)
    (a : Dart G) (b : Dart H) (ha : a.vertex ≠ a.reverse.vertex)
    (hb : b.vertex ≠ b.reverse.vertex) :
    let rightName (v : ℕ) :=
      if v = b.vertex then 2 * a.vertex
      else if v = b.reverse.vertex then 2 * a.reverse.vertex else 2 * v + 1
    ∃ (K : Graph) (t : RotationSystem K) (lift : Dart K ↪ Dart G ⊕ Dart H) (u : Dart K),
      (∀ v ∈ K.incidenceVertices, v ∈ K.vertices) ∧ t.NumericalGenusZero ∧
      (∀ d, d.vertex = Sum.elim (fun x => 2 * x.vertex) (fun x => rightName x.vertex) (lift d)) ∧
      (∀ d, lift d.reverse = Sum.map Dart.reverse Dart.reverse (lift d)) ∧
      (∀ x, x ∈ Set.range lift ↔ x ≠ .inr b ∧ x ≠ .inr b.reverse) ∧
      (∀ d, (match lift d with
        | .inl x => x.vertex ≠ a.vertex ∧ x.vertex ≠ a.reverse.vertex
        | .inr x => x.vertex ≠ b.vertex ∧ x.vertex ≠ b.reverse.vertex) →
        lift (t.rotate d) = Sum.map r.rotate s.rotate (lift d)) ∧
      lift u = .inl a ∧ u.vertex ≠ u.reverse.vertex ∧
      (t.sourceTail u).map lift =
        (r.sourceTail a).map Sum.inl ++ (s.sourceTail b).map Sum.inr ∧
      (t.sourceTail u.reverse).map lift =
        (s.sourceTail b.reverse).map Sum.inr ++ (r.sourceTail a.reverse).map Sum.inl := by
  intro rightName
  let e := disjointDartEquiv G H
  let A := e (.inl a)
  let B := e (.inr b)
  let names := Function.update id B.reverse.vertex A.reverse.vertex ∘
    Function.update id B.vertex A.vertex
  have revA : e (.inl a.reverse) = A.reverse := reverse_disjointDartEquiv G H (.inl a)
  have revB : e (.inr b.reverse) = B.reverse := reverse_disjointDartEquiv G H (.inr b)
  have left (d : Dart G) : (e (.inl d)).vertex = 2 * d.vertex :=
    vertex_disjointDartEquiv_inl G H d
  have right (d : Dart H) : (e (.inr d)).vertex = 2 * d.vertex + 1 :=
    vertex_disjointDartEquiv_inr G H d
  have arv : A.reverse.vertex = 2 * a.reverse.vertex :=
    (congrArg Dart.vertex revA).symm.trans (left _)
  have brv : B.reverse.vertex = 2 * b.reverse.vertex + 1 :=
    (congrArg Dart.vertex revB).symm.trans (right _)
  have av : A.vertex = 2 * a.vertex := left a
  have bv : B.vertex = 2 * b.vertex + 1 := right b
  have hEnd := endpoints_declared_disjointUnion G H hG hH
  have hsep : ¬SameComponent (G.disjointUnion H) A.vertex B.vertex :=
    fun he => (sameComponent_disjointUnion_iff hG hH (.inl a) (.inr b)).mp he
  have hdisj := r.numericalGenusZero_disjointUnion s hG hH hr hs
  obtain ⟨K, t, emb, hV, hE, hz, coords, range, step, u, hu, _, hf, hb'⟩ :=
    (r.disjointUnion s).exists_numericalGenusZero_glueMarkerEdges hEnd
      (by assumption) A B (by omega) (by omega) hsep
  let lift := emb.trans e.symm.toEmbedding
  have hEmb (d : Dart K) : e (lift d) = emb d := e.apply_symm_apply _
  have leftName (v : ℕ) : names (2 * v) = 2 * v := by
    dsimp only [names, Function.comp_apply]
    rw [av, bv, arv, brv]
    update_simp [id]
  have rightName_eq (v : ℕ) : names (2 * v + 1) = rightName v := by
    dsimp only [names, rightName, Function.comp_apply]
    rw [av, bv, arv, brv]
    split_ifs with h1 h2
    · subst h1
      update_simp [id]
    · subst h2
      update_simp [id]
    · update_simp [id]
  have hK : ∀ v ∈ K.incidenceVertices, v ∈ K.vertices :=
    endpoints_declared_of_edge_sublist ((G.disjointUnion H).endpoints_declared_relabel names hEnd)
      hV (hE.symm ▸ List.eraseIdx_sublist _ _)
  have vertex (d : Dart K) :
      d.vertex = Sum.elim (fun x => 2 * x.vertex) (fun x => rightName x.vertex) (lift d) := by
    rw [(coords d).1, ← hEmb d]
    cases lift d with
    | inl x => exact (congrArg names (left x)).trans (leftName x.vertex)
    | inr x => exact (congrArg names (right x)).trans (rightName_eq x.vertex)
  have reverse (d : Dart K) : lift d.reverse = Sum.map Dart.reverse Dart.reverse (lift d) := by
    apply e.injective
    rw [hEmb, reverse_disjointDartEquiv, hEmb]
    exact lift_reverse_of_index_and_tag emb (fun i => if i < B.1.val then i else i + 1)
      (fun x => let ⟨_, _, hidx⟩ := coords x; hidx)
      (fun x => let ⟨_, hside, _⟩ := coords x; hside) d
  have cover (x : Dart G ⊕ Dart H) :
      x ∈ Set.range lift ↔ x ≠ .inr b ∧ x ≠ .inr b.reverse := by
    have h : x ∈ Set.range lift ↔ e x ∈ Set.range emb := by
      change x ∈ Set.range (e.symm ∘ emb) ↔ _
      rw [Set.range_comp, Set.mem_image_equiv, Equiv.symm_symm]
    rw [h, range]
    refine ⟨fun hn => ⟨fun he => hn (congrArg Prod.fst (congrArg e he)),
      fun he => hn (congrArg Prod.fst ((congrArg e he).trans revB) : (e x).1 = B.reverse.1)⟩,
      fun ⟨h₁, h₂⟩ he =>
        (Dart.eq_or_eq_reverse_of_edge_eq he).elim (fun h => h₁ (e.injective h))
          (fun h => h₂ (e.injective (h.trans revB.symm)))⟩
  have interior (d : Dart K) (hd : match lift d with
      | .inl x => x.vertex ≠ a.vertex ∧ x.vertex ≠ a.reverse.vertex
      | .inr x => x.vertex ≠ b.vertex ∧ x.vertex ≠ b.reverse.vertex) :
      lift (t.rotate d) = Sum.map r.rotate s.rotate (lift d) := by
    have hxv : ∀ z : Dart G ⊕ Dart H,
        (match z with
          | .inl y => y.vertex ≠ a.vertex ∧ y.vertex ≠ a.reverse.vertex
          | .inr y => y.vertex ≠ b.vertex ∧ y.vertex ≠ b.reverse.vertex) →
        (e z).vertex ≠ A.vertex ∧ (e z).vertex ≠ B.vertex ∧
        (e z).vertex ≠ A.reverse.vertex ∧ (e z).vertex ≠ B.reverse.vertex := by
      rintro (y | y) hy
      · have := left y
        omega
      · have := right y
        omega
    have hx := hxv (lift d) hd
    rw [hEmb d] at hx
    obtain ⟨hA, hB, hAr, hBr⟩ := hx
    have hn {w : Dart (G.disjointUnion H)} (hw : (emb d).vertex ≠ w.vertex) :
        emb d ≠ (r.disjointUnion s).faceNext w.reverse :=
      ne_of_apply_ne Dart.vertex ((faceNext_reverse_vertex _ w).symm ▸ hw)
    have fixed : ((r.disjointUnion s).rotate *
        swap ((r.disjointUnion s).faceNext A.reverse) ((r.disjointUnion s).faceNext B.reverse) *
        swap A.reverse B.reverse) (emb d) = (r.disjointUnion s).rotate (emb d) := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_apply_ne Dart.vertex hAr)
        (ne_of_apply_ne Dart.vertex hBr), swap_apply_of_ne_of_ne (hn hA) (hn hB)]
    have hrot_ne {v : ℕ} (hv : (emb d).vertex ≠ v) :
        (((r.disjointUnion s).rotate *
          swap ((r.disjointUnion s).faceNext A.reverse) ((r.disjointUnion s).faceNext B.reverse) *
          swap A.reverse B.reverse) (emb d)).vertex ≠ v :=
      fun h => hv (((r.disjointUnion s).vertex_rotate (emb d)).symm.trans
        ((congrArg Dart.vertex fixed).symm.trans h))
    apply e.injective
    rw [hEmb, ← rotate_disjointUnion, hEmb]
    exact (rotate_eq_of_skip_step B ((step d (t.rotate d)).mp rfl)
      (hrot_ne hB) (hrot_ne hBr)).symm.trans fixed
  have root : lift u = .inl a := e.injective ((hEmb u).trans hu)
  have rootRev : lift u.reverse = .inl a.reverse := (reverse u).trans (congrArg _ root)
  refine ⟨K, t, lift, u, hK, hz, vertex, reverse, cover, interior, root, ?_, ?_, ?_⟩
  · rw [vertex u, vertex u.reverse, root, rootRev]
    change 2 * a.vertex ≠ 2 * a.reverse.vertex
    omega
  · have h := congrArg (List.map e.symm) hf
    rw [r.sourceTail_disjointUnion_inl s, r.sourceTail_disjointUnion_inr s] at h
    change (t.sourceTail u).map (fun d => e.symm (emb d)) = _
    simpa only [List.map_append, List.map_map, Function.comp_def, e,
      Equiv.symm_apply_apply] using h
  · have h := congrArg (List.map e.symm) hb'
    rw [← revA, ← revB, r.sourceTail_disjointUnion_inr s, r.sourceTail_disjointUnion_inl s] at h
    change (t.sourceTail u.reverse).map (fun d => e.symm (emb d)) = _
    simpa only [List.map_append, List.map_map, Function.comp_def, e,
      Equiv.symm_apply_apply] using h

private theorem vertex_eq_iff_of_tagged_successor {ι : Type*} {G : ι → Graph} {K : Graph}
    (r : ∀ i, RotationSystem (G i)) (t : RotationSystem K) (lift : Dart K ↪ Σ i, Dart (G i))
    (d e : Dart K)
    (hnext : ∀ x, x.vertex = d.vertex →
      lift (t.rotate x) = ⟨(lift x).1, (r (lift x).1).rotate (lift x).2⟩) :
    d.vertex = e.vertex ↔
      ((lift d).1, (lift d).2.vertex) = ((lift e).1, (lift e).2.vertex) := by
  have vertex_pow {J : Graph} (s : RotationSystem J) (a : Dart J) (n : ℕ) :
      ((s.rotate ^ n) a).vertex = a.vertex :=
    (s.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl _ _))
  have iter (n : ℕ) :
      lift ((t.rotate ^ n) d) = ⟨(lift d).1, ((r (lift d).1).rotate ^ n) (lift d).2⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Perm.mul_apply]
      rw [hnext _ (vertex_pow t d n), ih]
  constructor
  · intro hv
    obtain ⟨n, hn⟩ := ((t.sameCycle_iff _ _).mpr hv).exists_nat_pow_eq
    rw [← hn, iter]
    exact Prod.ext rfl (vertex_pow (r (lift d).1) (lift d).2 n).symm
  · intro h
    rcases hd : lift d with ⟨i, a⟩
    rcases he : lift e with ⟨j, b⟩
    rw [hd, he] at h
    obtain rfl : i = j := congrArg Prod.fst h
    obtain ⟨n, hn⟩ := (((r i).sameCycle_iff _ _).mpr (congrArg Prod.snd h)).exists_nat_pow_eq
    have hde : lift ((t.rotate ^ n) d) = lift e := by rw [iter, hd, he, hn]
    rw [← lift.injective hde, vertex_pow]

/-- A rotation obtained by joining pieces along a common marker, with their original dart
indices retained in a tagged embedding. -/
structure MarkerListJoin {ι : Type*} {G : ι → Graph}
    (r : ∀ i, RotationSystem (G i)) (marker : ∀ i, Dart (G i))
    (root : ι) (order : List ι) where
  /-- The graph formed by joining the two corresponding terminals of each piece. -/
  graph : Graph
  /-- The glued rotation. -/
  rotation : RotationSystem graph
  /-- A surviving dart's original piece and dart in that piece. -/
  liftDart : Dart graph ↪ Σ i, Dart (G i)
  /-- The retained marker dart at the first terminal. -/
  rootDart : Dart graph
  /-- Every edge endpoint is a declared label. -/
  endpointsDeclared : ∀ v ∈ graph.incidenceVertices, v ∈ graph.vertices
  /-- The glued rotation has numerical genus zero. -/
  genusZero : rotation.NumericalGenusZero
  /-- Reversing a surviving dart reverses the original dart in its own piece. -/
  lift_reverse (d : Dart graph) :
    liftDart d.reverse = ⟨(liftDart d).1, (liftDart d).2.reverse⟩
  /-- The only missing darts of the chosen pieces are the nonroot marker ends. -/
  mem_range_liftDart (d : Σ i, Dart (G i)) :
    d ∈ Set.range liftDart ↔ d.1 ∈ root :: order ∧
      (d.1 ≠ root → d.2 ≠ marker d.1 ∧ d.2 ≠ (marker d.1).reverse)
  /-- The joined terminals are exactly the corresponding marker endpoints in each piece. -/
  vertex_at_terminals (d : Dart graph) :
    (d.vertex = rootDart.vertex ↔ (liftDart d).2.vertex = (marker (liftDart d).1).vertex) ∧
    (d.vertex = rootDart.reverse.vertex ↔
      (liftDart d).2.vertex = (marker (liftDart d).1).reverse.vertex)
  /-- An interior dart keeps its original successor in its piece. -/
  rotate_interior (d : Dart graph) :
    d.vertex ≠ rootDart.vertex → d.vertex ≠ rootDart.reverse.vertex →
      liftDart (rotation.rotate d) = ⟨(liftDart d).1, (r (liftDart d).1).rotate (liftDart d).2⟩
  /-- An interior vertex is determined by the original piece and its vertex label. -/
  vertex_interior (d e : Dart graph) :
    d.vertex ≠ rootDart.vertex → d.vertex ≠ rootDart.reverse.vertex →
      (d.vertex = e.vertex ↔
        ((liftDart d).1, (liftDart d).2.vertex) = ((liftDart e).1, (liftDart e).2.vertex))
  /-- The retained marker is the one from the root piece. -/
  lift_root : liftDart rootDart = ⟨root, marker root⟩
  /-- The two glued terminals have distinct labels. -/
  terminals_ne : rootDart.vertex ≠ rootDart.reverse.vertex
  /-- The clockwise tail concatenates the source blocks in the given order. -/
  tail_forward : (rotation.sourceTail rootDart).map liftDart =
    (root :: order).flatMap fun i => ((r i).sourceTail (marker i)).map (Sigma.mk i)
  /-- The opposite clockwise tail concatenates the source blocks in reverse piece order. -/
  tail_reverse : (rotation.sourceTail rootDart.reverse).map liftDart =
    (root :: order).reverse.flatMap fun i => ((r i).sourceTail (marker i).reverse).map (Sigma.mk i)

/-- Glue an ordered list of numerical-genus-zero pieces onto a distinguished marker edge.
The endpoint, genus and marker hypotheses apply to the selected root and list. -/
theorem exists_numericalGenusZero_glueMarkerList {ι : Type*} (G : ι → Graph)
    (r : ∀ i, RotationSystem (G i)) (marker : ∀ i, Dart (G i))
    (root : ι) (order : List ι)
    (hG : ∀ i ∈ root :: order, ∀ v ∈ (G i).incidenceVertices, v ∈ (G i).vertices)
    (hr : ∀ i ∈ root :: order, (r i).NumericalGenusZero)
    (hne : ∀ i ∈ root :: order, (marker i).vertex ≠ (marker i).reverse.vertex)
    (horder : (root :: order).Nodup) :
    Nonempty (MarkerListJoin r marker root order) := by
  let tagged (i : ι) (d : Dart (G i)) : Σ j, Dart (G j) := ⟨i, d⟩
  have tagged_injective (i : ι) : Function.Injective (tagged i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  induction order using List.reverseRecOn with
  | nil =>
    let lift : Dart (G root) ↪ Σ i, Dart (G i) := ⟨tagged root, tagged_injective root⟩
    refine ⟨{
      graph := G root
      rotation := r root
      liftDart := lift
      rootDart := marker root
      endpointsDeclared := hG root (by simp)
      genusZero := hr root (by simp)
      lift_reverse := fun _ => rfl
      mem_range_liftDart := fun ⟨i, x⟩ =>
        ⟨fun ⟨_, hd⟩ => by
          obtain rfl : root = i := congrArg Sigma.fst hd
          simp,
         fun ⟨hi, _⟩ => by
          obtain rfl : i = root := List.mem_singleton.mp hi
          exact ⟨x, rfl⟩⟩
      vertex_at_terminals := fun _ => ⟨Iff.rfl, Iff.rfl⟩
      rotate_interior := fun _ _ _ => rfl
      vertex_interior := fun d e _ _ =>
        vertex_eq_iff_of_tagged_successor r (r root) lift d e (fun _ _ => rfl)
      lift_root := rfl
      terminals_ne := hne root (by simp)
      tail_forward := by
        simp only [List.flatMap_singleton]
        rfl
      tail_reverse := by
        simp only [List.reverse_singleton, List.flatMap_singleton]
        rfl }⟩
  | append_singleton order i ih =>
    have hn : ((root :: order) ++ [i]).Nodup := horder
    obtain ⟨hp, _, hdisjoint⟩ := List.nodup_append'.mp hn
    have hi : i ∉ root :: order := fun hm => List.disjoint_left.mp hdisjoint hm (by simp)
    have hir : i ≠ root := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have retained {j : ι} (hj : j ∈ root :: order) : j ∈ root :: (order ++ [i]) :=
      List.mem_append.mpr (Or.inl hj)
    have added : i ∈ root :: (order ++ [i]) :=
      List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_singleton_self i)))
    obtain ⟨prev⟩ := ih (fun j hj => hG j (retained hj)) (fun j hj => hr j (retained hj))
      (fun j hj => hne j (retained hj)) hp
    let J := prev.graph
    let old := prev.liftDart
    let m := prev.rootDart
    obtain ⟨K, t, joined, u, hK, ht, coord, flip, cover, step, hu, hun, front, back⟩ :=
      prev.rotation.exists_numericalGenusZero_glueDisjointMarkerEdges (r i) prev.endpointsDeclared
        (hG i added) prev.genusZero (hr i added) m (marker i) prev.terminals_ne (hne i added)
    let tag : Dart J ⊕ Dart (G i) ↪ Σ j, Dart (G j) := ⟨Sum.elim old (tagged i), by
      have hne_i (d : Dart J) (h : (old d).1 = i) : False :=
        hi (h ▸ ((prev.mem_range_liftDart (old d)).mp ⟨d, rfl⟩).1)
      rintro (d | d) (e | e) he
      · exact congrArg Sum.inl (old.injective he)
      · exact (hne_i d (congrArg Sigma.fst he)).elim
      · exact (hne_i e (congrArg Sigma.fst he.symm)).elim
      · exact congrArg Sum.inr (tagged_injective i he)⟩
    let lift := joined.trans tag
    have hlift (d : Dart K) : lift d = tag (joined d) := rfl
    have htag_inl (x : Dart prev.graph) : tag (.inl x) = prev.liftDart x := rfl
    have htag_inr (x : Dart (G i)) : tag (.inr x) = ⟨i, x⟩ := rfl
    have hu' : joined u.reverse = .inl m.reverse :=
      (flip u).trans (congrArg (Sum.map Dart.reverse Dart.reverse) hu)
    have frontName : u.vertex = 2 * m.vertex := by
      rw [coord u, hu]
      rfl
    have backName : u.reverse.vertex = 2 * m.reverse.vertex := by
      rw [coord u.reverse, hu']
      rfl
    have ends (d : Dart K) :
        (d.vertex = u.vertex ↔ (lift d).2.vertex = (marker (lift d).1).vertex) ∧
        (d.vertex = u.reverse.vertex ↔ (lift d).2.vertex = (marker (lift d).1).reverse.vertex) := by
      rw [frontName, backName, coord d, hlift d]
      cases joined d with
      | inl x =>
        exact ⟨(show 2 * x.vertex = 2 * m.vertex ↔ x.vertex = m.vertex by omega).trans
          (prev.vertex_at_terminals x).1, (show 2 * x.vertex = 2 * m.reverse.vertex ↔
          x.vertex = m.reverse.vertex by omega).trans (prev.vertex_at_terminals x).2⟩
      | inr x =>
        change (_ = 2 * m.vertex ↔ x.vertex = (marker i).vertex) ∧
          (_ = 2 * m.reverse.vertex ↔ x.vertex = (marker i).reverse.vertex)
        simp only [Sum.elim_inr]
        have hne' := hne i added
        have htm : m.vertex ≠ m.reverse.vertex := prev.terminals_ne
        by_cases h1 : x.vertex = (marker i).vertex
        · rw [ite_eq_left h1]
          exact ⟨by simp [h1], by simp [h1, hne', htm]⟩
        · rw [ite_eq_right h1]
          by_cases h2 : x.vertex = (marker i).reverse.vertex
          · rw [ite_eq_left h2]
            exact ⟨by simp [h2, hne'.symm, htm.symm], by simp [h2]⟩
          · rw [ite_eq_right h2]
            exact ⟨⟨by omega, fun h => (h1 h).elim⟩, ⟨by omega, fun h => (h2 h).elim⟩⟩
    have nextInterior (d : Dart K) (hf : d.vertex ≠ u.vertex) (hb : d.vertex ≠ u.reverse.vertex) :
        lift (t.rotate d) = ⟨(lift d).1, (r (lift d).1).rotate (lift d).2⟩ := by
      have hfront : (tag (joined d)).2.vertex ≠ (marker (tag (joined d)).1).vertex :=
        fun h => hf ((ends d).1.mpr h)
      have hback : (tag (joined d)).2.vertex ≠ (marker (tag (joined d)).1).reverse.vertex :=
        fun h => hb ((ends d).2.mpr h)
      rw [hlift (t.rotate d), hlift d]
      cases hd : joined d with
      | inl x =>
        rw [hd] at hfront hback
        have hf' := fun h => hfront ((prev.vertex_at_terminals x).1.mp h)
        have hb' := fun h => hback ((prev.vertex_at_terminals x).2.mp h)
        have hh := step d (by rw [hd]; exact ⟨hf', hb'⟩)
        rw [hd] at hh
        exact (congrArg tag hh).trans (prev.rotate_interior x hf' hb')
      | inr x =>
        rw [hd] at hfront hback
        have hh := step d (by rw [hd]; exact ⟨hfront, hback⟩)
        rw [hd] at hh
        exact congrArg tag hh
    refine ⟨{
      graph := K
      rotation := t
      liftDart := lift
      rootDart := u
      endpointsDeclared := hK
      genusZero := ht
      lift_reverse := fun d => by
        rw [hlift d.reverse, hlift d, flip]
        cases joined d with
        | inl x => exact prev.lift_reverse x
        | inr x => rfl
      mem_range_liftDart := fun x => by
        change x ∈ Set.range (tag ∘ joined) ↔ x.1 ∈ (root :: order) ++ [i] ∧ _
        rw [Set.range_comp]
        simp only [Set.mem_image, cover, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨y | y, ⟨hy₁, hy₂⟩, rfl⟩
          · obtain ⟨hin, hx⟩ := (prev.mem_range_liftDart (old y)).mp ⟨y, rfl⟩
            exact ⟨Or.inl hin, hx⟩
          · exact ⟨Or.inr rfl, fun _ =>
              ⟨fun h => hy₁ (congrArg Sum.inr h), fun h => hy₂ (congrArg Sum.inr h)⟩⟩
        · rintro ⟨hin | hin, hx⟩
          · obtain ⟨y, hy⟩ := (prev.mem_range_liftDart x).mpr ⟨hin, hx⟩
            exact ⟨.inl y, ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩, hy⟩
          · rcases x with ⟨j, x⟩
            obtain rfl : j = i := hin
            obtain ⟨h₁, h₂⟩ := hx hir
            exact ⟨.inr x, ⟨fun h => h₁ (Sum.inr.inj h), fun h => h₂ (Sum.inr.inj h)⟩, rfl⟩
      vertex_at_terminals := ends
      rotate_interior := nextInterior
      vertex_interior := fun d e hf hb =>
        vertex_eq_iff_of_tagged_successor r t lift d e fun x hx =>
          nextInterior x (hx.trans_ne hf) (hx.trans_ne hb)
      lift_root := (congrArg tag hu).trans prev.lift_root
      terminals_ne := hun
      tail_forward := by
        have h := congrArg (List.map tag) front
        change (t.sourceTail u).map (fun d => tag (joined d)) =
          ((root :: order) ++ [i]).flatMap fun j => ((r j).sourceTail (marker j)).map (Sigma.mk j)
        rw [List.flatMap_append, List.flatMap_singleton, ← prev.tail_forward]
        simpa only [List.map_append, List.map_map, Function.comp_def, htag_inl, htag_inr, m] using h
      tail_reverse := by
        have h := congrArg (List.map tag) back
        change (t.sourceTail u.reverse).map (fun d => tag (joined d)) =
          ((root :: order) ++ [i]).reverse.flatMap fun j =>
            ((r j).sourceTail (marker j).reverse).map (Sigma.mk j)
        rw [List.reverse_append, List.reverse_singleton, List.flatMap_append,
          List.flatMap_singleton, ← prev.tail_reverse]
        simpa only [List.map_append, List.map_map, Function.comp_def,
          htag_inl, htag_inr, m] using h }⟩

end Cslib.Complexity.Graph.RotationSystem
