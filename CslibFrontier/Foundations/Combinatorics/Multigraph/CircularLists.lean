/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import CslibFrontier.Foundations.GroupTheory.Perm.CycleOrder
import CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-!
# Circular lists of edge ends, merged along a forest

Parallel graph algorithms keep, for every group of vertices, a circular linked list of
entries, each an end of an edge. Here the entries are any type `δ`, `pt d` is the vertex
an entry is stored at, and a permutation `next` gives each entry its successor.
`IsListing ends G pt D next` says that two stored entries are in one list exactly when
the edges `G` join their vertices.

For finitely many stored entries of an ordered type, a map that sends every entry to the
next larger entry whose vertex `G` joins to its own, and the largest such entry to the
least, gives such lists (`IsListing.exists_of_isCyclicSucc`).

Two lists, one of them finite, are joined by exchanging the successors of one entry of
each: `next * swap a b` (`IsListing.mul_swap`). For further edges `T`, stored at both
ends, let `θ` send each of the two entries of every edge of `T` to the other. Then
`next * θ` exchanges the successors of the two entries of every edge at once, and if
finitely many entries are stored and no edge of `T` closes a circuit with `G` and the
rest of `T`, the new lists are the lists for `G ∪ T` (`IsListing.mul`). The lists of a
whole tree are thus merged by independent writes.
[ChongHanLam2001] merge adjacency lists this way (§3.3, where they credit Tarjan and
Vishkin), and the Euler tour of a forest is the case `G = ∅`.

## Main definitions

* `Cslib.Multigraph.IsListing`: the cycles of `next` on the stored entries are the
  classes of `Joins ends G`.

## Main results

* `Cslib.Multigraph.IsListing.exists_of_isCyclicSucc`: lists from a cyclic successor.
* `Cslib.Multigraph.IsListing.mul_swap`: joining two lists.
* `Cslib.Multigraph.IsListing.mul`: merging along a forest.
* `Cslib.Multigraph.IsListing.label_spec`: one leader per list labels the classes.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3.3.
-/

public section

namespace Cslib.Multigraph

open Equiv Equiv.Perm Cslib.ForMathlib.Equiv.Perm

variable {V E δ : Type*} {ends : E → Sym2 V}

/-- The stored entries `D` are closed under `next`, and two of them are in one cycle of
`next` exactly when the edges `G` join their vertices. -/
structure IsListing (ends : E → Sym2 V) (G : Set E) (pt : δ → V) (D : Set δ)
    (next : Perm δ) : Prop where
  /-- The successor of an entry is stored exactly when the entry is. -/
  apply_mem_iff (d : δ) : next d ∈ D ↔ d ∈ D
  /-- The lists are the classes of `Joins ends G`. -/
  sameCycle_iff {d d' : δ} : d ∈ D → d' ∈ D →
    (next.SameCycle d d' ↔ Joins ends G (pt d) (pt d'))

namespace IsListing

variable {G T : Set E} {pt : δ → V} {D : Set δ} {next θ : Perm δ} {edge : δ → E}

/-- **Lists from a cyclic successor.** Let finitely many entries of an ordered type be
stored, and let `S` relate every entry to itself and two different entries exactly when
both are stored and `G` joins their vertices. A map that sends each entry to the next
larger entry of its class, and the largest to the least, is a permutation, and it gives
the lists for `G`. For `G = ∅` these are the lists of the stored entries at each vertex. -/
theorem exists_of_isCyclicSucc [PartialOrder δ] (hD : D.Finite) {S : δ → δ → Prop}
    {nxt : δ → δ} (h : CycleOrder.IsCyclicSucc S nxt)
    (hS : ∀ d d', S d d' ↔ d = d' ∨ d ∈ D ∧ d' ∈ D ∧ Joins ends G (pt d) (pt d')) :
    ∃ next : Perm δ, ⇑next = nxt ∧ IsListing ends G pt D next := by
  have hJ := Joins.equivalence (ends := ends) (S := G)
  have hequiv : Equivalence S := by
    refine ⟨fun d => (hS d d).2 (.inl rfl), fun {d d'} hdd => ?_, fun {a b c} hab hbc => ?_⟩
    · rcases (hS d d').1 hdd with rfl | ⟨hd, hd', hj⟩
      exacts [hdd, (hS d' d).2 (.inr ⟨hd', hd, hJ.symm hj⟩)]
    · rcases (hS a b).1 hab with rfl | ⟨ha, -, hj⟩
      · exact hbc
      rcases (hS b c).1 hbc with rfl | ⟨-, hc, hj'⟩
      exacts [hab, (hS a c).2 (.inr ⟨ha, hc, hJ.trans hj hj'⟩)]
  have hfin (d : δ) : {d' | S d d'}.Finite := (hD.insert d).subset fun d' hdd =>
    ((hS d d').1 hdd).elim (fun heq => .inl heq.symm) fun hmem => .inr hmem.2.1
  obtain ⟨next, rfl, hnext⟩ := h.exists_perm hequiv hfin
  refine ⟨next, rfl, fun d => ?_, fun {d d'} hd hd' => ?_⟩
  · rcases (hS _ _).1 ((hnext d (next d)).1 ⟨1, zpow_one next ▸ rfl⟩) with heq | ⟨hd, hd', -⟩
    · rw [← heq]
    · exact iff_of_true hd' hd
  · rw [hnext, hS]
    exact ⟨fun hs => hs.elim (fun heq => heq ▸ hJ.refl _) fun hs => hs.2.2,
      fun hj => .inr ⟨hd, hd', hj⟩⟩

/-- A stored entry of finitely many returns to itself: its list is finite. -/
private theorem mem_periodicPts (h : IsListing ends G pt D next) (hD : D.Finite) {d : δ}
    (hd : d ∈ D) : d ∈ Function.periodicPts next := by
  have hmem (n : ℕ) : next^[n] d ∈ D := by
    induction n with
    | zero => exact hd
    | succ n ih => rw [Function.iterate_succ_apply']; exact (h.apply_mem_iff _).2 ih
  obtain ⟨m, n, hlt, heq⟩ := hD.exists_lt_map_eq_of_forall_mem hmem
  exact Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt)
    (Function.iterate_cancel next.injective heq.symm)

/-- **Joining two lists.** Exchanging the successors of two stored entries whose vertices
`G` does not join, the list of the first being finite, gives the lists for `G` and an edge
between the two vertices. -/
theorem mul_swap [DecidableEq δ] (h : IsListing ends G pt D next) {a b : δ}
    (hfin : a ∈ Function.periodicPts next) (ha : a ∈ D) (hb : b ∈ D) {e : E}
    (he : ends e = s(pt a, pt b)) (hab : ¬Joins ends G (pt a) (pt b)) :
    IsListing ends (insert e G) pt D (next * swap a b) := by
  refine ⟨fun d => ?_, fun {d d'} hd hd' => ?_⟩
  · rw [Perm.mul_apply, h.apply_mem_iff]
    exact Equiv.predicate_swap (· ∈ D) a b (iff_of_true ha hb) d
  · rw [CycleSurgery.sameCycle_mul_swap_iff_of_not_sameCycle
      (mt (h.sameCycle_iff ha hb).1 hab) hfin, joins_insert_iff, h.sameCycle_iff hd hd',
      h.sameCycle_iff hd ha, h.sameCycle_iff hb hd', h.sameCycle_iff hd hb,
      h.sameCycle_iff ha hd']
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (h1 | h1)
      exacts [⟨_, _, he, h1⟩, ⟨_, _, he.trans Sym2.eq_swap, h1⟩]
    · rintro ⟨x, y, hxy, h1⟩
      rcases Sym2.eq_iff.1 (he.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl h1, .inr h1]

/-- An involution without one of its exchanged pairs moves only points outside the pair,
agrees with `θ` there, is an involution, and moves a proper subset of the points. -/
private theorem peel [DecidableEq δ] {θ θ' : Perm δ} (hθ : ∀ d, θ (θ d) = d)
    {a : δ} (ha : θ a ≠ a) (hθ' : θ' = θ * swap a (θ a)) :
    (∀ z, θ' z ≠ z → z ≠ a ∧ z ≠ θ a) ∧ (∀ z, z ≠ a → z ≠ θ a → θ' z = θ z) ∧
      (∀ z, θ' (θ' z) = z) ∧ {z | θ' z ≠ z} ⊂ {z | θ z ≠ z} := by
  have hfix : θ' a = a ∧ θ' (θ a) = θ a := by simp [hθ', hθ]
  have hother (z : δ) (hza : z ≠ a) (hzθ : z ≠ θ a) : θ' z = θ z := by
    rw [hθ', Perm.mul_apply, swap_apply_of_ne_of_ne hza hzθ]
  have hne (z : δ) (hz : θ' z ≠ z) : z ≠ a ∧ z ≠ θ a :=
    ⟨fun h => hz (h ▸ hfix.1), fun h => hz (h ▸ hfix.2)⟩
  refine ⟨hne, hother, fun z => ?_, fun z hz => ?_, fun hsub => hsub ha hfix.1⟩
  · by_cases hz : θ' z = z
    · rw [hz, hz]
    · obtain ⟨hza, hzθ⟩ := hne z hz
      rw [hother z hza hzθ, hother _ (fun h => hzθ (by rw [← hθ z, h]))
        (fun h => hza (θ.injective h)), hθ]
  · exact (hother z (hne z hz).1 (hne z hz).2 ▸ hz : θ z ≠ z)

/-- A permutation that meets the hypotheses of `mul` exchanges entries in pairs. Remove the
edge of a moved entry `d`: the entries on the side of `pt d` are a set that `d` leaves
under `θ`. As many entries enter the set as leave it, and one that enters has the edge of
`d`, so it is the image of `d` and `d` is its image. -/
private theorem involutive_of_forest (hD : D.Finite)
    (hmove : ∀ d, θ d ≠ d → d ∈ D ∧ edge d ∈ T ∧ ends (edge d) = s(pt d, pt (θ d)))
    (huniq : ∀ d d', θ d ≠ d → θ d' ≠ d' → edge d' = edge d → d' = d ∨ d' = θ d)
    (forest : ∀ e ∈ T, ∀ x y, ends e = s(x, y) → ¬Joins ends (G ∪ T \ {e}) x y) (d : δ) :
    θ (θ d) = d := by
  classical
  by_cases hd : θ d = d
  · rw [hd, hd]
  obtain ⟨hdD, hdT, hends⟩ := hmove d hd
  have hsep := forest _ hdT _ _ hends
  have hJ := Joins.equivalence (ends := ends) (S := G ∪ T \ {edge d})
  let A : Finset δ := hD.toFinset.filter fun z => Joins ends (G ∪ T \ {edge d}) (pt d) (pt z)
  have hA (z : δ) : z ∈ A ↔ z ∈ D ∧ Joins ends (G ∪ T \ {edge d}) (pt d) (pt z) := by
    simp [A]
  have hB (z : δ) : z ∈ A.map θ.symm.toEmbedding ↔ θ z ∈ A := Finset.mem_map_equiv
  obtain ⟨d', hd'⟩ : (A.map θ.symm.toEmbedding \ A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_comm (A.card_map _)]
    exact Finset.card_pos.2 ⟨d, Finset.mem_sdiff.2
      ⟨(hA d).2 ⟨hdD, hJ.refl _⟩, fun hmem => hsep ((hA _).1 ((hB d).1 hmem)).2⟩⟩
  obtain ⟨hin, hout⟩ := Finset.mem_sdiff.1 hd'
  rw [hB] at hin
  have hd'θ : θ d' ≠ d' := fun heq => hout (heq ▸ hin)
  obtain ⟨hd'D, hd'T, hends'⟩ := hmove d' hd'θ
  have hedge : edge d' = edge d := by
    by_contra hne
    exact hout ((hA d').2 ⟨hd'D, hJ.trans ((hA _).1 hin).2
      (Joins.of_mem (Or.inr ⟨hd'T, hne⟩) hends').symm⟩)
  have hne : d' ≠ d := fun heq => hout (heq ▸ (hA d).2 ⟨hdD, hJ.refl _⟩)
  rw [← (huniq d d' hd hd'θ hedge).resolve_left hne]
  exact ((huniq d' d hd'θ hd hedge.symm).resolve_left (Ne.symm hne)).symm

/-- **Merging along a forest.** Let finitely many entries be stored. Let `θ` move only
stored entries, let every entry it moves be an end of an edge of `T` whose other end is at
the image of the entry, let two moved entries with the same edge be each other's images,
and let every edge of `T` have a moved entry. If no edge of `T` closes a circuit with `G`
and the rest of `T`, then `next * θ` lists the classes of `G ∪ T`. For `G = ∅` the last
hypothesis says that `T` is a forest (`IsAcyclic ends T`).

Such a `θ` exchanges the two entries of every edge of `T`; the proof derives this first,
and then exchanges the successors of one pair at a time (`mul_swap`). -/
theorem mul (h : IsListing ends G pt D next) (hD : D.Finite)
    (hmove : ∀ d, θ d ≠ d → d ∈ D ∧ edge d ∈ T ∧ ends (edge d) = s(pt d, pt (θ d)))
    (huniq : ∀ d d', θ d ≠ d → θ d' ≠ d' → edge d' = edge d → d' = d ∨ d' = θ d)
    (hT : ∀ e ∈ T, ∃ d, θ d ≠ d ∧ edge d = e)
    (forest : ∀ e ∈ T, ∀ x y, ends e = s(x, y) → ¬Joins ends (G ∪ T \ {e}) x y) :
    IsListing ends (G ∪ T) pt D (next * θ) := by
  classical
  have hθ := involutive_of_forest hD hmove huniq forest
  induction hn : {d | θ d ≠ d}.ncard using Nat.strong_induction_on generalizing θ T with
  | _ n ih =>
  rcases Set.eq_empty_or_nonempty {d | θ d ≠ d} with h0 | ⟨a, haθ⟩
  · obtain rfl : θ = 1 := Equiv.ext fun d =>
      not_not.1 fun hd => Set.eq_empty_iff_forall_notMem.1 h0 d hd
    obtain rfl : T = ∅ := Set.eq_empty_of_forall_notMem fun e he => by
      obtain ⟨d, hd, -⟩ := hT e he
      exact hd rfl
    rwa [mul_one, Set.union_empty]
  replace haθ : θ a ≠ a := haθ
  have hbθ : θ (θ a) ≠ θ a := fun h => haθ (θ.injective h)
  obtain ⟨haD, haT, hends⟩ := hmove a haθ
  have hsplit := forest (edge a) haT _ _ hends
  -- the two entries of the pair carry the same edge: a second edge would close a circuit
  have hedge : edge (θ a) = edge a := by
    by_contra hne
    obtain ⟨-, hbT, hbends⟩ := hmove (θ a) hbθ
    rw [hθ] at hbends
    exact hsplit (Joins.of_mem (S := G ∪ T \ {edge a}) (Or.inr ⟨hbT, hne⟩) hbends).symm
  -- `θ'` exchanges the other pairs
  set θ' : Perm δ := θ * swap a (θ a) with hθ'
  obtain ⟨hne, hother, hinv, hcard⟩ := peel hθ haθ hθ'
  have hmoved (z : δ) (hz : θ' z ≠ z) : θ z ≠ z := by
    rwa [← hother z (hne z hz).1 (hne z hz).2]
  have hlist : IsListing ends (G ∪ T \ {edge a}) pt D (next * θ') := by
    refine ih _ (hn ▸ Set.ncard_lt_ncard hcard (hD.subset fun d hd => (hmove d hd).1))
      (T := T \ {edge a}) (fun z hz => ?_)
      (fun d d' hd hd' hee => ?_) ?_ (fun e he x y hxy hj => ?_) hinv rfl
    · obtain ⟨hza, hzθ⟩ := hne z hz
      obtain ⟨hzD, hzT, hzends⟩ := hmove z (hmoved z hz)
      refine ⟨hzD, ⟨hzT, fun hee => ?_⟩, hother z hza hzθ ▸ hzends⟩
      rcases huniq a z haθ (hmoved z hz) hee with rfl | rfl
      exacts [hza rfl, hzθ rfl]
    · rw [hother d (hne d hd).1 (hne d hd).2]
      exact huniq d d' (hmoved d hd) (hmoved d' hd') hee
    · rintro e ⟨he, hea⟩
      obtain ⟨d, hd, rfl⟩ := hT e he
      have hda : d ≠ a := fun h => hea (h ▸ rfl)
      have hdθ : d ≠ θ a := fun h => hea (h ▸ hedge)
      exact ⟨d, by rwa [hother d hda hdθ], rfl⟩
    · exact forest e he.1 x y hxy
        (hj.mono (Set.union_subset_union_right G (Set.sdiff_subset_sdiff_left Set.sdiff_subset)))
  have hfinal := hlist.mul_swap (hlist.mem_periodicPts hD haD) haD (hmove (θ a) hbθ).1
    hends hsplit
  have hmul : next * θ' * swap a (θ a) = next * θ := by
    rw [hθ', mul_assoc, mul_assoc, swap_mul_self, mul_one]
  have hset : insert (edge a) (G ∪ T \ {edge a}) = G ∪ T := by
    ext e
    by_cases he : e = edge a
    · simp [he, haT]
    · simp [he]
  rwa [hmul, hset] at hfinal

/-- **Component labels from list leaders.** Let `lead` send every stored entry to an
entry of its list, the same for all entries of the list, and let every end of an edge of
`G` have a stored entry. Label a vertex with a stored entry by the vertex of the leader
of its list, and every other vertex by itself. Then labels are their own labels, and two
vertices have the same label exactly when `G` joins them. -/
theorem label_spec (h : IsListing ends G pt D next) {lead : δ → δ}
    (hlead : ∀ d ∈ D, next.SameCycle d (lead d))
    (hconst : ∀ d ∈ D, ∀ d', next.SameCycle d d' → lead d' = lead d)
    (hD : ∀ e ∈ G, ∀ v ∈ ends e, ∃ d ∈ D, pt d = v)
    {label : V → V} (hlab : ∀ d ∈ D, label (pt d) = pt (lead d))
    (hiso : ∀ v, (∀ d ∈ D, pt d ≠ v) → label v = v) :
    (∀ v, label (label v) = label v) ∧ ∀ v v', label v = label v' ↔ Joins ends G v v' := by
  have hmem (d : δ) (hd : d ∈ D) : lead d ∈ D :=
    (SameCycle.iff_of_forall_apply_iff h.apply_mem_iff (hlead d hd)).1 hd
  -- a vertex with an entry and a vertex without one
  have hmixed (v v' : V) (hv : ∃ d ∈ D, pt d = v) (hv' : ∀ d ∈ D, pt d ≠ v') :
      label v ≠ label v' ∧ ¬Joins ends G v v' := by
    obtain ⟨d, hd, rfl⟩ := hv
    refine ⟨fun heq => hv' _ (hmem d hd) ?_, fun hj => ?_⟩
    · rw [← hlab d hd, heq, hiso v' hv']
    · obtain ⟨e, he, hmem'⟩ := hj.symm.exists_mem_of_ne fun heq => hv' d hd heq.symm
      obtain ⟨d', hd', hpt⟩ := hD e he v' hmem'
      exact hv' d' hd' hpt
  refine ⟨fun v => ?_, fun v v' => ?_⟩
  · by_cases hv : ∃ d ∈ D, pt d = v
    · obtain ⟨d, hd, rfl⟩ := hv
      rw [hlab d hd, hlab _ (hmem d hd), hconst d hd _ (hlead d hd)]
    · have hself := hiso v fun d hd hpt => hv ⟨d, hd, hpt⟩
      rw [hself, hself]
  · by_cases hv : ∃ d ∈ D, pt d = v <;> by_cases hv' : ∃ d ∈ D, pt d = v'
    · obtain ⟨d, hd, rfl⟩ := hv
      obtain ⟨d', hd', rfl⟩ := hv'
      rw [hlab d hd, hlab d' hd', ← h.sameCycle_iff hd hd']
      constructor
      · intro heq
        have hc := (h.sameCycle_iff (hmem d hd) (hmem d' hd')).2 (heq ▸ Joins.refl _)
        exact ((hlead d hd).trans hc).trans (hlead d' hd').symm
      · intro hc
        rw [hconst d hd d' hc]
    · have := hmixed v v' hv fun d hd hpt => hv' ⟨d, hd, hpt⟩
      exact iff_of_false this.1 this.2
    · have := hmixed v' v hv' fun d hd hpt => hv ⟨d, hd, hpt⟩
      exact iff_of_false (fun heq => this.1 heq.symm) fun hj => this.2 hj.symm
    · rw [hiso v fun d hd hpt => hv ⟨d, hd, hpt⟩, hiso v' fun d hd hpt => hv' ⟨d, hd, hpt⟩]
      refine ⟨fun heq => heq ▸ Joins.refl _, fun hj => by_contra fun hne => ?_⟩
      obtain ⟨e, he, hmem'⟩ := hj.exists_mem_of_ne hne
      obtain ⟨d, hd, hpt⟩ := hD e he v hmem'
      exact hv ⟨d, hd, hpt⟩

end IsListing

end Cslib.Multigraph
