/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

/-!
# Alternating-chain decomposition for finite graph matchings

Given two edge matchings `I, F` of a finite simple graph `G = (V, E)` equipped with a linear order
on `V`, this module formalizes the structural decomposition of the symmetric difference `I ∆ F`
into vertex-disjoint alternating open paths and alternating even cycles, used to construct the
canonical paths of [JerrumSinclair1989], Section 4 (pp. 1164-1166).

## Main definitions

* `Cslib.Probability.MarkovChain.listEdges`: consecutive edge set of a vertex list.
* `Cslib.Probability.MarkovChain.IsAltVertexList`: alternating `(I \ F)` / `(F \ I)` edge invariant
  along a vertex list.
* `Cslib.Probability.MarkovChain.symmDiffCompsOf`,
  `Cslib.Probability.MarkovChain.symmDiffCompEndpoints`,
  `Cslib.Probability.MarkovChain.symmDiffCompVertices`: connected components, degree-1 endpoints,
  and canonical ordered vertex traversal (from `min(endpoints)` on open paths, and from `min(Q)`
  starting with its `I \ F` edge on even cycles) of `I ∆ F`.

## Main results

* `Cslib.Probability.MarkovChain.symmDiffCompVertices_openPath_spec`,
  `Cslib.Probability.MarkovChain.symmDiffCompVertices_cycle_spec`: full structural characterization
  of open-path and even-cycle traversals.
* `Cslib.Probability.MarkovChain.edgesWithin_eq_listEdges_path`,
  `Cslib.Probability.MarkovChain.edgesWithin_eq_listEdges_cycle`: exact edge-set recovery for open
  paths and even cycles.

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1164-1166).
-/

public section

open scoped symmDiff

namespace Cslib.Probability.MarkovChain

open Finset SimpleGraph Cslib.Combinatorics.HamiltonianAndGallai

/-! ### List-edge utilities -/

section ListEdges

variable {V : Type*} [DecidableEq V]

/-- Consecutive edges of a vertex list `vs`. -/
@[expose] def listEdges : List V → Finset (Sym2 V)
  | u :: v :: rest => insert s(u, v) (listEdges (v :: rest))
  | _ => ∅

/-- Alternating edge-membership invariant on a vertex list: `useI = true` starts with an edge in
`I \ F`, and `useI = false` starts with an edge in `F \ I`. -/
@[expose] def IsAltVertexList (I F : Finset (Sym2 V)) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | true, u :: v :: rest => s(u, v) ∈ I \ F ∧ IsAltVertexList I F false (v :: rest)
  | false, u :: v :: rest => s(u, v) ∈ F \ I ∧ IsAltVertexList I F true (v :: rest)

/-- Characterization of membership in `listEdges vs` by consecutive indices. -/
theorem mem_listEdges_iff {vs : List V} {e : Sym2 V} :
    e ∈ listEdges vs ↔ ∃ (i : ℕ) (hi : i + 1 < vs.length), e = s(vs[i], vs[i + 1]) := by
  induction vs with
  | nil => simp [listEdges]
  | cons u tl ih =>
    cases tl with
    | nil => simp [listEdges]
    | cons v rest =>
      simp only [listEdges, Finset.mem_insert, ih]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨k, by simpa using hi, rfl⟩

/-- Appending a vertex `a` to a nonempty list `l` inserts the single closing edge
`s(l.getLast hl, a)`. -/
theorem listEdges_append_singleton :
    ∀ (l : List V) (hl : l ≠ []) (a : V),
      listEdges (l ++ [a]) = insert s(l.getLast hl, a) (listEdges l)
  | [], hl, _ => (hl rfl).elim
  | [x], _, a => by simp [listEdges]
  | x :: y :: rest, _, a => by
    have ih := listEdges_append_singleton (y :: rest) (List.cons_ne_nil _ _) a
    change insert s(x, y) (listEdges ((y :: rest) ++ [a])) =
      insert s((x :: y :: rest).getLast _, a) (insert s(x, y) (listEdges (y :: rest)))
    rw [ih, List.getLast_cons (List.cons_ne_nil _ _)]
    exact Finset.insert_comm _ _ _

/-- Reversing a vertex list preserves its undirected consecutive edge set. -/
theorem listEdges_reverse (vs : List V) : listEdges vs.reverse = listEdges vs := by
  induction vs with
  | nil => simp [listEdges]
  | cons u tl ih =>
    cases tl with
    | nil => simp [listEdges]
    | cons v rest =>
      rw [List.reverse_cons,
        listEdges_append_singleton (v :: rest).reverse (by simp) u,
        List.getLast_reverse, List.head_cons, Sym2.eq_swap, ih]
      rfl

/-- An edge in `listEdges ps` incident to `ps[i]` in a duplicate-free list `ps` connects `ps[i]`
to `ps[i + 1]` or `ps[i - 1]`. -/
theorem listEdges_incident_eq {ps : List V} (hnd : ps.Nodup) {i : ℕ} (hi : i < ps.length)
    {w : V} (hmem : s(ps[i], w) ∈ listEdges ps) :
    (∃ h1 : i + 1 < ps.length, w = ps[i + 1]'h1) ∨
    (∃ h0 : 0 < i, w = ps[i - 1]'(by omega)) := by
  obtain ⟨k, hk, heq⟩ := mem_listEdges_iff.mp hmem
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hik : i = k := congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨k, by omega⟩) h1)
    subst hik
    exact Or.inl ⟨hk, h2⟩
  · have hik : i = k + 1 := congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨k + 1, hk⟩) h1)
    subst hik
    exact Or.inr ⟨Nat.succ_pos k, h2⟩

end ListEdges

/-! ### Alternating-chain decomposition of `I ∆ F` -/

section AlternatingDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

private abbrev decEdgeGraph (D : Finset (Sym2 V)) :
    DecidableRel (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))).Adj :=
  fun u v => decidable_of_iff (s(u, v) ∈ D ∧ u ≠ v) (by simp [SimpleGraph.fromEdgeSet_adj])

/-- Connected-component vertex finsets of the graph with edge set `D`. -/
def symmDiffCompsOf (D : Finset (Sym2 V)) : Finset (Finset V) :=
  letI := decEdgeGraph D
  inducedCompFinsets (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) Finset.univ

omit [LinearOrder V] in
/-- Unfolding equation identifying `symmDiffCompsOf D` with `inducedCompFinsets` on
`SimpleGraph.fromEdgeSet D`, independent of the `DecidableRel` instance. -/
theorem symmDiffCompsOf_eq (D : Finset (Sym2 V))
    [DecidableRel (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))).Adj] :
    symmDiffCompsOf D =
      inducedCompFinsets (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) Finset.univ := by
  unfold symmDiffCompsOf
  congr!

omit [LinearOrder V] in
/-- Every connected component in `symmDiffCompsOf D` is nonempty. -/
theorem symmDiffCompsOf_nonempty {D : Finset (Sym2 V)} {Q : Finset V}
    (hQ : Q ∈ symmDiffCompsOf D) : Q.Nonempty := by
  let _ := decEdgeGraph D
  exact (mem_inducedCompFinsets_props _ Finset.univ hQ).nonempty

omit [LinearOrder V] in
/-- Every vertex belongs to some connected component in `symmDiffCompsOf D`. -/
theorem exists_mem_symmDiffCompsOf (D : Finset (Sym2 V)) (v : V) :
    ∃ Q ∈ symmDiffCompsOf D, v ∈ Q := by
  let _ := decEdgeGraph D
  exact ⟨iterInducedNbh (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) Finset.univ
      (Finset.univ : Finset V).card {v},
    Finset.mem_image_of_mem _ (Finset.mem_univ v),
    subset_iterInducedNbh _ _ _ _ (Finset.mem_singleton_self v)⟩

omit [LinearOrder V] in
/-- Distinct components in `symmDiffCompsOf D` are vertex-disjoint. -/
theorem symmDiffCompsOf_pairwiseDisjoint {D : Finset (Sym2 V)} {Q₁ Q₂ : Finset V}
    (h₁ : Q₁ ∈ symmDiffCompsOf D) (h₂ : Q₂ ∈ symmDiffCompsOf D) (hne : Q₁ ≠ Q₂) :
    Disjoint Q₁ Q₂ := by
  let _ := decEdgeGraph D
  exact inducedCompFinsets_pairwiseDisjoint _ Finset.univ Q₁ h₁ Q₂ h₂ hne

omit [LinearOrder V] in
/-- Components of `symmDiffCompsOf D` are closed under edges in `D`. -/
theorem symmDiffCompsOf_closed {D : Finset (Sym2 V)} {Q : Finset V}
    (hQ : Q ∈ symmDiffCompsOf D) {u v : V} (hu : u ∈ Q) (huv : s(u, v) ∈ D) :
    v ∈ Q := by
  rcases eq_or_ne u v with rfl | hne
  · exact hu
  · let _ := decEdgeGraph D
    exact (mem_inducedCompFinsets_props _ Finset.univ hQ).closed u hu v (Finset.mem_univ v)
      (by simp [SimpleGraph.fromEdgeSet_adj, huv, hne])

omit [LinearOrder V] in
/-- Any two vertices in a component of `symmDiffCompsOf D` are reachable inside `Q`. -/
theorem symmDiffCompsOf_connected {D : Finset (Sym2 V)} {Q : Finset V}
    (hQ : Q ∈ symmDiffCompsOf D) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) :
    ((SimpleGraph.fromEdgeSet (D : Set (Sym2 V))).induce (Q : Set V)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  let _ := decEdgeGraph D
  exact (mem_inducedCompFinsets_props (SimpleGraph.fromEdgeSet (D : Set (Sym2 V)))
    Finset.univ hQ).connected ⟨u, hu⟩ ⟨v, hv⟩

omit [LinearOrder V] in
/-- Flipping along a component `Q ∈ symmDiffCompsOf (symmDiff I F)` satisfies the full
`SymmDiffComponentFlip` invariants (matching preservation, coverage swap, cardinality balance,
and at most two coverage-asymmetric vertices). -/
theorem symmDiffCompsOf_flip {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F)) :
    SymmDiffComponentFlip G I F Q := by
  let _ := decEdgeGraph (symmDiff I F)
  exact symmDiff_component_flip G hI hF hQ

omit [LinearOrder V] in
/-- Every component of the empty edge set has cardinality at most `1`. -/
theorem symmDiffCompsOf_empty_card_le_one {Q : Finset V}
    (hQ : Q ∈ symmDiffCompsOf (∅ : Finset (Sym2 V))) : Q.card ≤ 1 := by
  by_contra hgt
  let _ := decEdgeGraph (∅ : Finset (Sym2 V))
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (show 1 < Q.card by omega) v
  obtain ⟨u, hadj⟩ := ((mem_inducedCompFinsets_props _ Finset.univ hQ).connected
    ⟨v, hv⟩ ⟨w, hw⟩).nonempty_neighborSet_left (fun h => hvw (congrArg Subtype.val h).symm)
  simp at hadj

omit [LinearOrder V] in
/-- Every non-loop edge in `D` lies in a nontrivial component `Q ∈ symmDiffCompsOf D`. -/
theorem exists_symmDiffCompsOf_of_mem {D : Finset (Sym2 V)} {u v : V}
    (huv : s(u, v) ∈ D) (hne : u ≠ v) :
    ∃ Q ∈ symmDiffCompsOf D, 2 ≤ Q.card ∧ u ∈ Q ∧ v ∈ Q := by
  let _ := decEdgeGraph D
  set Q := iterInducedNbh (SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) Finset.univ
    (Finset.univ : Finset V).card {u}
  have hQc : Q ∈ symmDiffCompsOf D := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have huQ : u ∈ Q := subset_iterInducedNbh _ _ _ _ (Finset.mem_singleton_self u)
  have hvQ : v ∈ Q := symmDiffCompsOf_closed hQc huQ huv
  have h2 : 2 ≤ Q.card := by
    have hsub : ({u, v} : Finset V) ⊆ Q := by simp [Finset.insert_subset_iff, huQ, hvQ]
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  exact ⟨Q, hQc, h2, huQ, hvQ⟩

private def matchPartner (A : Finset (Sym2 V)) (v : V) : Option V :=
  if h : (Finset.univ.filter fun w => s(v, w) ∈ A).Nonempty then
    some ((Finset.univ.filter fun w => s(v, w) ∈ A).min' h)
  else
    none

private theorem matchPartner_isSome_iff (A : Finset (Sym2 V)) (v : V) :
    (matchPartner A v).isSome = true ↔ ∃ w, s(v, w) ∈ A := by
  unfold matchPartner
  split_ifs with h
  · obtain ⟨w, hw⟩ := h
    exact iff_of_true rfl ⟨w, (Finset.mem_filter.mp hw).2⟩
  · exact iff_of_false (by simp) fun ⟨w, hw⟩ =>
      h ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

private theorem matchPartner_eq_some_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset (Sym2 V)} (hA : IsEdgeMatching G A) {v w : V} :
    matchPartner A v = some w ↔ s(v, w) ∈ A := by
  unfold matchPartner
  split_ifs with h
  · constructor
    · intro heq
      have hm := Finset.min'_mem _ h
      rw [Option.some.inj heq] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro hmem
      have hm := Finset.min'_mem _ h
      exact congrArg some (edgeMatching_eq_of_mk_mem hA (Finset.mem_filter.mp hm).2 hmem)
  · exact ⟨fun h' => False.elim h', fun hmem =>
      (h ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩⟩).elim⟩

private def altNext (I F : Finset (Sym2 V)) (useI : Bool) (v : V) : Option V :=
  if useI then matchPartner (I \ F) v else matchPartner (F \ I) v

private theorem altNext_eq_some_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {useI : Bool} {v w : V} :
    altNext I F useI v = some w ↔
      if useI then s(v, w) ∈ I \ F else s(v, w) ∈ F \ I := by
  cases useI
  · simpa [altNext] using matchPartner_eq_some_iff (edgeMatching_subset hF Finset.sdiff_subset)
  · simpa [altNext] using matchPartner_eq_some_iff (edgeMatching_subset hI Finset.sdiff_subset)

private theorem altNext_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {useI : Bool} {v w : V} (h : altNext I F useI v = some w) :
    altNext I F useI w = some v := by
  rw [altNext_eq_some_iff hI hF] at h ⊢
  rwa [Sym2.eq_swap]

private theorem altNext_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {useI : Bool} {v w : V} (h : altNext I F useI v = some w) : v ≠ w := by
  rw [altNext_eq_some_iff hI hF] at h
  cases useI
  · exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp
      (hF.1 (Finset.mem_sdiff.mp (by simpa using h)).1))
  · exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp
      (hI.1 (Finset.mem_sdiff.mp (by simpa using h)).1))

private theorem altNext_ne_opp {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {useI : Bool} {v w₁ w₂ : V}
    (h1 : altNext I F useI v = some w₁) (h2 : altNext I F (!useI) v = some w₂) : w₁ ≠ w₂ := by
  rintro rfl
  rw [altNext_eq_some_iff hI hF] at h1 h2
  cases useI <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_sdiff] at h1 h2 <;> exact h1.2 h2.1

private theorem adj_iff_altNext {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F) {u w : V} :
    (symmDiffGraph I F).Adj u w ↔
      altNext I F true u = some w ∨ altNext I F false u = some w := by
  rw [altNext_eq_some_iff hI hF, altNext_eq_some_iff hI hF]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff, symmDiffGraph,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_symmDiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hI.1 h1))
  · exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hF.1 h2))

private theorem eq_of_adj_of_altNext {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {c : Bool} {u w : V} {x y : Option V}
    (h1 : altNext I F c u = x) (h2 : altNext I F (!c) u = y)
    (hadj : (symmDiffGraph I F).Adj u w) : x = some w ∨ y = some w := by
  rw [adj_iff_altNext hI hF] at hadj
  cases c <;> simp only [Bool.not_false, Bool.not_true] at h1 h2 <;>
    rcases hadj with h | h <;> simp [← h1, ← h2, h]

private def traceAlt (I F : Finset (Sym2 V)) (stop : Option V) : ℕ → Bool → V → List V
  | 0, _, v => [v]
  | n + 1, useI, v =>
    match altNext I F useI v with
    | none => [v]
    | some w => if stop = some w then [v] else v :: traceAlt I F stop n (!useI) w

private theorem traceAlt_ne_nil (I F : Finset (Sym2 V)) (stop : Option V) (n : ℕ)
    (useI : Bool) (v : V) : traceAlt I F stop n useI v ≠ [] := by
  cases n with
  | zero => simp [traceAlt]
  | succ n =>
    simp only [traceAlt]
    split
    · simp
    · split_ifs <;> simp

private theorem traceAlt_head (I F : Finset (Sym2 V)) (stop : Option V) (n : ℕ)
    (useI : Bool) (v : V) :
    (traceAlt I F stop n useI v).head (traceAlt_ne_nil I F stop n useI v) = v := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases h : altNext I F useI v with _ | w
    · simp [traceAlt, h]
    · by_cases hs : stop = some w <;> simp [traceAlt, h, hs]

private def IsAltNextList (I F : Finset (Sym2 V)) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | b, u :: v :: rest => altNext I F b u = some v ∧ IsAltNextList I F (!b) (v :: rest)

private theorem isAltVertexList_of_isAltNextList {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F) :
    ∀ {b : Bool} {vs : List V}, IsAltNextList I F b vs → IsAltVertexList I F b vs
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | true, _ :: _ :: _, ⟨huv, htail⟩ =>
      ⟨by simpa [altNext_eq_some_iff hI hF] using huv,
        isAltVertexList_of_isAltNextList hI hF htail⟩
  | false, _ :: _ :: _, ⟨huv, htail⟩ =>
      ⟨by simpa [altNext_eq_some_iff hI hF] using huv,
        isAltVertexList_of_isAltNextList hI hF htail⟩

private theorem isAltNextList_traceAlt (I F : Finset (Sym2 V)) (stop : Option V) :
    ∀ (n : ℕ) (useI : Bool) (v : V), IsAltNextList I F useI (traceAlt I F stop n useI v)
  | 0, _, _ => trivial
  | n + 1, useI, v => by
    simp only [traceAlt]
    cases h : altNext I F useI v with
    | none => trivial
    | some w =>
      dsimp only
      split_ifs
      · trivial
      · have ih := isAltNextList_traceAlt I F stop n (!useI) w
        have hne := traceAlt_ne_nil I F stop n (!useI) w
        have hhd := traceAlt_head I F stop n (!useI) w
        cases htr : traceAlt I F stop n (!useI) w with
        | nil => exact (hne htr).elim
        | cons u rest =>
          have hhd' : u = w := by simpa [htr] using hhd
          rw [htr] at ih
          subst hhd'
          exact ⟨h, ih⟩

private theorem isAltNextList_getElem {I F : Finset (Sym2 V)} :
    ∀ {b : Bool} {vs : List V} (_ : IsAltNextList I F b vs) {i : ℕ} (hi : i + 1 < vs.length),
      altNext I F (if i % 2 = 0 then b else !b) vs[i] = some vs[i + 1]
  | _, [], _, _, hi => by simp at hi
  | _, [_], _, _, hi => by simp at hi
  | _, _ :: _ :: _, ⟨huv, _⟩, 0, _ => by simpa using huv
  | b, _ :: _ :: _, ⟨_, htail⟩, i + 1, hi => by
    have ih := isAltNextList_getElem htail (i := i) (by simpa using hi)
    have hpar : (if (i + 1) % 2 = 0 then b else !b) = (if i % 2 = 0 then !b else !!b) := by
      cases b <;> by_cases h : i % 2 = 0 <;> simp [h] <;> omega
    simpa [hpar] using ih

private theorem isAltNextList_prev {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} (halt : IsAltNextList I F b vs) {i : ℕ} (h0 : 0 < i)
    (hi : i < vs.length) :
    altNext I F (!(if i % 2 = 0 then b else !b)) vs[i] = some vs[i - 1] := by
  have hs := altNext_symm hI hF (isAltNextList_getElem halt (i := i - 1) (by omega))
  have hcol : (if (i - 1) % 2 = 0 then b else !b) = !(if i % 2 = 0 then b else !b) := by
    cases b <;> by_cases hp : i % 2 = 0 <;> simp [hp] <;> omega
  simpa [hcol, show i - 1 + 1 = i by omega] using hs

private theorem altList_first_repeat_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} (halt : IsAltNextList I F b vs) {j : ℕ} (hj : j < vs.length)
    (hprev : ∀ (i₁ i₂ : ℕ) (_ : i₁ < i₂) (_ : i₂ < j), vs[i₁]'(by omega) ≠ vs[i₂]'(by omega))
    {i : ℕ} (hij : i < j) (heq : vs[i]'(by omega) = vs[j]'hj) :
    i = 0 ∧ (j - 1) % 2 = 1 := by
  have hstep (k : ℕ) (hk : k + 1 < vs.length) := isAltNextList_getElem halt hk
  have hne1 : i + 1 ≠ j := fun h => by
    subst h
    exact altNext_ne hI hF (hstep i hj) heq
  have hne2 : i + 2 ≠ j := fun h => by
    subst h
    exact altNext_ne_opp hI hF (hstep (i + 1) hj)
      (isAltNextList_prev hI hF halt (i := i + 1) (by omega) (by omega)) heq.symm
  have harr : altNext I F (if (j - 1) % 2 = 0 then b else !b) (vs[i]'(by omega)) =
      some (vs[j - 1]'(by omega)) := by
    have h0 := altNext_symm hI hF (hstep (j - 1) (by omega))
    have hidx : vs[j - 1 + 1]'(by omega) = vs[i]'(by omega) := by
      rw [heq]
      congr 1
      omega
    rwa [hidx] at h0
  by_cases hsame : (j - 1) % 2 = i % 2
  · exfalso
    have hcol : (if (j - 1) % 2 = 0 then b else !b) = (if i % 2 = 0 then b else !b) := by
      simp [hsame]
    rw [hcol] at harr
    exact hprev (i + 1) (j - 1) (by omega) (by omega)
      (Option.some.inj ((hstep i (by omega)).symm.trans harr))
  · by_cases hi0 : i = 0
    · exact ⟨hi0, by omega⟩
    · exfalso
      have hbwd := isAltNextList_prev hI hF halt (i := i) (by omega) (by omega)
      have hcol : (if (j - 1) % 2 = 0 then b else !b) = !(if i % 2 = 0 then b else !b) := by
        cases b <;> by_cases hp : i % 2 = 0 <;> simp [hp] <;> omega
      rw [hcol] at harr
      exact hprev (i - 1) (j - 1) (by omega) (by omega) (Option.some.inj (hbwd.symm.trans harr))

private theorem altList_nodup_of_no_odd_return {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} (halt : IsAltNextList I F b vs)
    (hret : ∀ j (hj : j < vs.length), 0 < j → (j - 1) % 2 = 1 →
      vs[j]'hj ≠ vs[0]'(by omega)) : vs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  by_contra hnot
  have hex : ∃ (j : ℕ) (hj : j < vs.length), ∃ (i : ℕ) (_ : i < j),
      vs[i]'(by omega) = vs[j]'hj := by
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne (fun h : i = j => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨j, hj, i, hlt, heq⟩
    · exact ⟨i, hi, j, hgt, heq.symm⟩
  let j := Nat.find hex
  obtain ⟨hj_lt, i, hij, heq⟩ := Nat.find_spec hex
  have hprev : ∀ (i₁ i₂ : ℕ) (_ : i₁ < i₂) (_ : i₂ < j),
      vs[i₁]'(by omega) ≠ vs[i₂]'(by omega) :=
    fun i₁ i₂ h12 h2j h => Nat.find_min hex h2j ⟨by omega, i₁, h12, h⟩
  obtain ⟨hi0, hodd⟩ := altList_first_repeat_zero hI hF halt hj_lt hprev hij heq
  subst hi0
  exact hret j hj_lt hij hodd heq.symm

private theorem traceAlt_notMem_stop (I F : Finset (Sym2 V)) (s : V) :
    ∀ (n : ℕ) (useI : Bool) (v : V), v ≠ s → s ∉ traceAlt I F (some s) n useI v
  | 0, _, _, hvs => by simp [traceAlt, Ne.symm hvs]
  | n + 1, useI, v, hvs => by
    simp only [traceAlt]
    cases altNext I F useI v with
    | none => simp [Ne.symm hvs]
    | some w =>
      dsimp only
      by_cases hws : some s = some w
      · simp [hws, Ne.symm hvs]
      · simp only [hws, ite_false, List.mem_cons, not_or]
        exact ⟨Ne.symm hvs, traceAlt_notMem_stop I F s n (!useI) w
          fun h => hws (congrArg some h.symm)⟩

private theorem traceAlt_nodup_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    (n : ℕ) (v₀ : V) : (traceAlt I F (some v₀) n true v₀).Nodup := by
  refine altList_nodup_of_no_odd_return hI hF (isAltNextList_traceAlt I F (some v₀) n true v₀) ?_
  intro j hj hjpos _ heq
  cases n with
  | zero =>
    simp [traceAlt] at hj
    omega
  | succ n =>
    simp only [traceAlt] at hj heq
    cases h : altNext I F true v₀ with
    | none =>
      simp [h] at hj
      omega
    | some w =>
      have hne : some v₀ ≠ some w := fun h' => altNext_ne hI hF h (Option.some.inj h')
      simp only [h, hne, ite_false] at hj heq
      cases j with
      | zero => omega
      | succ k =>
        exact traceAlt_notMem_stop I F v₀ n false w (altNext_ne hI hF h).symm
          (List.mem_iff_getElem.mpr ⟨k, by simpa using hj, by simpa using heq⟩)

private theorem traceAlt_nodup_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {v₀ : V} (hdeg1 : altNext I F (!b) v₀ = none) (n : ℕ) :
    (traceAlt I F none n b v₀).Nodup := by
  have halt := isAltNextList_traceAlt I F none n b v₀
  refine altList_nodup_of_no_odd_return hI hF halt fun j hj hjpos hodd heq => ?_
  have h0 : (traceAlt I F none n b v₀)[0]'(by omega) = v₀ := by
    simpa [List.head_eq_getElem_zero] using traceAlt_head I F none n b v₀
  have hstep := altNext_symm hI hF (isAltNextList_getElem halt (i := j - 1) (by omega))
  have hidx : (traceAlt I F none n b v₀)[j - 1 + 1]'(by omega) =
      (traceAlt I F none n b v₀)[j]'hj := by
    congr 1
    omega
  rw [hidx, heq, h0, ite_eq_right (by omega : (j - 1) % 2 ≠ 0), hdeg1] at hstep
  cases hstep

private theorem traceAlt_last_stop (I F : Finset (Sym2 V)) (stop : Option V) :
    ∀ (n : ℕ) (useI : Bool) (v : V), (traceAlt I F stop n useI v).length ≤ n →
      let vs := traceAlt I F stop n useI v
      let lastCol := if (vs.length - 1) % 2 = 0 then useI else !useI
      altNext I F lastCol (vs.getLast (traceAlt_ne_nil I F stop n useI v)) = none ∨
      altNext I F lastCol (vs.getLast (traceAlt_ne_nil I F stop n useI v)) = stop
  | 0, _, _, hlen => by simp [traceAlt] at hlen
  | n + 1, useI, v, hlen => by
    rcases h : altNext I F useI v with _ | w
    · have htr : traceAlt I F stop (n + 1) useI v = [v] := by simp [traceAlt, h]
      simp [htr, h]
    · by_cases hsw : stop = some w
      · have htr : traceAlt I F stop (n + 1) useI v = [v] := by simp [traceAlt, h, hsw]
        simp only [htr, List.length_singleton, Nat.sub_self, Nat.zero_mod, ↓reduceIte,
          List.getLast_singleton]
        exact Or.inr (h.trans hsw.symm)
      · have htr : traceAlt I F stop (n + 1) useI v = v :: traceAlt I F stop n (!useI) w := by
          simp [traceAlt, h, hsw]
        have hlen' : (traceAlt I F stop n (!useI) w).length ≤ n := by
          rw [htr] at hlen
          simpa using hlen
        have ih := traceAlt_last_stop I F stop n (!useI) w hlen'
        have hne := traceAlt_ne_nil I F stop n (!useI) w
        have hpos : 0 < (traceAlt I F stop n (!useI) w).length := List.length_pos_of_ne_nil hne
        set m := (traceAlt I F stop n (!useI) w).length
        have hcol : (if m % 2 = 0 then useI else !useI) =
            (if (m - 1) % 2 = 0 then !useI else !!useI) := by
          cases useI <;> by_cases hp : (m - 1) % 2 = 0 <;> simp [hp] <;> omega
        simp only [htr, List.length_cons, Nat.add_sub_cancel, List.getLast_cons hne]
        change altNext I F (if m % 2 = 0 then useI else !useI) _ = none ∨
          altNext I F (if m % 2 = 0 then useI else !useI) _ = stop
        rw [hcol]
        exact ih

omit [LinearOrder V] in
/-- Vertices of a component `Q` having degree 1 in `symmDiffGraph I F` (incident to an edge in
`I \ F` or an edge in `F \ I`, but not both). -/
def symmDiffCompEndpoints (I F : Finset (Sym2 V)) (Q : Finset V) : Finset V :=
  Q.filter fun v => decide (∃ w, s(v, w) ∈ I \ F) ≠ decide (∃ w, s(v, w) ∈ F \ I)

omit [LinearOrder V] in
/-- Unfolding equation for `symmDiffCompEndpoints`. -/
theorem symmDiffCompEndpoints_eq (I F : Finset (Sym2 V)) (Q : Finset V) :
    symmDiffCompEndpoints I F Q =
      Q.filter fun v => decide (∃ w, s(v, w) ∈ I \ F) ≠ decide (∃ w, s(v, w) ∈ F \ I) := by
  rfl

omit [LinearOrder V] in
/-- Membership characterization of `symmDiffCompEndpoints`. -/
@[simp, scoped grind =]
theorem mem_symmDiffCompEndpoints {I F : Finset (Sym2 V)} {Q : Finset V} {v : V} :
    v ∈ symmDiffCompEndpoints I F Q ↔
      v ∈ Q ∧ ¬((∃ w, s(v, w) ∈ I \ F) ↔ ∃ w, s(v, w) ∈ F \ I) := by
  rw [symmDiffCompEndpoints_eq]
  simp only [Finset.mem_filter, ne_eq, decide_eq_decide]

private theorem traceAlt_mem_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F)) (stop : Option V) :
    ∀ (n : ℕ) (useI : Bool) (v : V), v ∈ Q → ∀ u ∈ traceAlt I F stop n useI v, u ∈ Q
  | 0, _, _, hv, u, hu => by
    simp only [traceAlt, List.mem_singleton] at hu
    exact hu ▸ hv
  | n + 1, useI, v, hv, u, hu => by
    simp only [traceAlt] at hu
    cases h : altNext I F useI v with
    | none =>
      simp only [h, List.mem_singleton] at hu
      exact hu ▸ hv
    | some w =>
      simp only [h] at hu
      split_ifs at hu
      · simp only [List.mem_singleton] at hu
        exact hu ▸ hv
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv
        · let _ := decEdgeGraph (symmDiff I F)
          have hcl := (mem_inducedCompFinsets_props (symmDiffGraph I F) Finset.univ hQ).closed
          have hadj : (symmDiffGraph I F).Adj v w := (adj_iff_altNext hI hF).mpr
            (match useI, h with | false, h => Or.inr h | true, h => Or.inl h)
          exact traceAlt_mem_comp hI hF hQ stop n (!useI) w (hcl v hv w (Finset.mem_univ w) hadj)
            u hu'

private theorem altList_toFinset_eq_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F)) {b : Bool} {vs : List V}
    (hne : vs ≠ []) (halt : IsAltNextList I F b vs) (hsub : ∀ u ∈ vs, u ∈ Q)
    (hhead_closed : ∀ w, (symmDiffGraph I F).Adj (vs.head hne) w → w ∈ vs)
    (hlast_closed : ∀ w, (symmDiffGraph I F).Adj (vs.getLast hne) w → w ∈ vs) :
    vs.toFinset = Q := by
  let _ := decEdgeGraph (symmDiff I F)
  have hQprops := mem_inducedCompFinsets_props (symmDiffGraph I F) Finset.univ hQ
  have hclosed : ∀ u ∈ vs, ∀ w, (symmDiffGraph I F).Adj u w → w ∈ vs := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hi0 : i = 0
    · subst hi0
      exact hhead_closed w (by simpa [List.head_eq_getElem_zero] using hadj)
    · by_cases hil : i + 1 = vs.length
      · exact hlast_closed w (by
          rwa [show vs[i]'hi = vs.getLast hne by
            simp [List.getLast_eq_getElem, show vs.length - 1 = i by omega]] at hadj)
      · rcases eq_of_adj_of_altNext hI hF (isAltNextList_getElem halt (by omega))
            (isAltNextList_prev hI hF halt (by omega) hi) hadj with h | h
        · rw [← Option.some.inj h]
          exact List.getElem_mem (by omega)
        · rw [← Option.some.inj h]
          exact List.getElem_mem (by omega)
  ext u
  simp only [List.mem_toFinset]
  refine ⟨hsub u, fun huQ => ?_⟩
  obtain ⟨p⟩ := hQprops.connected ⟨vs.head hne, hsub _ (List.head_mem hne)⟩ ⟨u, huQ⟩
  have hwalk : ∀ {a b : (Q : Set V)}, ((symmDiffGraph I F).induce (Q : Set V)).Walk a b →
      a.val ∈ vs → b.val ∈ vs := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      intro ha
      exact ih (hclosed _ ha _ hadj)
  exact hwalk p (List.head_mem hne)

/-- Canonical ordered vertex sequence of a nontrivial component `Q` of `I ∆ F`: traces open paths
from `min(symmDiffCompEndpoints I F Q)` and even cycles from `min(Q)` starting with its `I \ F`
edge. -/
def symmDiffCompVertices (I F : Finset (Sym2 V)) (Q : Finset V) : List V :=
  if hE : (symmDiffCompEndpoints I F Q).Nonempty then
    let v₀ := (symmDiffCompEndpoints I F Q).min' hE
    traceAlt I F none (Fintype.card V) (matchPartner (I \ F) v₀).isSome v₀
  else if hQ : Q.Nonempty then
    traceAlt I F (some (Q.min' hQ)) (Fintype.card V) true (Q.min' hQ)
  else
    []

private theorem openPath_spec_internal {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : (symmDiffCompEndpoints I F Q).Nonempty) :
    let v₀ := (symmDiffCompEndpoints I F Q).min' hE
    let b₀ := (matchPartner (I \ F) v₀).isSome
    let vs := symmDiffCompVertices I F Q
    vs.Nodup ∧ 2 ≤ vs.length ∧ IsAltNextList I F b₀ vs ∧ vs.toFinset = Q ∧
    ∃ hne : vs ≠ [], vs.head hne = v₀ ∧ v₀ < vs.getLast hne ∧
      altNext I F (!b₀) v₀ = none ∧
      altNext I F (if (vs.length - 1) % 2 = 0 then b₀ else !b₀) (vs.getLast hne) = none := by
  set v₀ := (symmDiffCompEndpoints I F Q).min' hE
  set b₀ := (matchPartner (I \ F) v₀).isSome
  have hvs_eq : symmDiffCompVertices I F Q = traceAlt I F none (Fintype.card V) b₀ v₀ := by
    rw [symmDiffCompVertices, dite_eq_left hE]
  dsimp only
  rw [hvs_eq]
  set vs := traceAlt I F none (Fintype.card V) b₀ v₀
  have hv₀E : v₀ ∈ symmDiffCompEndpoints I F Q := Finset.min'_mem _ hE
  have hv₀_deg : (matchPartner (I \ F) v₀).isSome ≠ (matchPartner (F \ I) v₀).isSome := by
    intro heq
    exact (mem_symmDiffCompEndpoints.mp hv₀E).2 <| by
      rw [← matchPartner_isSome_iff, ← matchPartner_isSome_iff, heq]
  have hnot_opp : altNext I F (!b₀) v₀ = none := by
    cases h1 : matchPartner (I \ F) v₀ <;> cases h2 : matchPartner (F \ I) v₀ <;>
      simp_all [b₀, altNext]
  have hhas_b0 : (altNext I F b₀ v₀).isSome = true := by
    cases h1 : matchPartner (I \ F) v₀ <;> cases h2 : matchPartner (F \ I) v₀ <;>
      simp_all [b₀, altNext]
  have hnodup : vs.Nodup := traceAlt_nodup_path hI hF hnot_opp (Fintype.card V)
  have hne : vs ≠ [] := traceAlt_ne_nil I F none (Fintype.card V) b₀ v₀
  have hhd : vs.head hne = v₀ := traceAlt_head I F none (Fintype.card V) b₀ v₀
  have halt : IsAltNextList I F b₀ vs := isAltNextList_traceAlt I F none (Fintype.card V) b₀ v₀
  have hstop : altNext I F (if (vs.length - 1) % 2 = 0 then b₀ else !b₀) (vs.getLast hne) = none :=
    (traceAlt_last_stop I F none (Fintype.card V) b₀ v₀
      (List.toFinset_card_of_nodup hnodup ▸ Finset.card_le_univ _)).elim id id
  have h2 : 2 ≤ vs.length := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hhas_b0
    rw [show vs = v₀ :: traceAlt I F none m (!b₀) w by simp [vs, hm, traceAlt, hw],
      List.length_cons]
    exact Nat.succ_le_succ (List.length_pos_of_ne_nil (traceAlt_ne_nil I F none m (!b₀) w))
  have hstep0 : altNext I F b₀ (vs.head hne) = some (vs[1]'(by omega)) := by
    simpa [List.head_eq_getElem_zero] using isAltNextList_getElem halt (i := 0) (by omega)
  have hlast_prev := isAltNextList_prev hI hF halt (i := vs.length - 1) (by omega) (by omega)
  rw [← List.getLast_eq_getElem hne] at hlast_prev
  have htoFin : vs.toFinset = Q := altList_toFinset_eq_comp hI hF hQ hne halt
    (traceAlt_mem_comp hI hF hQ none _ _ _ (mem_symmDiffCompEndpoints.mp hv₀E).1)
    (fun w hadj => (eq_of_adj_of_altNext hI hF hstep0 (hhd.symm ▸ hnot_opp) hadj).elim
      (fun h => Option.some.inj h ▸ List.getElem_mem (by omega)) (fun h => by cases h))
    (fun w hadj => (eq_of_adj_of_altNext hI hF hstop hlast_prev hadj).elim
      (fun h => by cases h) (fun h => Option.some.inj h ▸ List.getElem_mem (by omega)))
  have hlast_memE : vs.getLast hne ∈ symmDiffCompEndpoints I F Q := by
    refine mem_symmDiffCompEndpoints.mpr ⟨htoFin ▸ List.mem_toFinset.mpr (List.getLast_mem hne), ?_⟩
    rw [← matchPartner_isSome_iff, ← matchPartner_isSome_iff]
    cases hc : (if (vs.length - 1) % 2 = 0 then b₀ else !b₀) <;>
      simp only [hc, Bool.not_false, Bool.not_true, altNext, Bool.false_eq_true,
        ↓reduceIte] at hstop hlast_prev <;> simp [hstop, hlast_prev]
  have hlt : v₀ < vs.getLast hne := lt_of_le_of_ne (Finset.min'_le _ _ hlast_memE) fun h => by
    have heq : vs[0]'(by omega) = vs[vs.length - 1]'(by omega) := by
      simpa [← hhd, List.head_eq_getElem_zero, List.getLast_eq_getElem hne] using h
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨vs.length - 1, by omega⟩) heq
    simp only [Fin.mk.injEq] at hinj
    omega
  exact ⟨hnodup, h2, halt, htoFin, ⟨hne, hhd, hlt, hnot_opp, hstop⟩⟩

/-- Structural characterization of `symmDiffCompVertices I F Q` on an open-path component `Q`. -/
theorem symmDiffCompVertices_openPath_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : (symmDiffCompEndpoints I F Q).Nonempty) :
    let vs := symmDiffCompVertices I F Q
    vs.Nodup ∧ 2 ≤ vs.length ∧ vs.toFinset = Q ∧
    ∃ hne : vs ≠ [], vs.head hne = (symmDiffCompEndpoints I F Q).min' hE ∧
      vs.head hne < vs.getLast hne ∧
      ∃ v₀ v₁ rest, vs = v₀ :: v₁ :: rest ∧
        IsAltVertexList I F (decide (s(v₀, v₁) ∈ I)) vs := by
  obtain ⟨hnd, h2, halt, htoFin, hne, hhd, hlt, _, _⟩ := openPath_spec_internal hI hF hQ hE
  set vs := symmDiffCompVertices I F Q
  obtain ⟨v₀, tl, hvs1⟩ := List.exists_cons_of_ne_nil hne
  have htl : tl ≠ [] := fun h => by
    simp [hvs1, h] at h2
  obtain ⟨v₁, rest, hvs2⟩ := List.exists_cons_of_ne_nil htl
  have hvs : vs = v₀ :: v₁ :: rest := by rw [hvs1, hvs2]
  have hv_alt : IsAltVertexList I F
      (matchPartner (I \ F) ((symmDiffCompEndpoints I F Q).min' hE)).isSome
      (v₀ :: v₁ :: rest) :=
    isAltVertexList_of_isAltNextList hI hF (hvs ▸ halt)
  have hdec : decide (s(v₀, v₁) ∈ I) =
      (matchPartner (I \ F) ((symmDiffCompEndpoints I F Q).min' hE)).isSome := by
    cases hb : (matchPartner (I \ F) ((symmDiffCompEndpoints I F Q).min' hE)).isSome
    · rw [hb] at hv_alt
      simp [(Finset.mem_sdiff.mp hv_alt.1).2]
    · rw [hb] at hv_alt
      simp [(Finset.mem_sdiff.mp hv_alt.1).1]
  refine ⟨hnd, h2, htoFin, hne, hhd, hhd ▸ hlt, v₀, v₁, rest, hvs, ?_⟩
  rw [hdec, hvs]
  exact hv_alt

omit [LinearOrder V] in
/-- In a nontrivial component `Q` of `I ∆ F` with no degree-1 endpoints, every vertex of `Q` is
incident to both an edge in `I \ F` and an edge in `F \ I`. -/
theorem exists_alt_edges_of_no_endpoints {I F : Finset (Sym2 V)}
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅) (hcard : 2 ≤ Q.card) {v : V} (hv : v ∈ Q) :
    (∃ w, s(v, w) ∈ I \ F) ∧ (∃ w, s(v, w) ∈ F \ I) := by
  have hiff : (∃ w, s(v, w) ∈ I \ F) ↔ (∃ w, s(v, w) ∈ F \ I) := by
    by_contra hne
    exact Finset.notMem_empty v (hE ▸ mem_symmDiffCompEndpoints.mpr ⟨hv, hne⟩)
  obtain ⟨w, hwQ, hvw⟩ := Finset.exists_mem_ne (show 1 < Q.card by omega) v
  obtain ⟨u, hadj⟩ := (symmDiffCompsOf_connected hQ hv hwQ).nonempty_neighborSet_left
    (fun h => hvw (congrArg Subtype.val h).symm)
  have hsd : s(v, u.val) ∈ symmDiff I F := by
    simpa [symmDiffGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_symmDiff, Set.mem_symmDiff]
      using hadj.1
  rcases Finset.mem_symmDiff.mp hsd with h | h
  · exact ⟨⟨u.val, Finset.mem_sdiff.mpr h⟩, hiff.mp ⟨u.val, Finset.mem_sdiff.mpr h⟩⟩
  · exact ⟨hiff.mpr ⟨u.val, Finset.mem_sdiff.mpr h⟩, ⟨u.val, Finset.mem_sdiff.mpr h⟩⟩

private theorem cycle_ret_even {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {v₀ : V} {vs : List V} (hnd : vs.Nodup) (hne : vs ≠ []) (hhd : vs.head hne = v₀)
    (h2 : 2 ≤ vs.length) (halt : IsAltNextList I F true vs)
    (hret0 : altNext I F (if (vs.length - 1) % 2 = 0 then true else false)
      (vs.getLast hne) = some v₀) :
    4 ≤ vs.length ∧ Even vs.length ∧ altNext I F false (vs.getLast hne) = some v₀ := by
  have hstep0 : altNext I F true v₀ = some (vs[1]'(by omega)) := by
    simpa [← hhd, List.head_eq_getElem_zero] using isAltNextList_getElem halt (i := 0) (by omega)
  have hodd : (vs.length - 1) % 2 = 1 := by
    by_contra hne1
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨1, by omega⟩) (a₂ := ⟨vs.length - 1, by omega⟩) (by
        dsimp only
        rw [← List.getLast_eq_getElem hne]
        exact Option.some.inj (hstep0.symm.trans (altNext_symm hI hF
          (by simpa [show (vs.length - 1) % 2 = 0 by omega] using hret0))))
    simp only [Fin.mk.injEq] at hinj
    omega
  have hret : altNext I F false (vs.getLast hne) = some v₀ := by
    simpa [show (vs.length - 1) % 2 ≠ 0 by omega] using hret0
  refine ⟨?_, Nat.even_iff.mpr (by omega), hret⟩
  by_contra hlt4
  exact altNext_ne_opp hI hF hstep0 (altNext_symm hI hF ((show vs.getLast hne = vs[1]'(by omega) by
    simp [List.getLast_eq_getElem hne, show vs.length = 2 by omega]) ▸ hret)) rfl

private theorem cycle_spec_internal {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅) (hcard : 2 ≤ Q.card) :
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let v₀ := Q.min' hQne
    let vs := symmDiffCompVertices I F Q
    vs.Nodup ∧ 4 ≤ vs.length ∧ Even vs.length ∧ IsAltNextList I F true vs ∧ vs.toFinset = Q ∧
    ∃ hne : vs ≠ [], vs.head hne = v₀ ∧ altNext I F false (vs.getLast hne) = some v₀ := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  set v₀ := Q.min' hQne
  dsimp only
  rw [show symmDiffCompVertices I F Q = traceAlt I F (some v₀) (Fintype.card V) true v₀ by
    rw [symmDiffCompVertices, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hE),
      dite_eq_left hQne]]
  set vs := traceAlt I F (some v₀) (Fintype.card V) true v₀
  have hnodup : vs.Nodup := traceAlt_nodup_cycle hI hF (Fintype.card V) v₀
  have hne : vs ≠ [] := traceAlt_ne_nil I F (some v₀) (Fintype.card V) true v₀
  have hhd : vs.head hne = v₀ := traceAlt_head I F (some v₀) (Fintype.card V) true v₀
  have halt : IsAltNextList I F true vs := isAltNextList_traceAlt _ _ _ _ _ _
  have hsub : ∀ u ∈ vs, u ∈ Q := traceAlt_mem_comp hI hF hQ _ _ _ _ (Finset.min'_mem Q hQne)
  have hret0 := (traceAlt_last_stop I F (some v₀) (Fintype.card V) true v₀
    (List.toFinset_card_of_nodup hnodup ▸ Finset.card_le_univ _)).resolve_left <| by
      have ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ :=
        exists_alt_edges_of_no_endpoints hQ hE hcard (hsub _ (List.getLast_mem hne))
      split_ifs
      · exact ((altNext_eq_some_iff hI hF (useI := true)).mpr hw1).trans_ne (Option.some_ne_none _)
      · exact ((altNext_eq_some_iff hI hF (useI := false)).mpr hw2).trans_ne (Option.some_ne_none _)
  have h2 : 2 ≤ vs.length := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'
    obtain ⟨w, hw⟩ :=
      (exists_alt_edges_of_no_endpoints hQ hE hcard (Finset.min'_mem Q hQne)).1
    have hw' : altNext I F true v₀ = some w := (altNext_eq_some_iff hI hF).mpr hw
    rw [show vs = v₀ :: traceAlt I F (some v₀) m false w by
      simp [vs, hm, traceAlt, hw', altNext_ne hI hF hw'], List.length_cons]
    exact Nat.succ_le_succ (List.length_pos_of_ne_nil (traceAlt_ne_nil _ _ _ _ _ _))
  have ⟨h4, hev, hret⟩ := cycle_ret_even hI hF hnodup hne hhd h2 halt hret0
  have hlast_prev : altNext I F true (vs.getLast hne) = some (vs[vs.length - 2]'(by omega)) := by
    simpa [← List.getLast_eq_getElem hne,
      show (vs.length - 1) % 2 ≠ 0 from Nat.even_iff.mp hev |> fun h => by omega,
      show vs.length - 1 - 1 = vs.length - 2 by omega] using
        isAltNextList_prev hI hF halt (i := vs.length - 1) (by omega) (by omega)
  exact ⟨hnodup, h4, hev, halt, altList_toFinset_eq_comp hI hF hQ hne halt hsub
    (fun w hadj => (eq_of_adj_of_altNext hI hF (c := true) (x := some (vs[1]'(by omega)))
      (by simpa [List.head_eq_getElem_zero] using isAltNextList_getElem halt (i := 0) (by omega))
      (hhd.symm ▸ altNext_symm hI hF hret) hadj).elim
      (fun h => Option.some.inj h ▸ List.getElem_mem (by omega))
      (fun h => Option.some.inj h ▸ List.getLast_mem hne))
    (fun w hadj => (eq_of_adj_of_altNext hI hF hret hlast_prev hadj).elim
      (fun h => Option.some.inj h ▸ hhd ▸ List.head_mem hne)
      (fun h => Option.some.inj h ▸ List.getElem_mem (by omega))), ⟨hne, hhd, hret⟩⟩

/-- Structural characterization of `symmDiffCompVertices I F Q` on an even-cycle component `Q`. -/
theorem symmDiffCompVertices_cycle_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅) (hcard : 2 ≤ Q.card) :
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let vs := symmDiffCompVertices I F Q
    vs.Nodup ∧ 4 ≤ vs.length ∧ Even vs.length ∧ IsAltVertexList I F true vs ∧ vs.toFinset = Q ∧
    ∃ hne : vs ≠ [], vs.head hne = Q.min' hQne ∧ s(vs.getLast hne, Q.min' hQne) ∈ F \ I := by
  obtain ⟨hnd, h4, hev, halt, htoFin, hne, hhd, hret⟩ := cycle_spec_internal hI hF hQ hE hcard
  refine ⟨hnd, h4, hev, isAltVertexList_of_isAltNextList hI hF halt, htoFin, hne, hhd, ?_⟩
  simpa [altNext_eq_some_iff hI hF] using hret

private theorem altNextList_edge_mem_symmDiff {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} (halt : IsAltNextList I F b vs) {i : ℕ} (hi : i + 1 < vs.length) :
    s(vs[i], vs[i + 1]) ∈ symmDiff I F := by
  have hstep := isAltNextList_getElem halt hi
  rw [altNext_eq_some_iff hI hF] at hstep
  cases hc : (if i % 2 = 0 then b else !b) <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at hstep
  · exact Finset.mem_symmDiff.mpr (Or.inr hstep)
  · exact Finset.mem_symmDiff.mpr (Or.inl hstep)

private theorem altNextList_internal_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} (halt : IsAltNextList I F b vs) {i : ℕ} (hi0 : 0 < i)
    (hil : i + 1 < vs.length) {w : V} (hadj : (symmDiffGraph I F).Adj (vs[i]'(by omega)) w) :
    ∃ (k : ℕ) (hk : k + 1 < vs.length), s(vs[i]'(by omega), w) = s(vs[k], vs[k + 1]) := by
  rcases eq_of_adj_of_altNext hI hF (isAltNextList_getElem halt hil)
      (isAltNextList_prev hI hF halt hi0 (by omega)) hadj with h | h
  · exact ⟨i, hil, by rw [Option.some.inj h]⟩
  · refine ⟨i - 1, by omega, ?_⟩
    have hidx : vs[i - 1 + 1]'(by omega) = vs[i]'(by omega) := by
      congr 1
      omega
    rw [hidx, Option.some.inj h, Sym2.eq_swap]

private theorem mem_edgesWithin_of_listEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {b : Bool} {vs : List V} {Q : Finset V} (halt : IsAltNextList I F b vs)
    (htoFin : vs.toFinset = Q) {u w : V} {i : ℕ} (hi : i + 1 < vs.length)
    (heq : s(u, w) = s(vs[i], vs[i + 1])) :
    s(u, w) ∈ symmDiff I F ∧ u ∈ Q ∧ w ∈ Q := by
  have hi' : i < vs.length := by omega
  have h1 : vs[i]'hi' ∈ Q := by
    rw [← htoFin]
    exact List.mem_toFinset.mpr (List.getElem_mem hi')
  have h2 : vs[i + 1]'hi ∈ Q := by
    rw [← htoFin]
    exact List.mem_toFinset.mpr (List.getElem_mem hi)
  have hsd := altNextList_edge_mem_symmDiff hI hF halt hi
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hsd, h1, h2⟩
  · exact ⟨by simpa [Sym2.eq_swap] using hsd, h2, h1⟩

/-- Edge set of an open-path component equals `listEdges (symmDiffCompVertices I F Q)`. -/
theorem edgesWithin_eq_listEdges_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : (symmDiffCompEndpoints I F Q).Nonempty) :
    edgesWithin (symmDiff I F) Q = listEdges (symmDiffCompVertices I F Q) := by
  obtain ⟨_, h2, halt, htoFin, hne, hhd, _, hnot0, hstop⟩ := openPath_spec_internal hI hF hQ hE
  set vs := symmDiffCompVertices I F Q
  set b₀ := (matchPartner (I \ F) ((symmDiffCompEndpoints I F Q).min' hE)).isSome
  ext e
  induction e using Sym2.ind with | _ u w =>
  simp only [edgesWithin, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    mem_listEdges_iff]
  refine ⟨?_, fun ⟨i, hi, heq⟩ => mem_edgesWithin_of_listEdges hI hF halt htoFin hi heq⟩
  rintro ⟨hsd, huQ, _⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (htoFin.symm ▸ huQ))
  have hadj : (symmDiffGraph I F).Adj vs[i] w := (adj_iff_altNext hI hF).mpr <| by
    rw [altNext_eq_some_iff hI hF, altNext_eq_some_iff hI hF]
    simpa [Finset.mem_sdiff] using Finset.mem_symmDiff.mp hsd
  by_cases hi0 : i = 0
  · subst hi0
    have hs : altNext I F b₀ vs[0] = some (vs[1]'(by omega)) := by
      simpa using isAltNextList_getElem halt (i := 0) (by omega)
    have h0 : vs[0]'hi = (symmDiffCompEndpoints I F Q).min' hE := by
      simpa [List.head_eq_getElem_zero] using hhd
    rcases eq_of_adj_of_altNext hI hF hs (show altNext I F (!b₀) vs[0] = none by rwa [h0]) hadj with
      h | h
    · exact ⟨0, by omega, by rw [Option.some.inj h]⟩
    · cases h
  · by_cases hil : i + 1 = vs.length
    · have hgl : vs[i]'hi = vs.getLast hne := by
        simp [List.getLast_eq_getElem hne, show vs.length - 1 = i by omega]
      have hst : altNext I F (if i % 2 = 0 then b₀ else !b₀) vs[i] = none := by
        rw [hgl, show i = vs.length - 1 by omega]
        exact hstop
      rcases eq_of_adj_of_altNext hI hF hst
          (isAltNextList_prev hI hF halt (by omega) hi) hadj with h | h
      · cases h
      · refine ⟨i - 1, by omega, ?_⟩
        have hidx : vs[i - 1 + 1]'(by omega) = vs[i]'hi := by
          congr 1
          omega
        rw [hidx, Option.some.inj h, Sym2.eq_swap]
    · exact altNextList_internal_edge hI hF halt (by omega) (by omega) hadj

/-- Edge set of an even-cycle component equals
`insert s(v₀, v₁) (listEdges (v₁ :: rest ++ [v₀]))`. -/
theorem edgesWithin_eq_listEdges_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅)
    {v₀ v₁ : V} {rest : List V} (hcv : symmDiffCompVertices I F Q = v₀ :: v₁ :: rest) :
    edgesWithin (symmDiff I F) Q = insert s(v₀, v₁) (listEdges (v₁ :: rest ++ [v₀])) := by
  have hQne := symmDiffCompsOf_nonempty hQ
  have htr : traceAlt I F (some (Q.min' hQne)) (Fintype.card V) true (Q.min' hQne) =
      v₀ :: v₁ :: rest := by simpa [symmDiffCompVertices, hE, hQne] using hcv
  have hsub := htr ▸ traceAlt_mem_comp hI hF hQ _ _ _ _ (Finset.min'_mem Q hQne)
  have hcard : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨v₀, hsub v₀ (.head _), v₁,
    hsub v₁ (.tail _ (.head _)), altNext_ne hI hF (htr ▸ isAltNextList_traceAlt _ _ _ _ _ _).1⟩
  obtain ⟨_, h4, hev, halt, htoFin, hne, hhd, hret⟩ := cycle_spec_internal hI hF hQ hE hcard
  set vs := symmDiffCompVertices I F Q
  have hv0_eq : Q.min' (Finset.card_pos.mp (by omega)) = v₀ := by simpa [vs, hcv] using hhd.symm
  have hrot : insert s(v₀, v₁) (listEdges (v₁ :: rest ++ [v₀])) =
      insert s(vs.getLast hne, v₀) (listEdges vs) := by
    rw [listEdges_append_singleton (v₁ :: rest) (List.cons_ne_nil _ _) v₀,
      show (v₁ :: rest).getLast (List.cons_ne_nil _ _) = vs.getLast hne by
        simp [vs, hcv, List.getLast_cons], Finset.insert_comm,
      show listEdges vs = insert s(v₀, v₁) (listEdges (v₁ :: rest)) by simp [vs, hcv, listEdges]]
  rw [hrot]
  ext e
  induction e using Sym2.ind with | _ u w =>
  simp only [edgesWithin, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    Finset.mem_insert, mem_listEdges_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hsd, huQ, _⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (htoFin.symm ▸ huQ))
    have hadj : (symmDiffGraph I F).Adj vs[i] w := (adj_iff_altNext hI hF).mpr <| by
      rw [altNext_eq_some_iff hI hF, altNext_eq_some_iff hI hF]
      simpa [Finset.mem_sdiff] using Finset.mem_symmDiff.mp hsd
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : vs[0]'hi = v₀ := by simp [vs, hcv]
      rcases eq_of_adj_of_altNext hI hF
          (by simpa using isAltNextList_getElem halt (i := 0) (by omega))
          (by simpa [h0, ← hv0_eq] using altNext_symm hI hF hret) hadj with h | h
      · exact Or.inr ⟨0, by omega, by rw [Option.some.inj h]⟩
      · exact Or.inl (by rw [h0, ← Option.some.inj h, Sym2.eq_swap])
    · by_cases hil : i + 1 = vs.length
      · have hgl : vs[i]'hi = vs.getLast hne := by
          simp [List.getLast_eq_getElem hne, show vs.length - 1 = i by omega]
        obtain ⟨k, hk⟩ := hev
        have hprev : altNext I F (!false) vs[i] = some (vs[i - 1]'(by omega)) := by
          simpa [show i % 2 ≠ 0 by omega] using isAltNextList_prev hI hF halt (i := i) (by omega) hi
        rcases eq_of_adj_of_altNext hI hF (show altNext I F false vs[i] = some v₀ by
            simpa [hgl, hv0_eq] using hret) hprev hadj with h | h
        · exact Or.inl (by rw [hgl, Option.some.inj h])
        · refine Or.inr ⟨i - 1, by omega, ?_⟩
          have hidx : vs[i - 1 + 1]'(by omega) = vs[i]'hi := by
            congr 1
            omega
          rw [hidx, Option.some.inj h, Sym2.eq_swap]
      · exact Or.inr (altNextList_internal_edge hI hF halt (by omega) (by omega) hadj)
  · rintro (heq | ⟨i, hi, heq⟩)
    · have hmemF : s(vs.getLast hne, v₀) ∈ F \ I := by
        simpa [altNext_eq_some_iff hI hF, hv0_eq] using hret
      have hlastQ : vs.getLast hne ∈ Q := htoFin ▸ List.mem_toFinset.mpr (List.getLast_mem hne)
      have hv0Q : v₀ ∈ Q := htoFin ▸ List.mem_toFinset.mpr (by simp [vs, hcv])
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hmemF)), hlastQ, hv0Q⟩
      · exact ⟨Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp
          (by simpa [Sym2.eq_swap] using hmemF))), hv0Q, hlastQ⟩
    · exact mem_edgesWithin_of_listEdges hI hF halt htoFin hi heq

end AlternatingDecomposition

end Cslib.Probability.MarkovChain
