/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Local
public import CslibFrontier.GameTheory.Congestion.PLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# A search reduction from local Max-Cut to congestion games

The gadget in the proof of Theorem 3.1 of [Roughgarden2013CS364A], Lecture 19, §3,
has a player for each vertex and two resources per edge, one for each side of the cut.
A player chooses the resources of its incident edges on the chosen side. At load one
the delay is zero, and at load two it is the edge weight. Thus the two resources of an
edge contribute its weight to the potential exactly when the edge does not cross.
A crossing edge has load one on each resource (not zero as printed on p. 7).

We keep one player per distinct endpoint, even for a loop-only vertex, but omit resources for
loops: they never cross and would add only a constant to the complement. Parallel occurrences
get separate pairs of resources. Resource indices and the player's coordinate range depend on
the lengths of the lists, not the magnitudes of the binary vertex labels. The backward map
reads the decoded strategies (including the default when an out-of-range count is clamped).

## Main definitions

* `Cslib.Complexity.MaxCut.toCongestion`: the explicit two-strategy congestion gadget.
* `Cslib.Complexity.MaxCut.congestionCut`: the cut word extracted from a profile word.

## Main results

* `Cslib.Complexity.MaxCut.localMaxCut_searchReducible_pureNash`: the polynomial-time search
  reduction, without a hardness claim.

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 19, §3][Roughgarden2013CS364A]
-/

public section

namespace Cslib.Complexity.MaxCut

open GameTheory Turing.MultiTapeTM ComputableInPolyTime

private def vertexLabels (E : List WeightedEdge) : List ℕ :=
  (endpoints E).dedup

private def nonloops (E : List WeightedEdge) : List WeightedEdge :=
  E.filter fun e => e.u != e.v

private def incidentResources (F : List WeightedEdge) (v offset : ℕ) : List ℕ :=
  (F.zipIdx.filter fun item => item.1.u == v || item.1.v == v).map fun item => offset + item.2

/-- The local Max-Cut congestion game. The two resource blocks are indexed by the nonloop
edge occurrences, in the same order, and use the same binary-weight cost tables. -/
def toCongestion (E : List WeightedEdge) : CongestionCode :=
  let F := nonloops E
  let tables := F.map fun e => [0, e.weight]
  ⟨(vertexLabels E).map fun v =>
      [incidentResources F v 0, incidentResources F v F.length],
    tables ++ tables⟩

private def profileSide (E : List WeightedEdge) (p : List ℕ) (v : ℕ) : Bool :=
  p.getD ((vertexLabels E).idxOf v) 0 != 0

/-- Read the side of each endpoint occurrence from the decoded profile, in the order expected
by `LocalMaxCut`. -/
def congestionCut (E : List WeightedEdge) (u : List Bool) : List Bool :=
  (endpoints E).map (profileSide E ((toCongestion E).decodeList u))

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool} {E F : γ → List WeightedEdge}

@[local fun_prop]
private theorem vertexLabels_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges) :
    ComputableInPolyTime (fun x => vertexLabels (E x)) enc (encList encNat) := by
  unfold vertexLabels
  exact dedup (endpoints_polyTime hE)

@[local fun_prop]
private theorem nonloops_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges) :
    ComputableInPolyTime (fun x => nonloops (E x)) enc encWeightedEdges := by
  unfold nonloops
  fun_prop

@[local fun_prop]
private theorem incidentResources_polyTime {v o : γ → ℕ}
    (hF : ComputableInPolyTime F enc encWeightedEdges)
    (hv : ComputableInPolyTime v enc encNat) (ho : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun x => incidentResources (F x) (v x) (o x)) enc (encList encUnary) := by
  unfold incidentResources
  have hz := (zipIdx encWeightedEdge).comp hF
  exact mapWithInput (filterWithInput hz (by fun_prop)) (by fun_prop)

@[local fun_prop]
private theorem toCongestion_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges) :
    ComputableInPolyTime (fun x => toCongestion (E x)) enc encCongestion := by
  polytime [toCongestion]

@[local fun_prop]
private theorem profileSide_polyTime {p : γ → List ℕ} {v : γ → ℕ}
    (hE : ComputableInPolyTime E enc encWeightedEdges)
    (hp : ComputableInPolyTime p enc (encList encUnary)) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => profileSide (E x) (p x) (v x)) enc encBool := by
  unfold profileSide
  have hget := listGetDWithInput hp (idxOfWithInput_beq (vertexLabels_polyTime hE) hv) 0
  fun_prop

private theorem congestionCut_polyTime :
    ComputableInPolyTime
      (fun p : List WeightedEdge × List Bool => congestionCut p.1 p.2)
      (encProd encWeightedEdges encBits) encBits := by
  unfold congestionCut
  apply mapToBitsWithInput (endpoints_polyTime (fst _ _))
  fun_prop

end PolyTime

private theorem players_eq (E : List WeightedEdge) :
    (toCongestion E).players = (vertexLabels E).length := by
  simp only [CongestionCode.players_def, toCongestion, List.length_map]

private theorem resources_eq (E : List WeightedEdge) :
    (toCongestion E).resources = (nonloops E).length + (nonloops E).length := by
  simp only [CongestionCode.resources_def, toCongestion, List.length_append, List.length_map]

private theorem mem_vertexLabels {E : List WeightedEdge} {v : ℕ} :
    v ∈ vertexLabels E ↔ v ∈ endpoints E :=
  List.mem_dedup

private def playerFor (E : List WeightedEdge) {v : ℕ} (hv : v ∈ endpoints E) :
    Fin (toCongestion E).players :=
  ⟨(vertexLabels E).idxOf v, by
    rw [players_eq]
    exact List.idxOf_lt_length_of_mem (mem_vertexLabels.2 hv)⟩

private def playerLabel (E : List WeightedEdge) (i : Fin (toCongestion E).players) : ℕ :=
  (vertexLabels E)[i.val]'(players_eq E ▸ i.isLt)

private theorem playerLabel_playerFor (E : List WeightedEdge) {v : ℕ} (hv : v ∈ endpoints E) :
    playerLabel E (playerFor E hv) = v :=
  List.getElem_idxOf _

private theorem playerLabel_injective (E : List WeightedEdge) :
    Function.Injective (playerLabel E) := by
  have hinv (i : Fin (toCongestion E).players) :
      (vertexLabels E).idxOf (playerLabel E i) = i.val :=
    (List.nodup_dedup (endpoints E)).idxOf_getElem _ _
  intro i j hij
  exact Fin.ext ((hinv i).symm.trans
    ((congrArg (fun v => (vertexLabels E).idxOf v) hij).trans (hinv j)))

private theorem strategies_player (E : List WeightedEdge) (i : Fin (toCongestion E).players) :
    (toCongestion E).strategies i =
      [incidentResources (nonloops E) (playerLabel E i) 0,
        incidentResources (nonloops E) (playerLabel E i) (nonloops E).length] := by
  rw [CongestionCode.strategies_def]
  change ((vertexLabels E).map _).getD i.val [] = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, ← players_eq] using i.isLt),
    List.getElem_map]
  rfl

private theorem numStrategies_eq_two (E : List WeightedEdge) (i : Fin (toCongestion E).players) :
    (toCongestion E).numStrategies i = 2 := by
  rw [CongestionCode.numStrategies_def, strategies_player]
  rfl

private def offset (F : List WeightedEdge) (b : Bool) : ℕ :=
  if b then F.length else 0

private theorem strategy_player (E : List WeightedEdge) (i : Fin (toCongestion E).players)
    (k : Fin ((toCongestion E).numStrategies i)) :
    (toCongestion E).strategy i k =
      incidentResources (nonloops E) (playerLabel E i) (offset (nonloops E) (k.val != 0)) := by
  have hk : k.val < 2 := lt_of_lt_of_eq k.isLt (numStrategies_eq_two E i)
  rw [CongestionCode.strategy_def, strategies_player]
  rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h <;> simp [h, offset]

private theorem mem_incidentResources (F : List WeightedEdge) (v : ℕ) (b d : Bool)
    {i : ℕ} (hi : i < F.length) :
    offset F b + i ∈ incidentResources F v (offset F d) ↔
      b = d ∧ (F[i].u = v ∨ F[i].v = v) := by
  unfold incidentResources
  constructor
  · intro h
    obtain ⟨item, hm, heq⟩ := List.mem_map.1 h
    obtain ⟨j, hj, helem⟩ := List.mem_iff_getElem.1 (List.mem_filter.1 hm).1
    have hj' : j < F.length := by simpa only [List.length_zipIdx] using hj
    have helem' : (F[j], j) = item := by
      simpa only [List.getElem_zipIdx, Nat.zero_add] using helem
    clear helem
    subst item
    have hInc : F[j].u = v ∨ F[j].v = v := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using (List.mem_filter.1 hm).2
    have hind : b = d ∧ j = i := by
      change offset F d + j = offset F b + i at heq
      cases b <;> cases d <;> simp [offset] at heq ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := hind
    exact ⟨rfl, hInc⟩
  · rintro ⟨rfl, h⟩
    apply List.mem_map.2
    refine ⟨(F[i], i), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_iff_getElem.2
        ⟨i, by simpa only [List.length_zipIdx] using hi,
          by simp only [List.getElem_zipIdx, Nat.zero_add]⟩
    · simpa only [Bool.or_eq_true, beq_iff_eq] using h

private theorem nonloop_endpoints (E : List WeightedEdge) {e : WeightedEdge}
    (he : e ∈ nonloops E) : e.u ∈ endpoints E ∧ e.v ∈ endpoints E ∧ e.u ≠ e.v := by
  unfold nonloops at he
  have h := List.mem_filter.1 he
  exact ⟨List.mem_flatMap.2 ⟨e, h.1, by simp⟩, List.mem_flatMap.2 ⟨e, h.1, by simp⟩,
    by simpa only [bne_iff_ne] using h.2⟩

private theorem profileSide_player (E : List WeightedEdge)
    (s : ∀ i : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies i))
    {v : ℕ} (hv : v ∈ endpoints E) :
    profileSide E ((toCongestion E).profileList s) v = ((s (playerFor E hv)).val != 0) := by
  unfold profileSide
  change (((toCongestion E).profileList s).getD (playerFor E hv).val 0 != 0) = _
  rw [CongestionCode.getD_profileList]

private theorem load_edge (E : List WeightedEdge)
    (s : ∀ j : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies j))
    (b : Bool) {i : ℕ} (hi : i < (nonloops E).length) :
    let e := (nonloops E)[i]
    let p := (toCongestion E).profileList s
    (toCongestion E).load p (offset (nonloops E) b + i) =
      (if profileSide E p e.u = b then 1 else 0) + (if profileSide E p e.v = b then 1 else 0) := by
  dsimp only
  let e := (nonloops E)[i]
  obtain ⟨hu, hv, hne⟩ := nonloop_endpoints E (List.getElem_mem hi)
  let x := playerFor E hu
  let y := playerFor E hv
  let r : Fin (toCongestion E).resources :=
    ⟨offset (nonloops E) b + i, by
      rw [resources_eq]
      cases b <;> simp [offset] <;> omega⟩
  change (toCongestion E).load _ r.val = _
  rw [← CongestionCode.load_toGame]
  have hx : playerLabel E x = e.u := playerLabel_playerFor E hu
  have hy : playerLabel E y = e.v := playerLabel_playerFor E hv
  have hxy : x ≠ y := fun h => hne (hx.symm.trans ((congrArg (playerLabel E) h).trans hy))
  have husers :
      Finset.univ.filter (fun j => r ∈ (toCongestion E).toGame.resources j (s j)) =
        ({x, y} : Finset _).filter (fun j => ((s j).val != 0) = b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, CongestionCode.toGame_resources, strategy_player]
    change offset (nonloops E) b + i ∈ _ ↔ _
    rw [mem_incidentResources _ _ _ _ hi, ← hx, ← hy,
      (playerLabel_injective E).eq_iff, (playerLabel_injective E).eq_iff]
    exact ⟨fun ⟨hb, he⟩ => ⟨he.imp Eq.symm Eq.symm, hb.symm⟩,
      fun ⟨he, hb⟩ => ⟨hb.symm, he.imp Eq.symm Eq.symm⟩⟩
  rw [CongestionGame.load, husers, Finset.card_filter, Finset.sum_pair hxy,
    profileSide_player E s hu, profileSide_player E s hv]

private theorem costs_edge (E : List WeightedEdge) (b : Bool)
    {i : ℕ} (hi : i < (nonloops E).length) :
    (toCongestion E).costs (offset (nonloops E) b + i) = [0, (nonloops E)[i].weight] := by
  let tables := (nonloops E).map fun e => [0, e.weight]
  have ht : i < tables.length := by simpa only [tables, List.length_map] using hi
  rw [CongestionCode.costs_def]
  change (tables ++ tables).getD (offset (nonloops E) b + i) [] = _
  cases b with
  | false =>
    simp only [offset, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
      List.getElem_append_left ht]
    simp only [tables, List.getElem_map]
  | true =>
    have hlen : (nonloops E).length = tables.length := (List.length_map _).symm
    simp only [offset, ↓reduceIte, hlen]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, tables, List.getElem_map]

private theorem penalty_edge (E : List WeightedEdge)
    (s : ∀ j : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies j))
    {i : ℕ} (hi : i < (nonloops E).length) :
    let p := (toCongestion E).profileList s
    let entry := fun r => (((toCongestion E).costs r).take ((toCongestion E).load p r)).sum
    entry i + entry ((nonloops E).length + i) =
      if crosses (profileSide E p) (nonloops E)[i] then 0 else (nonloops E)[i].weight := by
  dsimp only
  have hc₀ := costs_edge E false hi
  have hc₁ := costs_edge E true hi
  have hl₀ := load_edge E s false hi
  have hl₁ := load_edge E s true hi
  simp only [offset, Bool.false_eq_true, ↓reduceIte, zero_add] at hc₀ hc₁ hl₀ hl₁
  rw [hc₀, hc₁, hl₀, hl₁]
  cases hu : profileSide E ((toCongestion E).profileList s) (nonloops E)[i].u <;>
    cases hv : profileSide E ((toCongestion E).profileList s) (nonloops E)[i].v <;>
    simp [crosses, hu, hv]

private theorem potential_eq_penalties (E : List WeightedEdge)
    (s : ∀ j : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies j)) :
    (toCongestion E).potential ((toCongestion E).profileList s) =
      ((nonloops E).map fun e =>
        if crosses (profileSide E ((toCongestion E).profileList s)) e then 0
        else e.weight).sum := by
  let fallback : WeightedEdge := ⟨0, 0, 0⟩
  rw [CongestionCode.potential_def, resources_eq, List.sum_map_range_eq_sum_range,
    Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← List.sum_range_getD_eq_sum_map _ fallback]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ hi']
  exact penalty_edge E s hi'

private theorem cutWeight_nonloops (E : List WeightedEdge) (side : ℕ → Bool) :
    cutWeight (nonloops E) side = cutWeight E side := by
  have h : ((nonloops E).filter (crosses side)) = E.filter (crosses side) := by
    rw [nonloops, List.filter_filter]
    congr 1
    funext e
    by_cases h : e.u = e.v
    · simp [crosses, h]
    · simp [h]
  simp only [cutWeight, h]

private theorem penalties_add_cutWeight (F : List WeightedEdge) (side : ℕ → Bool) :
    (F.map fun e => if crosses side e then 0 else e.weight).sum + cutWeight F side =
      (F.map WeightedEdge.weight).sum := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    rw [show e :: F = [e] ++ F from rfl, cutWeight_append]
    cases h : crosses side e <;>
      simp only [List.singleton_append, List.map_cons, List.sum_cons, cutWeight,
        List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
        List.sum_nil] at ih ⊢ <;> omega

private theorem potential_add_cutWeight (E : List WeightedEdge)
    (s : ∀ i : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies i)) :
    let p := (toCongestion E).profileList s
    (toCongestion E).potential p + cutWeight E (profileSide E p) =
      ((nonloops E).map WeightedEdge.weight).sum := by
  dsimp only
  rw [potential_eq_penalties, ← cutWeight_nonloops]
  exact penalties_add_cutWeight _ _

private theorem opposite_side (E : List WeightedEdge)
    (s : ∀ i : Fin (toCongestion E).players, Fin ((toCongestion E).numStrategies i))
    {v : ℕ} (hv : v ∈ endpoints E) :
    ∃ a : Fin ((toCongestion E).numStrategies (playerFor E hv)),
      ∀ w ∈ endpoints E,
        profileSide E ((toCongestion E).profileList (Function.update s (playerFor E hv) a)) w =
          Function.update (profileSide E ((toCongestion E).profileList s)) v
            (!(profileSide E ((toCongestion E).profileList s) v)) w := by
  let i := playerFor E hv
  let a : Fin ((toCongestion E).numStrategies i) :=
    ⟨if (s i).val = 0 then 1 else 0, by
      apply lt_of_lt_of_eq _ (numStrategies_eq_two E i).symm
      split_ifs <;> decide⟩
  refine ⟨a, fun w hw => ?_⟩
  by_cases h : w = v
  · subst w
    rw [Function.update_self, profileSide_player E _ hv, profileSide_player E s hv,
      Function.update_self]
    by_cases h₀ : (s i).val = 0 <;> simp [a, i, h₀]
  · have hplayer : playerFor E hw ≠ i := fun h' =>
      h ((playerLabel_playerFor E hw).symm.trans
        ((congrArg (playerLabel E) h').trans (playerLabel_playerFor E hv)))
    rw [Function.update_of_ne h, profileSide_player E _ hw, profileSide_player E s hw,
      Function.update_of_ne hplayer]

/-- If the decoded profile is a pure Nash equilibrium of the constructed game, its cut has no
improving single-vertex flip. The word need not have the prescribed profile length. -/
theorem localMaxCut_congestionCut (E : List WeightedEdge) (u : List Bool)
    (hNash : (toCongestion E).toGame.toCostGame.IsPureNash ((toCongestion E).decode u)) :
    LocalMaxCut E (congestionCut E u) := by
  let c := toCongestion E
  let s := c.decode u
  let side := cutSide E (congestionCut E u)
  have hside (w : ℕ) (hw : w ∈ endpoints E) : side w = profileSide E (c.profileList s) w := by
    change cutSide E ((endpoints E).map (profileSide E (c.decodeList u))) w = _
    rw [cutSide_map_endpoints E _ hw, CongestionCode.decodeList_eq]
  refine ⟨List.length_map _, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := opposite_side E s hv
  have hmin := (c.isPureNash_toGame_iff s).1 hNash (playerFor E hv) a
  rw [← CongestionCode.profileList_update] at hmin
  have hbefore := potential_add_cutWeight E s
  have hafter := potential_add_cutWeight E (Function.update s (playerFor E hv) a)
  have hcut := cutWeight_congr hside
  have hflip : cutWeight E (Function.update side v (!side v)) =
      cutWeight E (profileSide E (c.profileList (Function.update s (playerFor E hv) a))) := by
    apply cutWeight_congr
    intro w hw
    rw [ha w hw]
    by_cases h : w = v
    · subst w
      rw [Function.update_self, Function.update_self, hside v hv]
    · rw [Function.update_of_ne h, Function.update_of_ne h, hside w hw]
  change cutWeight E (Function.update side v (!side v)) ≤ cutWeight E side
  rw [hflip, hcut]
  dsimp only [c] at hmin ⊢
  omega

/-- Weighted local Max-Cut search reduces in polynomial time to finding a pure Nash equilibrium
of an explicit congestion game, by the gadget from the proof of [Roughgarden2013CS364A],
Lecture 19, Theorem 3.1. -/
theorem localMaxCut_searchReducible_pureNash :
    SearchReducible encWeightedEdges encCongestion LocalMaxCut CongestionCode.PureNash :=
  SearchReducible.of_isTotalSearch CongestionCode.pureNash_mem_TFNP.2
    (toCongestion_polyTime .id') congestionCut_polyTime fun E u hu =>
      localMaxCut_congestionCut E u (((toCongestion E).pureNash_def u).1 hu).2

end Cslib.Complexity.MaxCut
