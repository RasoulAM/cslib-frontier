/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.GomoryHu.Construction
import CslibFrontier.Algorithms.Lean.GomoryHu.OddCut
import CslibFrontier.Algorithms.WordRAM.GomoryHu

/-!
# Gomory–Hu tree tests

Exercise `Cslib.Algorithms.Lean.GomoryHu` on an explicit weighted graph on `Fin 4` with edges
`01:4`, `12:2`, `23:3`, `02:1`, `13:1`. Its minimum cut values are `λ(0, 1) = 5` and `λ = 4` for
every other pair, and the path `0 - 1 - 2 - 3` is a Gomory–Hu tree with sides `{0}`, `{0, 1}`,
`{0, 1, 2}`. The star centred at `1` is a spanning tree that is not a Gomory–Hu tree, and the path
is not a Gomory–Hu tree of a second graph with a heavy edge `02`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GomoryHu

open Cslib.WeightedCut Cslib.Algorithms.Lean.GomoryHu
open Cslib.ForMathlib.SimpleGraph
  (edgeSide edgeSide_eq_of_forall_adj mem_edgeSide_self notMem_edgeSide_of_isAcyclic)

/-- The weighted graph on `Fin 4` with edges `01:4`, `12:2`, `23:3`, `02:1`, `13:1`. -/
private def W : Fin 4 → Fin 4 → ℕ := fun u v =>
  match u.val, v.val with
  | 0, 1 => 4 | 1, 0 => 4
  | 1, 2 => 2 | 2, 1 => 2
  | 2, 3 => 3 | 3, 2 => 3
  | 0, 2 => 1 | 2, 0 => 1
  | 1, 3 => 1 | 3, 1 => 1
  | _, _ => 0

private theorem hW : IsMultigraph W := by
  unfold IsMultigraph
  decide

example : cutWeight W {0} = 5 := by decide
example : cutWeight W {0, 1} = 4 := by decide
example : cutWeight W {0, 1, 2} = 4 := by decide

/-! ### Minimum cuts -/

example : IsMinCutBetween (cutWeight W) 0 1 {0} := by
  unfold IsMinCutBetween
  decide

example : IsMinCutBetween (cutWeight W) 1 2 {0, 1} := by
  unfold IsMinCutBetween
  decide

example : IsMinCutBetween (cutWeight W) 2 3 {0, 1, 2} := by
  unfold IsMinCutBetween
  decide

/-- `{0, 1}` is a minimum `0`–`3` cut, so `λ(0, 3) = 4`. -/
example : minCutBetween W 0 3 = 4 := by
  have h : IsMinCutBetween (cutWeight W) 0 3 {0, 1} := by
    unfold IsMinCutBetween
    decide
  rw [← ((isMinCutBetween_cutWeight_iff W).mp h).2.2]
  exact congrArg Nat.cast (by decide : cutWeight W {0, 1} = 4)

/-- No cut separates a vertex from itself, so `λ(0, 0) = ⊤` (not `0`), whereas `λ(0, 3) ≠ ⊤`. -/
example : minCutBetween W 0 0 = ⊤ ∧ minCutBetween W 0 3 ≠ ⊤ :=
  ⟨minCutBetween_self W 0, (minCutBetween_eq_top_iff W).not.mpr (by decide)⟩

/-- The singleton `{0}` is not a minimum `0`–`3` cut. -/
example : ¬ IsMinCutBetween (cutWeight W) 0 3 {0} := by
  unfold IsMinCutBetween
  decide

/-! ### The path `0 - 1 - 2 - 3` is a Gomory–Hu tree -/

private theorem pathGraph_four_adj {u v : Fin 4} :
    (SimpleGraph.pathGraph 4).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  SimpleGraph.pathGraph_adj

/-- The side of `u` for the edge `uv` of the path `0 - 1 - 2 - 3`. -/
private def pathSide (u v : Fin 4) : Finset (Fin 4) :=
  if u < v then Finset.univ.filter (· ≤ u) else Finset.univ.filter (u ≤ ·)

private theorem edgeSide_pathGraph_four {u v : Fin 4} (huv : (SimpleGraph.pathGraph 4).Adj u v) :
    edgeSide (SimpleGraph.pathGraph 4) u v = pathSide u v := by
  refine edgeSide_eq_of_forall_adj (SimpleGraph.isTree_pathGraph_add_one 3) huv ?_ ?_ ?_
  · rw [pathGraph_four_adj] at huv
    revert u v
    decide
  · rw [pathGraph_four_adj] at huv
    revert u v
    decide
  · intro x y hxy
    rw [pathGraph_four_adj] at huv hxy
    revert u v x y
    decide

theorem isGomoryHuTree_pathGraph_four :
    IsGomoryHuTree (cutWeight W) (SimpleGraph.pathGraph 4) := by
  refine ⟨SimpleGraph.isTree_pathGraph_add_one 3, fun u v huv => ?_⟩
  rw [edgeSide_pathGraph_four huv]
  rw [pathGraph_four_adj] at huv
  revert u v
  unfold IsMinCutBetween
  decide

/-- The walk `0 - 1 - 2 - 3` in the path graph. -/
private def path03 : (SimpleGraph.pathGraph 4).Walk 0 3 :=
  .cons (v := 1) (pathGraph_four_adj.mpr (by decide)) <|
    .cons (v := 2) (pathGraph_four_adj.mpr (by decide)) <|
      .cons (pathGraph_four_adj.mpr (by decide)) .nil

/-- Flow-equivalence on the path: `λ(0, 3)` is the least of `λ(0, 1)`, `λ(1, 2)`, `λ(2, 3)`. -/
example : IsLeast ((fun d : (SimpleGraph.pathGraph 4).Dart => minCutBetween W d.fst d.snd) ''
    {d | d ∈ path03.darts}) (minCutBetween W 0 3) :=
  isGomoryHuTree_pathGraph_four.isLeast_minCutBetween (by decide)
    (SimpleGraph.Walk.IsPath.mk' (by decide))

/-! ### Spanning trees that are not Gomory–Hu trees -/

/-- The star centred at `1`. -/
private def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun x _ => x = 1

/-- The star at `1` is not a Gomory–Hu tree of `W`: the side `{2}` of its edge `21` is not a
minimum `2`–`1` cut, since `cutWeight W {2} = 6` but `cutWeight W {2, 3} = 4`. -/
example : ¬ IsGomoryHuTree (cutWeight W) star := by
  intro hT
  have hadj : star.Adj 2 1 := by
    rw [star, SimpleGraph.fromRel_adj]
    decide
  have hside : edgeSide star 2 1 = {2} := by
    refine edgeSide_eq_of_forall_adj hT.isTree hadj (by decide) (by decide) ?_
    intro x y hxy
    rw [star, SimpleGraph.fromRel_adj] at hxy
    revert x y
    decide
  have h := hT.isMinCutBetween_edgeSide hadj
  rw [hside] at h
  revert h
  unfold IsMinCutBetween
  decide

/-- A graph with a heavy edge `02`: edges `01:1`, `02:5`, `12:1`, `23:1`. -/
private def W' : Fin 4 → Fin 4 → ℕ := fun u v =>
  match u.val, v.val with
  | 0, 1 => 1 | 1, 0 => 1
  | 0, 2 => 5 | 2, 0 => 5
  | 1, 2 => 1 | 2, 1 => 1
  | 2, 3 => 1 | 3, 2 => 1
  | _, _ => 0

/-- The path `0 - 1 - 2 - 3` is not a Gomory–Hu tree of `W'`: the side `{0}` of the edge `01`
weighs `6`, but `{0, 2, 3}` separates `0` from `1` with weight `2`. -/
example : ¬ IsGomoryHuTree (cutWeight W') (SimpleGraph.pathGraph 4) := by
  intro hT
  have hadj : (SimpleGraph.pathGraph 4).Adj 0 1 := by
    rw [pathGraph_four_adj]
    decide
  have h := hT.isMinCutBetween_edgeSide hadj
  rw [edgeSide_pathGraph_four hadj] at h
  revert h
  unfold IsMinCutBetween
  decide

/-! ### Edge cases -/

/-- The graph on three vertices whose only edge is `01` of weight one. -/
private def terminalEdgeWeights : Fin 3 → Fin 3 → ℕ := fun u v =>
  match u.val, v.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 0

/-- With terminals `0` and `1`, the singleton cut `{0}` bounds the minimum odd-terminal side. -/
example :
    let U : Finset (Fin 3) := {0, 1}
    ∃ (T : SimpleGraph (Fin 3)) (d : T.Dart),
      IsGomoryHuTree (cutWeight terminalEdgeWeights) T ∧
      Odd (edgeSide T d.fst d.snd ∩ U).card ∧
      cutWeight terminalEdgeWeights (edgeSide T d.fst d.snd) ≤ 1 := by
  dsimp only
  have hW : IsMultigraph terminalEdgeWeights := by
    unfold IsMultigraph
    decide
  obtain ⟨T, hT⟩ := exists_isGomoryHuTree_cutWeight hW
  obtain ⟨d, hodd, hmin⟩ := hT.exists_min_odd_edgeSide (U := {0, 1}) (by decide) (by decide)
  have hsingleton := hmin {0} (by decide)
  have hweight : cutWeight terminalEdgeWeights {0} = 1 := by decide
  rw [hweight] at hsingleton
  exact ⟨T, d, hT, hodd, hsingleton⟩

/-- Evenness alone is insufficient because the empty terminal set admits no odd-terminal cut. -/
example : ¬ ∃ X : Finset (Fin 3), Odd (X ∩ (∅ : Finset (Fin 3))).card := by
  simp

/-- The singleton cuts `{0}` and `{1}` have costs zero and one, respectively. -/
private def asymmetricCutCost (X : Finset (Fin 2)) : ℕ := if 0 ∈ X then 0 else 1

/-- With both vertices as terminals, the minimum odd side uses the dart from `0` to `1`. -/
example : ∃ d : (SimpleGraph.pathGraph 2).Dart,
    d.fst = 0 ∧ d.snd = 1 ∧
      Odd (edgeSide (SimpleGraph.pathGraph 2) d.fst d.snd ∩ Finset.univ).card ∧
      asymmetricCutCost (edgeSide (SimpleGraph.pathGraph 2) d.fst d.snd) = 0 := by
  have htree := SimpleGraph.isTree_pathGraph_add_one 1
  have endpoints : ∀ u v : Fin 2, u ≠ v → ∀ x, x = u ∨ x = v := by decide
  have separating_eq {u v : Fin 2} (hne : u ≠ v) {X : Finset (Fin 2)}
      (hu : u ∈ X) (hv : v ∉ X) : X = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx => ?_⟩
    rcases endpoints u v hne x with h | rfl
    · exact h
    · exact (hv hx).elim
  have side_eq {u v : Fin 2} (huv : (SimpleGraph.pathGraph 2).Adj u v) :
      edgeSide (SimpleGraph.pathGraph 2) u v = {u} :=
    separating_eq huv.ne (mem_edgeSide_self u v) (notMem_edgeSide_of_isAcyclic htree.isAcyclic huv)
  have hT : IsGomoryHuTree asymmetricCutCost (SimpleGraph.pathGraph 2) := by
    refine ⟨htree, fun u v huv => ?_⟩
    rw [side_eq huv]
    refine ⟨Finset.mem_singleton_self _, ?_, ?_⟩
    · simpa only [Finset.mem_singleton] using huv.ne.symm
    · intro X hu hv
      rw [separating_eq huv.ne hu hv]
  obtain ⟨d, hodd, hmin⟩ := hT.exists_min_odd_edgeSide (U := Finset.univ) (by decide) (by decide)
  have hcheap : asymmetricCutCost {0} = 0 := by decide
  have hbound := hmin {0} (by decide)
  rw [hcheap] at hbound
  have hzero := Nat.le_zero.mp hbound
  have hfst : d.fst = 0 := by
    by_contra hne
    simp [side_eq d.adj, asymmetricCutCost, Ne.symm hne] at hzero
  refine ⟨d, hfst, ?_, hodd, hzero⟩
  rcases endpoints 0 1 (by decide) d.snd with h | h
  · exact (d.adj.ne (hfst.trans h.symm)).elim
  · exact h

/-- The abstract theorem with values in `ℤ` rather than `ℕ`: the integer cut function of `W` is
symmetric and submodular, so it has a Gomory–Hu tree. -/
example : ∃ T : SimpleGraph (Fin 4), IsGomoryHuTree (fun X => ((cutWeight W X : ℕ) : ℤ)) T :=
  exists_isGomoryHuTree (fun X => by simp only [cutWeight_compl' hW])
    (fun A B => by exact_mod_cast cutWeight_union_add_cutWeight_inter_le W A B)

/-- `λ(0, 1) = 5 > 4 = λ(1, 3)`, so the minimum is attained twice: `λ(0, 3) = λ(1, 3)`. -/
example : minCutBetween W 0 3 = minCutBetween W 3 1 := by
  rw [minCutBetween_comm hW 0 3]
  refine minCutBetween_eq_of_lt hW ?_
  have h13 : IsMinCutBetween (cutWeight W) 1 0 {1, 2, 3} := by
    unfold IsMinCutBetween
    decide
  have h31 : IsMinCutBetween (cutWeight W) 3 1 {3} := by
    unfold IsMinCutBetween
    decide
  rw [← ((isMinCutBetween_cutWeight_iff W).mp h31).2.2,
    ← ((isMinCutBetween_cutWeight_iff W).mp h13).2.2]
  exact Nat.cast_lt.mpr (by decide)

/-- On a single vertex, the one-vertex tree is a Gomory–Hu tree of every set function. -/
example (f : Finset (Fin 1) → ℕ) : IsGomoryHuTree f (SimpleGraph.pathGraph 1) :=
  ⟨SimpleGraph.isTree_pathGraph_add_one 0, fun u v huv => absurd (Subsingleton.elim u v) huv.ne⟩

/-! ### Gusfield's Gomory–Hu construction -/

section Construction

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow
open SimpleGraph (parentGraph parentGraph_adj)

private def adjW : Fin 4 → List (Fin 4)
  | ⟨0, _⟩ => [1, 2]
  | ⟨1, _⟩ => [0, 2, 3]
  | ⟨2, _⟩ => [0, 1, 3]
  | ⟨3, _⟩ => [1, 2]

private theorem hadjW : ∀ u v, u ≠ v → 0 < W u v + W v u → v ∈ adjW u := by decide

example : ¬ ∀ u v, u ≠ v → 0 < W u v + W v u → v ∈ (fun _ => [] : Fin 4 → List (Fin 4)) u := by
  decide

private theorem gomoryHu_zero_parent : (gomoryHu W adjW 0).parent = #v[0, 0, 1, 2] := by
  decide

private theorem gomoryHu_zero_weight : (gomoryHu W adjW 0).weight = #v[0, 5, 4, 4] := by
  decide

example : ekCut W adjW 1 0 = {1, 2, 3} ∧ ekCut W adjW 2 1 = {2, 3} ∧
    ekCut W adjW 3 2 = {3} ∧ ekValue W adjW 1 0 = 5 ∧
    ekValue W adjW 2 1 = 4 ∧ ekValue W adjW 3 2 = 4 := by decide

private theorem parentGraph_gomoryHu_zero :
    parentGraph (vget (gomoryHu W adjW 0).parent) = SimpleGraph.pathGraph 4 := by
  ext x y
  rw [parentGraph_adj, SimpleGraph.pathGraph_adj, gomoryHu_zero_parent]
  revert x y
  decide

example : SimpleGraph.parentTree (vget (gomoryHu W adjW 0).parent) =
    SimpleGraph.pathGraph 4 := by
  rw [SimpleGraph.parentTree_eq_parentGraph (by rw [gomoryHu_zero_parent]; decide),
    parentGraph_gomoryHu_zero]

example : minCutBetween W 1 0 = 5 ∧ minCutBetween W 2 1 = 4 ∧ minCutBetween W 3 2 = 4 := by
  have h1 := vget_gomoryHu_weight_eq_minCutBetween hW hadjW 0 (u := 1) (by decide)
  have h2 := vget_gomoryHu_weight_eq_minCutBetween hW hadjW 0 (u := 2) (by decide)
  have h3 := vget_gomoryHu_weight_eq_minCutBetween hW hadjW 0 (u := 3) (by decide)
  rw [gomoryHu_zero_weight, gomoryHu_zero_parent] at h1 h2 h3
  exact ⟨h1.symm, h2.symm, h3.symm⟩

example : ekCut W adjW 0 3 = {0, 1} ∧ ekCut W adjW 1 0 = {1, 2, 3} ∧
    ekCut W adjW 2 3 = {0, 1, 2} ∧ ekValue W adjW 0 3 = 4 ∧
    ekValue W adjW 1 0 = 5 ∧ ekValue W adjW 2 3 = 4 := by decide

example : (gomoryHuLoop W adjW 3 [0] (Vector.replicate 4 3) (Vector.replicate 4 0)) =
    { parent := #v[3, 0, 3, 3], weight := #v[4, 0, 0, 0] } ∧
    (gomoryHuLoop W adjW 3 [0, 1] (Vector.replicate 4 3) (Vector.replicate 4 0)) =
    { parent := #v[1, 3, 3, 3], weight := #v[5, 4, 0, 0] } ∧
    (gomoryHu W adjW 3) =
    { parent := #v[1, 2, 3, 3], weight := #v[5, 4, 4, 0] } := by decide

example : parentGraph (vget (gomoryHu W adjW 3).parent) = SimpleGraph.pathGraph 4 := by
  ext x y
  rw [parentGraph_adj, SimpleGraph.pathGraph_adj,
    show (gomoryHu W adjW 3).parent = #v[1, 2, 3, 3] by decide]
  revert x y
  decide

private def singletonCut (s _ : Fin 4) : Finset (Fin 4) := {s}

private theorem gusfieldParent_singletonCut :
    gusfieldParent singletonCut 0 [1, 2, 3] = fun _ => 0 := by decide

example :
    ¬ IsGomoryHuTree (cutWeight W) (parentGraph (gusfieldParent singletonCut 0 [1, 2, 3])) := by
  rw [gusfieldParent_singletonCut]
  intro hT
  have hadj : (parentGraph fun _ : Fin 4 => (0 : Fin 4)).Adj 1 0 := by
    rw [parentGraph_adj]
    decide
  have hside : edgeSide (parentGraph fun _ : Fin 4 => (0 : Fin 4)) 1 0 = {1} := by
    refine edgeSide_eq_of_forall_adj hT.isTree hadj (by decide) (by decide) ?_
    intro x y hxy
    rw [parentGraph_adj] at hxy
    revert x y
    decide
  have h := hT.isMinCutBetween_edgeSide hadj
  rw [hside] at h
  revert h
  unfold IsMinCutBetween
  decide

example :
    let res := gusfieldWithWeights (ekCut W adjW) (fun _ _ => 99) 0 0 [1, 2, 3]
    res.2 1 ≠ cutWeight W (edgeSide (parentGraph res.1) 1 (res.1 1)) := by
  dsimp only
  have hw1 : (gusfieldWithWeights (ekCut W adjW) (fun _ _ => 99) 0 0 [1, 2, 3]).2 1 = 99 := by
    decide
  have hp1 : (gusfieldWithWeights (ekCut W adjW) (fun _ _ => 99) 0 0 [1, 2, 3]).1 1 = 0 := by
    decide
  have hgraph :
      parentGraph (gusfieldWithWeights (ekCut W adjW) (fun _ _ => 99) 0 0 [1, 2, 3]).1 =
        SimpleGraph.pathGraph 4 := by
    ext x y
    rw [parentGraph_adj, SimpleGraph.pathGraph_adj]
    revert x y
    decide
  have htree : IsGomoryHuTree (cutWeight W) (SimpleGraph.pathGraph 4) :=
    parentGraph_gomoryHu_zero ▸ isGomoryHuTree_gomoryHu hW hadjW 0
  have hadj : (SimpleGraph.pathGraph 4).Adj 1 0 := by decide
  have hside : edgeSide (SimpleGraph.pathGraph 4) 1 0 = {1, 2, 3} := by
    refine edgeSide_eq_of_forall_adj htree.isTree hadj (by decide) (by decide) ?_
    intro x y hxy
    rw [SimpleGraph.pathGraph_adj] at hxy
    revert x y
    decide
  rw [hw1, hgraph, hp1, hside]
  decide

example : (gomoryHu (fun _ _ => 0) (defaultAdj 1) 0) =
    { parent := #v[0], weight := #v[0] } ∧
    (gomoryHu (fun _ _ => 0) (fun _ => []) (0 : Fin 3)) =
    { parent := #v[0, 0, 0], weight := #v[0, 0, 0] } := by decide

end Construction

/-! ### Word-RAM Gusfield Gomory–Hu checks -/

section WordRAM

open Cslib.Algorithms.WordRAM.GomoryHu Cslib.Algorithms.WordRAM.EdmondsKarp Cslib.WordRAM
open SimpleGraph (parentGraph parentGraph_adj)

private theorem hWB : ∀ u v, W u v ≤ 4 := by decide

example : ghWorkspace 4 = 51 ∧ ekBound 4 4 = 141 ∧
    ghWorkspace 3 = 33 ∧ ekBound 3 0 = 28 := ⟨rfl, rfl, rfl, rfl⟩

private theorem minCut_eq {s t : Fin 4} {X : Finset (Fin 4)}
    (hX : IsMinCutBetween (cutWeight W) s t X) : minCutBetween W s t = cutWeight W X :=
  ((isMinCutBetween_cutWeight_iff W).mp hX).2.2.symm

private theorem minCut_two (x : Fin 4) (hx : x ≠ 2) : minCutBetween W 2 x = 4 := by
  fin_cases x
  · rw [minCut_eq (X := {2, 3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {2, 3} = 4)
  · rw [minCut_eq (X := {2, 3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {2, 3} = 4)
  · exact absurd rfl hx
  · rw [minCut_eq (X := {0, 1, 2}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {0, 1, 2} = 4)

private theorem minCut_three (x : Fin 4) (hx : x ≠ 3) : minCutBetween W 3 x = 4 := by
  fin_cases x
  · rw [minCut_eq (X := {3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {3} = 4)
  · rw [minCut_eq (X := {3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {3} = 4)
  · rw [minCut_eq (X := {3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {3} = 4)
  · exact absurd rfl hx

private theorem minCut_one (x : Fin 4) (hx : x ≠ 1) :
    minCutBetween W 1 x = 5 ∨ minCutBetween W 1 x = 4 := by
  fin_cases x
  · left; rw [minCut_eq (X := {1, 2, 3}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {1, 2, 3} = 5)
  · exact absurd rfl hx
  · right; rw [minCut_eq (X := {0, 1}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {0, 1} = 4)
  · right; rw [minCut_eq (X := {0, 1, 2}) (by unfold IsMinCutBetween; decide)]
    exact congrArg Nat.cast (by decide : cutWeight W {0, 1, 2} = 4)

private theorem ne_self_of_isTree {n : ℕ} {p : Fin n → Fin n} {r : Fin n}
    (hT : (parentGraph p).IsTree) (hr : p r = r) {u : Fin n} (hu : u ≠ r) : p u ≠ u := by
  classical
  intro hpu
  let S := Finset.univ.filter fun z : Fin n => p z ≠ z
  have hsub : (parentGraph p).edgeFinset ⊆ S.image fun z => s(z, p z) := by
    intro e he
    induction e using Sym2.ind with
    | mk x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, parentGraph_adj] at he
      obtain ⟨hxy, h | h⟩ := he
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h ▸ hxy.symm⟩,
          by rw [h]⟩
      · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h ▸ hxy⟩,
          by rw [h, Sym2.eq_swap]⟩
  have hS : S ⊆ Finset.univ \ {r, u} := fun z hz => by
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨Finset.mem_univ z, fun h => h.elim (fun h => hz.2 (h ▸ hr)) (fun h => hz.2 (h ▸ hpu))⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := S) (f := fun z => s(z, p z))
  have h3 := Finset.card_le_card hS
  have h4 : (Finset.univ \ {r, u} : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hu.symm]
  have h5 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h5
  have h6 : 2 ≤ n := by
    have := Finset.card_pair hu.symm
    have := Finset.card_le_univ ({u, r} : Finset (Fin n))
    rw [Fintype.card_fin] at this
    omega
  omega

example : ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
    ∃ (y : Data R) (steps res : ℕ) (p : Fin 4 → Fin 4),
      Runs 8 prog (State.init (encodeInput W 0)) ⟨pc, y⟩ steps ∧
      step 8 prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * 5 ^ 6 ∧
      IsGomoryHuTree (cutWeight W) (parentGraph p) ∧
      y.mem (parAddr 4 0) = 0 ∧ y.mem (wtAddr 4 0) = 0 ∧
      (y.mem (wtAddr 4 1) = 5 ∨ y.mem (wtAddr 4 1) = 4) ∧
      y.mem (wtAddr 4 2) = 4 ∧ y.mem (wtAddr 4 3) = 4 := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_gomoryHu_program
  obtain ⟨y, steps, res, p, hruns, hhalt, htime, hpar, hroot, htree, hw0, hwt⟩ :=
    hprog W 0 4 8 hW hWB (by decide) (by decide)
  have hne : ∀ u : Fin 4, u ≠ 0 → p u ≠ u := fun u hu => ne_self_of_isTree htree.isTree hroot hu
  have h0 : y.mem (parAddr 4 0) = (p 0).val := hpar 0
  have hw1 : (y.mem (wtAddr 4 1) : ℕ∞) = minCutBetween W 1 (p 1) := hwt 1 (by decide)
  have hw2 : (y.mem (wtAddr 4 2) : ℕ∞) = minCutBetween W 2 (p 2) := hwt 2 (by decide)
  have hw3 : (y.mem (wtAddr 4 3) : ℕ∞) = minCutBetween W 3 (p 3) := hwt 3 (by decide)
  refine ⟨R, C, pc, hC, prog, y, steps, res, p, hruns, hhalt, htime, htree, ?_, hw0, ?_, ?_, ?_⟩
  · rw [h0, hroot]; rfl
  · rcases minCut_one _ (hne 1 (by decide)) with h | h
    · left; exact Nat.cast_injective (hw1.trans h)
    · right; exact Nat.cast_injective (hw1.trans h)
  · exact Nat.cast_injective (hw2.trans (minCut_two _ (hne 2 (by decide))))
  · exact Nat.cast_injective (hw3.trans (minCut_three _ (hne 3 (by decide))))

example : ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
    ∃ (y : Data R) (steps res : ℕ),
      Runs 4 prog (State.init (encodeInput (fun _ _ : Fin 1 => 0) 0)) ⟨pc, y⟩ steps ∧
      step 4 prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * 2 ^ 6 ∧
      y.mem (parAddr 1 0) = 0 ∧ y.mem (wtAddr 1 0) = 0 := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_gomoryHu_program
  obtain ⟨y, steps, res, p, hruns, hhalt, htime, hpar, hroot, -, hw0, -⟩ :=
    hprog (fun _ _ : Fin 1 => 0) 0 0 4 ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ _ => le_rfl)
      (by decide) (by decide)
  have h0 : y.mem (parAddr 1 0) = (p 0).val := hpar 0
  refine ⟨R, C, pc, hC, prog, y, steps, res, hruns, hhalt, htime, ?_, hw0⟩
  rw [h0, hroot]; rfl

example : ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
    ∃ (y : Data R) (steps res : ℕ) (p : Fin 3 → Fin 3),
      Runs 6 prog (State.init (encodeInput (fun _ _ : Fin 3 => 0) 0)) ⟨pc, y⟩ steps ∧
      step 6 prog ⟨pc, y⟩ = .halt res ∧ steps + 1 ≤ C * 4 ^ 6 ∧
      IsGomoryHuTree (cutWeight fun _ _ : Fin 3 => 0) (parentGraph p) ∧
      y.mem (parAddr 3 0) = 0 ∧
      ∀ u : Fin 3, y.mem (wtAddr 3 u.val) = 0 := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ := exists_gomoryHu_program
  obtain ⟨y, steps, res, p, hruns, hhalt, htime, hpar, hroot, htree, hw0, hwt⟩ :=
    hprog (fun _ _ : Fin 3 => 0) 0 0 6 ⟨fun _ _ => rfl, fun _ => rfl⟩ (fun _ _ => le_rfl)
      (by decide) (by decide)
  have h0 : y.mem (parAddr 3 0) = (p 0).val := hpar 0
  refine ⟨R, C, pc, hC, prog, y, steps, res, p, hruns, hhalt, htime, htree,
    by rw [h0, hroot]; rfl, fun u => ?_⟩
  obtain rfl | hu0 := eq_or_ne u 0
  · exact hw0
  · have hup : u ≠ p u := (ne_self_of_isTree htree.isTree hroot hu0).symm
    have hmin : IsMinCutBetween (cutWeight fun _ _ : Fin 3 => 0) u (p u) {u} :=
      ⟨by simp, by simpa using Ne.symm hup, fun _ _ _ => by simp [cutWeight]⟩
    have h := (hwt u hu0).trans ((isMinCutBetween_cutWeight_iff _).mp hmin).2.2.symm
    simpa [cutWeight] using h

end WordRAM

end CslibFrontierTests.GomoryHu
