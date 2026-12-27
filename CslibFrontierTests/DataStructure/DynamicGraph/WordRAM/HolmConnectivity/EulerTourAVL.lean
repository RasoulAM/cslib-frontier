/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL

set_option linter.privateModule false

/-!
# Tests for Holm-de Lichtenberg-Thorup Dynamic Connectivity (Part 1/3: Spec, Arena, AVL Trees)

Concrete non-vacuity and boundary witnesses (abstract graph dynamics including parallel edges and
invalid-handle rejections, plus concrete `Memory.State` runs of `joinP_spec` including
height-imbalanced rotation, `findRootP_spec`, `findFlaggedP_spec`, `splitAtP_spec`,
`updateAncestorsP_spec`, and `join2P_spec`) for
`CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL`.
-/

namespace CslibFrontierTests.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL

open Cslib.DataStructure
open Cslib.DataStructure.DynamicGraph.HolmConnectivity

/-! ### 1. Concrete 4-Vertex Dynamic Graph Reachability Witnesses -/

/-- Empty 4-vertex graph with 4 edge handles. -/
private def g0 : ConnectivityState 4 4 := ConnectivityState.empty 4 4

/-- Insert edge `0` between vertices `0` and `1`. -/
private def g1 : ConnectivityState 4 4 := (connectivityStep g0 (.insertEdge 0 0 1)).1

/-- Insert edge `1` between vertices `1` and `2`. -/
private def g2 : ConnectivityState 4 4 := (connectivityStep g1 (.insertEdge 1 1 2)).1

/-- Insert edge `2` between vertices `2` and `3`, forming a 4-vertex path `0 — 1 — 2 — 3`. -/
private def g3 : ConnectivityState 4 4 := (connectivityStep g2 (.insertEdge 2 2 3)).1

/-- Delete bridge edge `1` (`(1, 2)`), splitting the path into `{0, 1}` and `{2, 3}`. -/
private def g4 : ConnectivityState 4 4 := (connectivityStep g3 (.deleteEdge 1)).1

/-- Insert replacement edge `3` (`(0, 3)`), reconnecting all four vertices. -/
private def g5 : ConnectivityState 4 4 := (connectivityStep g4 (.insertEdge 3 0 3)).1

/-- Concrete BFS reachability and admissibility checks across the 4-vertex dynamic sequence. -/
theorem test_dynamic_graph_sequence :
    reachBool g0 0 0 = true ∧
    reachBool g0 0 3 = false ∧
    reachBool g3 0 3 = true ∧
    reachBool g4 0 1 = true ∧
    reachBool g4 2 3 = true ∧
    reachBool g4 0 3 = false ∧
    reachBool g5 0 3 = true ∧
    reachBool g5 1 2 = true ∧
    ¬connectivityValid g0 (.insertEdge 0 1 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  simp [connectivityValid]

/-- Soundness/completeness witness linking `reachBool` to `ReachRel` on `g3` and `g4`. -/
theorem test_reachBool_bridge :
    ReachRel g3 0 3 ∧ ¬ReachRel g4 0 3 := by
  exact ⟨(reachBool_eq_true_iff g3 0 3).mp (by decide),
    fun h => by
      have ht := (reachBool_eq_true_iff g4 0 3).mpr h
      exact absurd ht (by decide)⟩

/-- Insert a parallel edge `(1, 0)` at handle `1` alongside handle `0` (`(0, 1)`). -/
private def gp2 : ConnectivityState 4 4 := (connectivityStep g1 (.insertEdge 1 1 0)).1

/-- Delete handle `0` while parallel handle `1` remains active. -/
private def gp3 : ConnectivityState 4 4 := (connectivityStep gp2 (.deleteEdge 0)).1

/-- Delete the second parallel handle `1`, disconnecting `0` and `1`. -/
private def gp4 : ConnectivityState 4 4 := (connectivityStep gp3 (.deleteEdge 1)).1

/-- Parallel-edge survival and invalid-handle boundary witnesses for `connectivityValid`:
inserting a parallel edge at a fresh handle is valid, deleting one parallel copy preserves
connectivity while deleting both disconnects `{0, 1}`, and inserting at an occupied handle or
deleting a free/already-deleted handle is rejected by `connectivityValid`. -/
theorem test_parallel_edges_and_invalid_handles :
    connectivityValid g1 (.insertEdge 1 1 0) ∧
    reachBool gp3 0 1 = true ∧
    ReachRel gp3 0 1 ∧
    reachBool gp4 0 1 = false ∧
    ¬ReachRel gp4 0 1 ∧
    ¬connectivityValid g0 (.insertEdge 0 0 0) ∧
    ¬connectivityValid g1 (.insertEdge 0 2 3) ∧
    ¬connectivityValid g0 (.deleteEdge 2) ∧
    ¬connectivityValid gp3 (.deleteEdge 0) := by
  refine ⟨⟨by decide, by decide⟩, by decide, (reachBool_eq_true_iff gp3 0 1).mp (by decide),
    by decide, fun h => absurd ((reachBool_eq_true_iff gp4 0 1).mpr h) (by decide),
    ?_, ?_, ?_, ?_⟩
  · simp [connectivityValid]
  · simp [connectivityValid, g1, g0, connectivityStep, ConnectivityState.empty]
  · simp [connectivityValid, g0, ConnectivityState.empty]
  · simp [connectivityValid, gp3, gp2, g1, g0, connectivityStep, ConnectivityState.empty]

/-! ### 2. Arena Layout and Balanced AVL Tree Witnesses -/

/-- Concrete space and layout offset checks at `n = 8`, `mCap = 16`, `base = 0`. -/
theorem test_arena_layout :
    holmSpace 8 16 = 1088 ∧
    nodeCount 8 = 25 ∧
    levelStride 8 = 183 ∧
    slotBase 0 8 = 748 ∧
    edgeBase 0 8 = 764 ∧
    edgeBase 0 8 + 10 * 16 ≤ 0 + holmSpace 8 16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    edgeBase_add_edges_le_space (base := 0) (n := 8) (mCap := 16)⟩

/-- Concrete balanced 4-node AVL tree witnessing `NodeTree.Balanced` and
`NodeTree.ht_le_two_log_add_five`. -/
private def sampleTree : NodeTree :=
  .node 2 (.node 1 .nil .nil) (.node 3 .nil (.node 4 .nil .nil))

theorem test_sample_avl_tree :
    sampleTree.Balanced ∧
    sampleTree.size = 4 ∧
    sampleTree.ht = 3 ∧
    sampleTree.ht ≤ 2 * Nat.log 2 sampleTree.size + 5 := by
  have hb : sampleTree.Balanced := by
    simp [sampleTree, NodeTree.Balanced, NodeTree.ht]
  exact ⟨hb, rfl, rfl, NodeTree.ht_le_two_log_add_five hb (by decide)⟩

/-! ### 3. Concrete `Memory.State` Execution Witnesses (`joinP`, `findRootP`, `findFlaggedP`,
`splitAtP`) -/

/-- Concrete level-0 memory array for `n = 2` (`levelBase 0 2 0 = 16`, `nodeCount 2 = 7`,
`levelStride 2 = 51`) containing two singleton AVL vertex trees `tA = {1}` (`ownMask = 2`) and
`tB = {2}` (`ownMask = 1`) plus isolated half-edge node `3` (`ownMask = 0`). -/
private def sampleMem : ℕ → ℕ
  | 38 => 1  -- height[1] = 1 (16 + 3 * 7 + 1)
  | 39 => 1  -- height[2] = 1 (16 + 3 * 7 + 2)
  | 45 => 1  -- sz[1] = 1     (16 + 4 * 7 + 1)
  | 46 => 1  -- sz[2] = 1     (16 + 4 * 7 + 2)
  | 52 => 2  -- mask[1] = 2   (16 + 5 * 7 + 1)
  | 53 => 1  -- mask[2] = 1   (16 + 5 * 7 + 2)
  | 59 => 2  -- ownMask[1] = 2 (16 + 6 * 7 + 1)
  | 60 => 1  -- ownMask[2] = 1 (16 + 6 * 7 + 2)
  | _ => 0

private def sampleState : Memory.State := ⟨sampleMem, levelBase 0 2 0 + levelStride 2⟩

private theorem sampleState_nilZero :
    (LevelMem.ofMem 2 0 0 sampleState.mem).NilZero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sampleState_own_le :
    ∀ i, (LevelMem.ofMem 2 0 0 sampleState.mem).ownMask i ≤ 3 := by
  intro i
  dsimp only [LevelMem.ofMem, levelBase, nodeCount, sampleState]
  by_cases hi : i < 3 * 2 + 1
  · simp only [hi, ↓reduceIte]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [hi, ↓reduceIte]
    exact Nat.zero_le 3

private theorem sampleState_matches_1 :
    (NodeTree.node 1 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 sampleState.mem) 0 := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

private theorem sampleState_matches_2 :
    (NodeTree.node 2 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 sampleState.mem) 0 := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

/-- Concrete non-vacuity chain instantiating `joinP_spec`, `findRootP_spec`, `findFlaggedP_spec`,
and `splitAtP_spec` on `sampleState` (`w = 64, n = 2`): joins `{1}` and `{2}` around `3` into a
balanced tree `t'` with inorder `[1, 3, 2]`, locates its root from `1`, locates the bit-`1`
flagged node `2`, and splits back at `3` into `[1]` and `[2]`. -/
theorem test_concrete_memory_specs :
    let pJoin := joinP ![levelBase 0 2 0, nodeCount 2, 2, 1, 3, 2]
    let s1 := (Memory.spec 64).clientState sampleState pJoin
    let r1 := (Memory.spec 64).clientResult sampleState pJoin
    Memory.Triple 64 sampleState pJoin 105 (fun res s' =>
      s'.frontier = sampleState.frontier ∧
      ∃ t' : NodeTree,
        t'.Balanced ∧ t'.inorder = [1, 3, 2] ∧ t'.root = res ∧
        t'.Matches 2 (LevelMem.ofMem 2 0 0 s'.mem) 0) ∧
    Memory.Triple 64 s1 (findRootP ![levelBase 0 2 0, nodeCount 2, 2, 1]) 3
      (fun res s' => s' = s1 ∧ res = r1) ∧
    Memory.Triple 64 s1 (findFlaggedP ![levelBase 0 2 0, nodeCount 2, 2, r1, 1]) 8
      (fun res s' => s' = s1 ∧ res = 2) ∧
    Memory.Triple 64 s1 (splitAtP ![levelBase 0 2 0, nodeCount 2, 2, 3]) 890
      (fun _ s2 =>
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.inorder = [1] ∧ Rf.inorder = [2] ∧
          Lf.Matches 2 (LevelMem.ofMem 2 0 0 s2.mem) 0 ∧
          Rf.Matches 2 (LevelMem.ofMem 2 0 0 s2.mem) 0) := by
  intro pJoin s1 r1
  have hJoin := joinP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (m := 3)
    (tA := .node 1 .nil .nil) (tB := .node 2 .nil .nil) (s := sampleState)
    (by decide) (by decide) sampleState_nilZero sampleState_own_le
    (by decide) (by decide)
    ⟨trivial, trivial, by decide, by decide⟩ ⟨trivial, trivial, by decide, by decide⟩
    (by decide) sampleState_matches_1 sampleState_matches_2
  obtain ⟨_, _, hfr1, hmod1, t', hbt', hin', hrt', _, hht', hmt'⟩ := Memory.triple_iff.mp hJoin
  have hin132 : t'.inorder = [1, 3, 2] := by
    simpa only [NodeTree.inorder, List.append_nil, List.nil_append, List.cons_append] using hin'
  have hht2 : t'.ht ≤ 2 := hht'
  have hS_lt : ∀ i ∈ [1, 3, 2], i < nodeCount 2 := by decide
  have h0_not : 0 ∉ ([1, 3, 2] : List ℕ) := by decide
  have hnil1 : (LevelMem.ofMem 2 0 0 s1.mem).NilZero :=
    hmod1.preserves_nilZero hS_lt h0_not sampleState_nilZero
  have hown1_eq : (LevelMem.ofMem 2 0 0 s1.mem).ownMask =
      (LevelMem.ofMem 2 0 0 sampleState.mem).ownMask :=
    hmod1.preserves_ownMask hS_lt
  have hown1 : ∀ i, (LevelMem.ofMem 2 0 0 s1.mem).ownMask i ≤ 3 := by
    rw [hown1_eq]
    exact sampleState_own_le
  have hfr1' : levelBase 0 2 0 + levelStride 2 ≤ s1.frontier := by
    change s1.frontier = sampleState.frontier at hfr1
    rw [hfr1]
    decide
  have hRoot := findRootP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (x := 1)
    hfr1' hmt' (by rw [hin132]; decide)
  have hagg_bit : ∀ u : NodeTree, ∀ own : ℕ → ℕ,
      (∃ y ∈ u.inorder, 0 < (own y &&& 1)) → 0 < (u.aggMask own &&& 1) := by
    intro u own
    induction u with
    | nil =>
      rintro ⟨_, h, _⟩
      cases h
    | node z l r ihl ihr =>
      rintro ⟨y, hy, hpos⟩
      simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hy
      simp only [NodeTree.aggMask]
      rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1]
      rcases hy with (hl | rfl) | hr
      · have h1 := ihl ⟨y, hl, hpos⟩
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 Nat.left_le_or) Nat.left_le_or
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpos Nat.right_le_or) Nat.left_le_or
      · exact Nat.lt_of_lt_of_le (ihr ⟨y, hr, hpos⟩) Nat.right_le_or
  have hmask1 : 0 < (t'.aggMask (LevelMem.ofMem 2 0 0 s1.mem).ownMask &&& 1) := by
    refine hagg_bit t' _ ⟨2, by rw [hin132]; decide, ?_⟩
    rw [hown1_eq]
    decide
  have hFlag := findFlaggedP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (bit := 1)
    hfr1' hnil1 hmt' hmask1
  have hSplit := splitAtP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (x := 3)
    hfr1' (by decide) hnil1 hown1 hbt' (by rw [hin132]; decide)
    (by rw [hin132]; decide) hmt'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hJoin.mono (by decide) (fun _ _ ⟨hfr, _, t, hb, hi, hr, _, _, hm⟩ =>
      ⟨hfr, t, hb, hi, hr, hm⟩)
  · exact hRoot.mono (by omega) (fun res s' ⟨hs, hr⟩ => ⟨hs, hr.trans hrt'⟩)
  · rw [hrt'] at hFlag
    refine hFlag.mono (by omega) (fun res s' ⟨hs, hmem, hbit⟩ => ⟨hs, ?_⟩)
    rw [hin132] at hmem
    rw [hown1_eq] at hbit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd hbit (by decide)
    · exact absurd hbit (by decide)
    · rfl
  · refine hSplit.mono (by omega)
      (fun _ s2 ⟨_, _, Lf, Rf, hbL, hbR, _, _, _, _, hin_sp, hmL, hmR⟩ => ?_)
    have hLR : Lf.inorder = [1] ∧ Rf.inorder = [2] := by
      rw [hin132] at hin_sp
      cases hL : Lf.inorder with
      | nil => simp [hL] at hin_sp
      | cons a lrest =>
        cases lrest with
        | nil =>
          rw [hL] at hin_sp
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hin_sp
          exact ⟨congrArg (fun x => [x]) hin_sp.1, hin_sp.2⟩
        | cons b lrest2 =>
          cases lrest2 with
          | nil => simp [hL] at hin_sp
          | cons c lrest3 => simp [hL] at hin_sp
    exact ⟨Lf, Rf, hbL, hbR, hLR.1, hLR.2, hmL, hmR⟩

/-! ### 4. Height-Imbalanced `joinP` Rotation, `updateAncestorsP`, and `join2P` Witnesses -/

/-- Any balanced `NodeTree` with inorder `[1, 2, 3]` must be `.node 2 (.node 1 .nil .nil)
(.node 3 .nil .nil)` (root `2`, height `2`). -/
private theorem balanced_inorder_123 {t : NodeTree} (hb : t.Balanced)
    (hin : t.inorder = [1, 2, 3]) :
    t = .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil) := by
  have hnil : ∀ u : NodeTree, u.inorder = [] → u = .nil := fun u hu => by
    cases u with
    | nil => rfl
    | node _ l r => simp [NodeTree.inorder] at hu
  have hsing : ∀ (u : NodeTree) (a : ℕ), u.inorder = [a] → u = .node a .nil .nil := fun u a hu => by
    cases u with
    | nil => simp [NodeTree.inorder] at hu
    | node x l r =>
      have hlen : l.inorder.length + (r.inorder.length + 1) = 1 := by
        simpa [NodeTree.inorder] using congrArg List.length hu
      have hl := hnil l (List.eq_nil_of_length_eq_zero (by omega))
      have hr := hnil r (List.eq_nil_of_length_eq_zero (by omega))
      subst hl hr
      simp only [NodeTree.inorder, List.nil_append, List.append_nil, List.cons.injEq,
        and_true] at hu
      rw [hu]
  cases t with
  | nil => simp [NodeTree.inorder] at hin
  | node x l r =>
    have hlen : l.inorder.length + (r.inorder.length + 1) = 3 := by
      simpa [NodeTree.inorder] using congrArg List.length hin
    rcases hb with ⟨_, _, hlr, hrl⟩
    have hcases : l.inorder.length = 0 ∨ l.inorder.length = 1 ∨ l.inorder.length = 2 := by omega
    rcases hcases with hl0 | hl1 | hl2
    · have hl := hnil l (List.eq_nil_of_length_eq_zero hl0)
      subst hl
      have hr2 : r.size = 2 := by rw [r.size_eq_length_inorder]; omega
      cases r with
      | nil => simp [NodeTree.size] at hr2
      | node _ rl rr =>
        simp only [NodeTree.ht] at hrl
        have hht : 1 ≤ max rl.ht rr.ht := by
          cases rl <;> cases rr <;> simp [NodeTree.size, NodeTree.ht] at hr2 ⊢
        omega
    · have hri : r.inorder.length = 1 := by omega
      cases hli : l.inorder with
      | nil => simp [hli] at hl1
      | cons a rest =>
        rw [hli, List.length_cons] at hl1
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        have hl := hsing l a hli
        cases hre : r.inorder with
        | nil => simp [hre] at hri
        | cons b rest' =>
          rw [hre, List.length_cons] at hri
          have hrest' : rest' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hrest'
          have hr := hsing r b hre
          subst hl hr
          simp only [NodeTree.inorder, List.nil_append, List.append_nil, List.cons_append,
            List.cons.injEq, and_true] at hin
          rcases hin with ⟨rfl, rfl, rfl⟩
          rfl
    · have hr := hnil r (List.eq_nil_of_length_eq_zero (by omega))
      subst hr
      have hl2' : l.size = 2 := by rw [l.size_eq_length_inorder]; omega
      cases l with
      | nil => simp [NodeTree.size] at hl2'
      | node _ ll lr =>
        simp only [NodeTree.ht] at hlr
        have hht : 1 ≤ max ll.ht lr.ht := by
          cases ll <;> cases lr <;> simp [NodeTree.size, NodeTree.ht] at hl2' ⊢
        omega

/-- Concrete level-0 memory (`n = 2`, `levelBase 0 2 0 = 16`, `nodeCount 2 = 7`) storing:
* height-2 tree `tA = .node 1 .nil (.node 2 .nil .nil)` (`ownMask[1] = 1`, `ownMask[2] = 0`),
* isolated pivot node `3` (`ownMask[3] = 0`), and
* disjoint singleton tree `tC = .node 4 .nil .nil` (`ownMask[4] = 2`, `sz[4] = 0`). -/
private def rotMem : ℕ → ℕ
  | 24 => 2  -- right[1] = 2   (16 + 1 * 7 + 1)
  | 32 => 1  -- parent[2] = 1  (16 + 2 * 7 + 2)
  | 38 => 2  -- height[1] = 2  (16 + 3 * 7 + 1)
  | 39 => 1  -- height[2] = 1  (16 + 3 * 7 + 2)
  | 41 => 1  -- height[4] = 1  (16 + 3 * 7 + 4)
  | 45 => 2  -- sz[1] = 2      (16 + 4 * 7 + 1)
  | 46 => 1  -- sz[2] = 1      (16 + 4 * 7 + 2)
  | 52 => 1  -- mask[1] = 1    (16 + 5 * 7 + 1)
  | 55 => 2  -- mask[4] = 2    (16 + 5 * 7 + 4)
  | 59 => 1  -- ownMask[1] = 1 (16 + 6 * 7 + 1)
  | 62 => 2  -- ownMask[4] = 2 (16 + 6 * 7 + 4)
  | _ => 0

private def rotState : Memory.State := ⟨rotMem, levelBase 0 2 0 + levelStride 2⟩

private theorem rotState_nilZero :
    (LevelMem.ofMem 2 0 0 rotState.mem).NilZero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rotState_own_le :
    ∀ i, (LevelMem.ofMem 2 0 0 rotState.mem).ownMask i ≤ 3 := by
  intro i
  dsimp only [LevelMem.ofMem, levelBase, nodeCount, rotState]
  by_cases hi : i < 3 * 2 + 1
  · simp only [hi, ↓reduceIte]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [hi, ↓reduceIte]
    exact Nat.zero_le 3

private theorem rotState_matches_tA :
    (NodeTree.node 1 .nil (.node 2 .nil .nil)).Matches 2
      (LevelMem.ofMem 2 0 0 rotState.mem) 0 :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
    ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩⟩

private theorem rotState_matches_tC :
    (NodeTree.node 4 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 rotState.mem) 0 :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

/-- Balanced 3-node tree `[1, 2, 3]` resulting from the RL rotation in `joinP`. -/
private def rotTree123 : NodeTree :=
  .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)

/-- Concrete height-imbalanced `joinP` program joining `tA = [1, 2]` and `.nil` around `3`. -/
private abbrev rotJoinP : Memory.Prog ℕ :=
  joinP ![levelBase 0 2 0, nodeCount 2, 2, 1, 3, 0]

/-- Post-`joinP` memory state on `rotState`. -/
private abbrev rotS1 : Memory.State :=
  (Memory.spec 64).clientState rotState rotJoinP

/-- Stage 1 of the rotation/refresh/join2 chain: height-imbalanced `joinP` on `tA = [1, 2]`
(`ht = 2`) and `.nil` (`ht = 0`) around `3`, producing `rotTree123` (root `2`) while preserving
disjoint `tC = [4]`. -/
private theorem rot_join_stage :
    Memory.Triple 64 rotState rotJoinP 315 (fun res s' =>
      res = 2 ∧ rotTree123.Matches 2 (LevelMem.ofMem 2 0 0 s'.mem) 0) ∧
    levelBase 0 2 0 + levelStride 2 ≤ rotS1.frontier ∧
    (LevelMem.ofMem 2 0 0 rotS1.mem).NilZero ∧
    (LevelMem.ofMem 2 0 0 rotS1.mem).ownMask = (LevelMem.ofMem 2 0 0 rotState.mem).ownMask ∧
    rotTree123.Matches 2 (LevelMem.ofMem 2 0 0 rotS1.mem) 0 ∧
    (NodeTree.node 4 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 rotS1.mem) 0 := by
  have hJoin := joinP_spec (w := 64) (base := 0) (n := 2) (ℓ := 0) (m := 3)
    (tA := .node 1 .nil (.node 2 .nil .nil)) (tB := .nil) (s := rotState)
    (by decide) (by decide) rotState_nilZero rotState_own_le (by decide) (by decide)
    ⟨trivial, ⟨trivial, trivial, by decide, by decide⟩, by decide, by decide⟩ trivial
    (by decide) rotState_matches_tA trivial
  have hpEq : joinP ![levelBase 0 2 0, nodeCount 2, 2,
      (NodeTree.node 1 .nil (.node 2 .nil .nil)).root, 3, NodeTree.nil.root] = rotJoinP := rfl
  rw [hpEq] at hJoin
  obtain ⟨_, _, hfr1, hmod1, t1, hbt1, hin1, _, _, _, hmt1⟩ := Memory.triple_iff.mp hJoin
  have ht1_eq : t1 = rotTree123 := balanced_inorder_123 hbt1 (by
    simpa only [NodeTree.inorder, List.append_nil, List.nil_append, List.cons_append] using hin1)
  subst ht1_eq
  have hS_lt : ∀ i ∈ ([1, 2, 3] : List ℕ), i < nodeCount 2 := by decide
  have hmod1' : OnlyModNodes 0 2 0 [1, 2, 3] rotState.mem rotS1.mem := by
    simpa only [NodeTree.inorder, List.append_nil, List.nil_append, List.cons_append] using hmod1
  refine ⟨?_, ?_, hmod1'.preserves_nilZero hS_lt (by decide) rotState_nilZero,
    hmod1'.preserves_ownMask hS_lt, hmt1,
    hmod1'.preserves_tree hS_lt (by decide) rotState_matches_tC⟩
  · exact hJoin.mono (by decide) fun _ _ ⟨_, _, t, hb, hi, hr, _, _, hm⟩ => by
      have ht := balanced_inorder_123 hb (by
        simpa only [NodeTree.inorder, List.append_nil, List.nil_append, List.cons_append] using hi)
      subst ht
      exact ⟨hr.symm, hm⟩
  · change rotS1.frontier = rotState.frontier at hfr1
    rw [hfr1]
    decide

/-- Concrete height-imbalanced `joinP` (triggering right-spine descent and double RL rotation),
`updateAncestorsP` (exercising the tightened `Fits 2 3` word-width bound at `w = 2`), and `join2P`
execution chain on `rotState`:
1. `joinP` joins `tA = [1, 2]` (`ht = 2`) and `.nil` (`ht = 0`) around `3`, producing the unique
   balanced tree `.node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)` with rotated root `2`;
2. flipping `ownMask[3] := 2` and running `updateAncestorsP` from `3` at `w = 2` refreshes root
   `2`'s cached aggregate mask to `1 ||| 0 ||| 2 = 3`;
3. `join2P` concatenates `[1, 2, 3]` and disjoint `[4]` (without a pivot node) into a balanced
   4-node AVL tree with inorder `[1, 2, 3, 4]`. -/
theorem test_imbalanced_join_updateAncestors_join2 :
    let s1' : Memory.State :=
      ⟨Function.update rotS1.mem (levelBase 0 2 0 + 6 * nodeCount 2 + 3) 2, rotS1.frontier⟩
    let pUpd := updateAncestorsP ![levelBase 0 2 0, nodeCount 2, 2, 3]
    let s2 := (Memory.spec 2).clientState s1' pUpd
    let pJoin2 := join2P ![levelBase 0 2 0, nodeCount 2, 2, 2, 4]
    Memory.Triple 64 rotState rotJoinP 315 (fun res s' =>
      res = 2 ∧ rotTree123.Matches 2 (LevelMem.ofMem 2 0 0 s'.mem) 0) ∧
    Memory.Triple 2 s1' pUpd 14 (fun _ s' =>
      (LevelMem.ofMem 2 0 0 s'.mem).mask 2 = 3 ∧
      rotTree123.Matches 2 (LevelMem.ofMem 2 0 0 s'.mem) 0) ∧
    Memory.Triple 64 s2 pJoin2 2220 (fun res s3 =>
      ∃ t3 : NodeTree,
        t3.Balanced ∧ t3.inorder = [1, 2, 3, 4] ∧ t3.root = res ∧
        t3.Matches 2 (LevelMem.ofMem 2 0 0 s3.mem) 0) := by
  intro s1' pUpd s2 pJoin2
  obtain ⟨hJoin, hfr1, hnil1, hown1_eq, hmt1, hmtC1⟩ := rot_join_stage
  have hS_lt : ∀ i ∈ ([1, 2, 3] : List ℕ), i < nodeCount 2 := by decide
  have hof1' : LevelMem.ofMem 2 0 0 s1'.mem = (LevelMem.ofMem 2 0 0 rotS1.mem).setF 6 3 2 :=
    LevelMem.ofMem_update_field (by decide) (by decide)
  have hnil1' : (LevelMem.ofMem 2 0 0 s1'.mem).NilZero := by
    rw [hof1']
    exact ⟨hnil1.left0, hnil1.right0, hnil1.parent0, hnil1.height0, hnil1.sz0, hnil1.mask0,
      by simp [LevelMem.setF, hnil1.ownMask0]⟩
  have hown1' : ∀ i, (LevelMem.ofMem 2 0 0 s1'.mem).ownMask i ≤ 3 := fun i => by
    rw [hof1']
    dsimp only [LevelMem.setF]
    split_ifs
    · decide
    · rw [hown1_eq]
      exact rotState_own_le i
  have hUpd := updateAncestorsP_spec (w := 2) (base := 0) (n := 2) (ℓ := 0) (x := 3)
    (t := rotTree123) (s := s1') hfr1 (by decide) hnil1' hown1' (by decide) (by decide) hmt1
    (fun i => by rw [hof1']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun i hne => by rw [hof1']; simp [LevelMem.setF, hne])
  obtain ⟨_, _, hfr2, hmod2, hmt2⟩ := Memory.triple_iff.mp hUpd
  have hmtC1' : (NodeTree.node 4 .nil .nil).Matches 2 (LevelMem.ofMem 2 0 0 s1'.mem) 0 := by
    rw [hof1']
    refine NodeTree.Matches.congr (fun i hi => ?_) hmtC1
    have hne : i ≠ 3 := by simp [NodeTree.inorder] at hi; omega
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [LevelMem.setF, hne]⟩
  have hmtC2 := hmod2.preserves_tree hS_lt (by decide) hmtC1'
  have hnil2 := hmod2.preserves_nilZero hS_lt (by decide) hnil1'
  have hown2 : ∀ i, (LevelMem.ofMem 2 0 0 s2.mem).ownMask i ≤ 3 := by
    rw [hmod2.preserves_ownMask hS_lt]
    exact hown1'
  have hfr2' : levelBase 0 2 0 + levelStride 2 ≤ s2.frontier := by
    change s2.frontier = s1'.frontier at hfr2
    rw [hfr2]
    exact hfr1
  have hJoin2 := join2P_spec (w := 64) (base := 0) (n := 2) (ℓ := 0)
    (tA := rotTree123) (tB := .node 4 .nil .nil) (s := s2) hfr2' (by decide) hnil2 hown2
    ⟨⟨trivial, trivial, by decide, by decide⟩, ⟨trivial, trivial, by decide, by decide⟩,
      by decide, by decide⟩
    ⟨trivial, trivial, by decide, by decide⟩ (by decide) hmt2 hmtC2
  refine ⟨hJoin, ?_, ?_⟩
  · refine hUpd.mono (by decide) fun _ s' ⟨_, hmod', hm'⟩ => ⟨?_, hm'⟩
    rw [hm'.mask_eq, hmod'.preserves_ownMask hS_lt, hof1']
    simp only [NodeTree.aggMask, LevelMem.setF, hown1_eq]
    decide
  · exact hJoin2.mono (by decide) fun _ _ ⟨_, _, t3, hb3, hin3, hr3, _, hm3⟩ =>
      ⟨t3, hb3, hin3, hr3, hm3⟩

end CslibFrontierTests.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL
