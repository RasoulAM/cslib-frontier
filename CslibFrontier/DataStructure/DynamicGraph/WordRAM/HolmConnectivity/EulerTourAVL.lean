/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Spec
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.NodeTree
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Queries
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Join
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Split

/-!
# Holm–de Lichtenberg–Thorup Dynamic Connectivity (Part 1/3): Spec, Arena, and AVL Euler-Tour Trees

Re-export facade for Part 1 of 3 in the Word-RAM formalization of Holm, de Lichtenberg, and
Thorup's deterministic fully dynamic undirected graph connectivity algorithm
[HolmDeLichtenbergThorup2001] (with amortized hierarchy accounting following [CLRS2009], in the
context of the `Ω(log n)` cell-probe lower bound for dynamic connectivity
[PatrascuDemaine2006]). Parts 2-3 build the Euler-tour forest, level promotion, and full Word-RAM
realization atop the primitives proved here, organized into cohesive submodules:

1. **Abstract Dynamic Connectivity Specification (`EulerTourAVL.Spec`):** `ConnectivityState`,
   `ConnectivityOp`, `connectivityValid`, computable BFS reachability `reachBool` with
   soundness/completeness (`reachBool_eq_true_iff`), `connectivityStep`, `connectivitySpec`, and
   `holmSpace`.
2. **Pure AVL Trees & Height/Halving Bounds (`EulerTourAVL.NodeTree`):** `NodeTree`, height
   balance `NodeTree.Balanced`, Fibonacci size bounds (`NodeTree.ht_le_two_log_add_five`,
   `NodeTree.ht_le_four_of_size_le_nine`, `hlt_binary_halving`, `hlt_level_succ_le_log2`).
3. **Flat Word-RAM Arena & Framing (`EulerTourAVL.Arena`):** `LevelMem`, `LevelMem.NilZero`,
   `NodeTree.Matches`, `OnlyModNodes`, and layout offsets (`nodeCount`, `levelStride`,
   `levelBase`, `slotBase`, `edgeBase`).
4. **Tree Queries & Ancestor Refresh (`EulerTourAVL.Queries`):** `findRootP`, `findFlaggedP`,
   `updateAncestorsP`, and their canonical `Memory.Triple` specifications.
5. **Height-Linear AVL Join (`EulerTourAVL.Join`):** `joinP` and `joinP_spec`.
6. **Height-Linear AVL Split & Two-Way Join (`EulerTourAVL.Split`):** `splitAtP`, `join2P`,
   `splitAtP_spec`, and `join2P_spec`.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ConnectivityState`,
  `ConnectivityOp`, `connectivityValid`, `reachBool`, `connectivityStep`, `connectivitySpec`,
  `holmSpace`: handle-addressed fully dynamic undirected connectivity specification and space
  footprint.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree`, `LevelMem`, `OnlyModNodes`:
  augmented AVL Euler-tour tree model, level memory view, and level-scoped framing predicate.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.reachBool_eq_true_iff`: computable BFS
  matches undirected graph reachability.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_two_log_add_five`:
  height of every balanced AVL tree is `O(log |T|)`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec`, `findFlaggedP_spec`,
  `updateAncestorsP_spec`, `joinP_spec`, `splitAtP_spec`, `join2P_spec`: verified height-linear
  (and hence `O(log n)` for balanced trees via `NodeTree.ht_le_two_log_add_five`) AVL Euler-tour
  primitives over `Memory.Prog` in canonical `Memory.Triple` form.

## Implementation notes

Internal verification helpers (`EulerTourAVL.Core` for zippers, `ProgSpec`, `ParentLink`,
`ParPreserved`, and `JoinAscInv`; `EulerTourAVL.Rebalance` for `recomputeNodeP`, rotations, and
`rebalanceP`) are imported privately by the operation submodules and intentionally omitted from
this public facade.

## References

* [J. Holm, K. de Lichtenberg, and M. Thorup, *Poly-Logarithmic Deterministic Fully-Dynamic
  Algorithms for Connectivity, Minimum Spanning Tree, 2-Edge, and Biconnectivity*, J. ACM
  48(4):723–760, 2001][HolmDeLichtenbergThorup2001]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009][CLRS2009]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*,
  SIAM J. Comput. 35(4):932–963, 2006][PatrascuDemaine2006]
-/
