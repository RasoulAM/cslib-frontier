/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.Approx
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BoundedSeparator
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph.FinGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Native Multi-Tape TM FPT Certification of the Treewidth 4-Approximation

Certifies the Robertson-Seymour / Cygan et al. Section 7.6.2 treewidth 4-approximation algorithm
(`CslibFrontier.Algorithms.Lean.TreeDecomposition.Approx`) in the native multi-tape Turing machine
parameterized complexity framework (`Cslib.Complexity.ComputableInFPTTime`) on general encoded
graphs (`Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`), without requiring a pre-supplied
tree decomposition or treewidth bound on the input.

## Overview

1. **Encodings (`encTreeBagNode`, `encRootedTreeList`):** framed structure encodings for flat
   rooted tree decompositions with documented wire layouts and inline encoded-word witnesses;
   internal polytime subroutine input wrappers are kept `private` under
   `Cslib.Complexity.TreewidthApprox`.
2. **Graph bridge (`Graph.treewidth_finGraph`, `Graph.adjEncodes_adjBits`,
   `findApproxTreeDecomp`):** builds on `Cslib.Complexity.Graph.finGraph` and `Graph.adjBits`
   (`CslibFrontier.Computability.Complexity.Problems.Graph.FinGraph`) to preserve treewidth and
   run `twApproxWithBudget` for `k = 0, 1, ...` with budget `16 * 8 ^ k = 2 ^ (3 * k + 4)`.
3. **Internal polynomial-time subroutines (`TreewidthApprox`):** privately certifies
   `boundedMinSeparator` and `twApproxWithBudget` in `Turing.MultiTapeTM.ComputableInPolyTime`
   for unary `k` and `maskLimit`.
4. **Native FPT certification (`computableInFPTTime_findApproxTreeDecomp`):** wraps the outer
   loop `k = 0, 1, ..., r₀ ≤ G.induced.treewidth` in `exists_computableInTimeAndSpace_iterateWhile`.

## Main definitions and results

* `Cslib.Complexity.encTreeBagNode`, `Cslib.Complexity.encRootedTreeList`: framed binary encodings
  of `TreeBagNode` and `RootedTreeList`.
* `Cslib.Complexity.Graph.treewidth_finGraph`, `Cslib.Complexity.Graph.adjEncodes_adjBits`,
  `Cslib.Complexity.findApproxTreeDecomp`: treewidth preservation, adjacency-bitvector encoding
  soundness, and computable treewidth 4-approximation on encoded graphs.
* `Cslib.Complexity.findApproxTreeDecomp_spec`, `Cslib.Complexity.findApproxTreeDecompRooted`,
  `Cslib.Complexity.findApproxTreeDecompRooted_bag`,
  `Cslib.Complexity.findApproxTreeDecompRooted_parent`,
  `Cslib.Complexity.width_findApproxTreeDecompRooted_eq`,
  `Cslib.Complexity.width_findApproxTreeDecompRooted_le`: validity, sealed-body `.bag`/`.parent`
  equations, width `≤ 4 * tw(G) + 4`, and node bound `≤ 2 * |V| + 1`.
* `Cslib.Complexity.computableInFPTTime_findApproxTreeDecomp`: `findApproxTreeDecomp` is in
  `ComputableInFPTTime` on multi-tape Turing machines parameterized by `G.induced.treewidth`.

## References

* [N. Robertson and P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [J. Flum and M. Grohe, *Parameterized Complexity Theory*, Section 11.2][FlumGrohe2006]
  (*Computing Tree Decompositions*; full Chapter 11 is publisher-paywalled, with TOC and preview
  inspected only, so internal theorem numbers are omitted)
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*, Section 7.6.2][CyganEtAl2015]
  (*An FPT approximation algorithm for treewidth*; full Chapter 7 is publisher-paywalled, with TOC
  and preview inspected only, so internal theorem and lemma numbers are omitted)
* Direct in-repo imports with collaborator authorship:
  Christian Reitwiessner (`CslibFrontier.Computability.Complexity.Parameterized`,
  `PolyTime.Captured`, `PolyTime.FoldBounds`, `Internal.PolyTimeTermination`,
  `ResourceBounds.Polynomial.Automation`, `CslibFrontier.Foundations.Data.List.Lookup`,
  `CslibFrontier.Foundations.Data.List.RowMajor`, `CslibFrontier.Tactic.EncLen`,
  `CslibFrontier.Tactic.PolyTime`), Erik Demaine (`CslibFrontier.Foundations.Data.List.RowMajor`,
  `ResourceBounds.Polynomial.Automation`), Chris Wood (`PolyTime.OptionBind`), Karn Seth
  (`CslibFrontier.Tactic.PolyTime`), Vincent Liew (`PolyTime.FoldBounds`,
  `CslibFrontier.Foundations.Data.List.RowMajor`), Matthew Doty and ryananderson60
  (`CslibFrontier.Foundations.Data.List.Lookup`), alongside Samuel Schlesinger across these and
  all remaining direct imports.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.TreeDecomposition

/-! ### Section 1: Structure encodings for flat rooted tree decompositions -/

/-- Encoding of a `TreeBagNode` as the framed pair `(parent, bag)`, where `parent` is a
little-endian binary natural (`encNat`) and `bag` is a framed list of little-endian binary vertex
indices (`encList encNat`). -/
enc_structure encTreeBagNode : TreeBagNode where
  parent : encNat,
  bag : (encList encNat)

attribute [fun_prop] encTreeBagNode_parent_polyTime encTreeBagNode_bag_polyTime
  encTreeBagNode_mk_polyTime

/-- Encoding of a `RootedTreeList` as the framed 1-tuple of its pre-order node list under
`encList encTreeBagNode`, where each node encodes `(parent : encNat, bag : encList encNat)`. -/
enc_structure encRootedTreeList : RootedTreeList where
  nodes : (encList encTreeBagNode)

attribute [fun_prop] encRootedTreeList_nodes_polyTime encRootedTreeList_mk_polyTime

/-- Encoded-word witness for `encTreeBagNode` on the empty root `(0, [])`. -/
private example : encTreeBagNode { parent := 0, bag := [] } = [false] := rfl

/-- Encoded-word witness for `encRootedTreeList` on a single empty root node. -/
private example :
    encRootedTreeList { nodes := [{ parent := 0, bag := [] }] } = [true, false, false] := rfl

/-! ### Section 2: Graph bridge and computable treewidth 4-approximation -/

namespace Graph

@[simp, scoped grind =]
theorem treewidth_finGraph (G : Graph) : G.finGraph.treewidth = G.induced.treewidth :=
  G.finGraphIso.treewidth_eq

/-- `G.adjBits` faithfully encodes the adjacency relation of `G.finGraph`. -/
theorem adjEncodes_adjBits (G : Graph) : AdjEncodes G.finGraph G.adjBits := by
  intro i j
  have hpos := List.getElem?_flatMap_mul_add G.distinctVertices
    (fun u => G.distinctVertices.map fun v => G.adjBool u v) G.distinctVertices.length
    (fun _ _ => List.length_map _) i.isLt j.isLt
  simp only [adjAt, adjBits, List.getD_eq_getElem?_getD, hpos, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.map_some,
    Option.getD_some, adjBool_eq_true_iff, finGraph_adj, induced_adj, vertexEquiv_apply]

end Graph

/-- Fuel-bounded search over target width `k = 0, 1, ...` scaling bipartition budget by `8` each
round (`maskLimit = 16 * 8 ^ k = 2 ^ (3 * k + 4)`). -/
@[expose] def findApproxTreeDecompAux (n : ℕ) (adj : List Bool) :
    ℕ → ℕ → ℕ → RootedTreeList
  | 0, _, _ => { nodes := [{ parent := 0, bag := [] }] }
  | fuel + 1, k, maskLimit =>
    match twApproxWithBudget n adj k maskLimit with
    | some R => R
    | none => findApproxTreeDecompAux n adj fuel (k + 1) (8 * maskLimit)

/-- Computable treewidth 4-approximation on an arbitrary `Cslib.Complexity.Graph`: tries
`k = 0, 1, ..., G.distinctVertices.length` with bipartition budget `2 ^ (3 * k + 4)` and returns
the first certified flat rooted tree decomposition. -/
@[expose] def findApproxTreeDecomp (G : Graph) : RootedTreeList :=
  findApproxTreeDecompAux G.distinctVertices.length G.adjBits (G.distinctVertices.length + 1) 0 16

private theorem two_pow_three_mul_add_four (k : ℕ) : 16 * 8 ^ k = 2 ^ (3 * k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (16 * 8 ^ k) 8, ih]
    have : 3 * (k + 1) + 4 = (3 * k + 4) + 3 := by omega
    rw [this, pow_add]
    ring

private theorem findApproxTreeDecompAux_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjEncodes G adj) (fuel k : ℕ) (hk_le : k ≤ G.treewidth) (hk : G.treewidth < k + fuel) :
    ∃ r, k ≤ r ∧ r ≤ G.treewidth ∧
      (∀ j, k ≤ j → j < r → twApproxWithBudget n adj j (16 * 8 ^ j) = none) ∧
      twApproxWithBudget n adj r (16 * 8 ^ r) =
        some (findApproxTreeDecompAux n adj fuel k (16 * 8 ^ k)) := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold findApproxTreeDecompAux
    cases h : twApproxWithBudget n adj k (16 * 8 ^ k) with
    | some R => exact ⟨k, le_rfl, hk_le, fun _ h1 h2 => by omega, h⟩
    | none =>
      have hne : k ≠ G.treewidth := by
        intro heq
        have hsome := twApproxWithBudget_complete hadj (k := k) (le_of_eq heq.symm)
          (le_of_eq (two_pow_three_mul_add_four k).symm)
        rw [h] at hsome
        simp at hsome
      have hmul : 8 * (16 * 8 ^ k) = 16 * 8 ^ (k + 1) := by
        rw [pow_succ]
        ring
      rw [hmul]
      obtain ⟨r, hkr, hrg, hnone, hsome⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨r, by omega, hrg, fun j hj1 hj2 => ?_, hsome⟩
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact h
      · exact hnone j hlt hj2

/-- Existence of the first successful target width `r ≤ G.induced.treewidth` matched by
`findApproxTreeDecomp G`. -/
private theorem findApproxTreeDecomp_first_hit (G : Graph) :
    ∃ r ≤ G.induced.treewidth,
      (∀ j < r, twApproxWithBudget G.distinctVertices.length G.adjBits j (16 * 8 ^ j) = none) ∧
      twApproxWithBudget G.distinctVertices.length G.adjBits r (16 * 8 ^ r) =
        some (findApproxTreeDecomp G) := by
  have hlt : G.finGraph.treewidth < 0 + (G.distinctVertices.length + 1) := by
    have hcard := SimpleGraph.treewidth_le_card (G := G.finGraph)
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨r, _, hrg, hnone, hsome⟩ := findApproxTreeDecompAux_spec (Graph.adjEncodes_adjBits G)
    (G.distinctVertices.length + 1) 0 (Nat.zero_le _) hlt
  exact ⟨r, G.treewidth_finGraph ▸ hrg, fun j hj => hnone j (Nat.zero_le j) hj, hsome⟩

/-- Soundness, width (`≤ 4 * tw + 4`), and node count (`≤ 2 * |V| + 1`) of
`findApproxTreeDecomp`. -/
theorem findApproxTreeDecomp_spec (G : Graph) :
    (findApproxTreeDecomp G).Valid G.finGraph ∧
      (findApproxTreeDecomp G).width ≤ 4 * G.induced.treewidth + 4 ∧
      (findApproxTreeDecomp G).nodes.length ≤ 2 * G.distinctVertices.length + 1 := by
  obtain ⟨r, hr, -, hsome⟩ := findApproxTreeDecomp_first_hit G
  obtain ⟨hv, hw, hl⟩ := twApproxWithBudget_sound (Graph.adjEncodes_adjBits G) hsome
  exact ⟨hv, hw.trans (by omega), hl⟩

/-- Transport `findApproxTreeDecomp G` along `G.finGraphIso` to `G.induced`. -/
def findApproxTreeDecompRooted (G : Graph) :
    G.induced.RootedTreeDecomposition ((findApproxTreeDecomp G).nodes.length - 1) :=
  let h := (findApproxTreeDecomp_spec G).1
  let R := (findApproxTreeDecomp G).toRootedTreeDecomposition G.finGraph h
  { parent := R.parent
    parent_zero := R.parent_zero
    parent_lt := R.parent_lt
    bag := fun i => (R.bag i).map G.vertexEquiv.toEmbedding
    exists_mem_bag := fun v =>
      let ⟨i, hi⟩ := R.exists_mem_bag (G.vertexEquiv.symm v)
      ⟨i, Finset.mem_map.mpr ⟨G.vertexEquiv.symm v, hi, Equiv.apply_symm_apply _ v⟩⟩
    exists_adj_mem_bag := fun u v huv =>
      let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (u := G.vertexEquiv.symm u)
        (v := G.vertexEquiv.symm v) (by simpa [Graph.finGraph_adj] using huv)
      ⟨i, Finset.mem_map.mpr ⟨_, hu, Equiv.apply_symm_apply _ u⟩,
        Finset.mem_map.mpr ⟨_, hv, Equiv.apply_symm_apply _ v⟩⟩
    top_unique := fun v i j hi hit hj hjt =>
      R.top_unique (G.vertexEquiv.symm v) i j
        (by simpa [Finset.mem_map] using hi)
        (hit.imp id fun hn hm => hn (Finset.mem_map.mpr ⟨_, hm, Equiv.apply_symm_apply _ v⟩))
        (by simpa [Finset.mem_map] using hj)
        (hjt.imp id fun hn hm => hn (Finset.mem_map.mpr ⟨_, hm, Equiv.apply_symm_apply _ v⟩)) }

/-- The bag of node `i` in `findApproxTreeDecompRooted G` is the image of the flat bag
`(findApproxTreeDecomp G).bagFinset G.distinctVertices.length i.val` under `G.vertexEquiv`. -/
@[simp, scoped grind =]
theorem findApproxTreeDecompRooted_bag (G : Graph)
    (i : Fin ((findApproxTreeDecomp G).nodes.length - 1 + 1)) :
    (findApproxTreeDecompRooted G).bag i =
      ((findApproxTreeDecomp G).bagFinset G.distinctVertices.length i.val).map
        G.vertexEquiv.toEmbedding := by
  simp [findApproxTreeDecompRooted]

/-- The parent of node `i` in `findApproxTreeDecompRooted G` has index
`((findApproxTreeDecomp G).nodes.getD i.val default).parent`. -/
@[simp, scoped grind =]
theorem findApproxTreeDecompRooted_parent (G : Graph)
    (i : Fin ((findApproxTreeDecomp G).nodes.length - 1 + 1)) :
    ((findApproxTreeDecompRooted G).parent i).val =
      ((findApproxTreeDecomp G).nodes.getD i.val default).parent := by
  simp [findApproxTreeDecompRooted]

/-- `findApproxTreeDecompRooted G` has the same width as `findApproxTreeDecomp G`. -/
@[simp, scoped grind =]
theorem width_findApproxTreeDecompRooted_eq (G : Graph) :
    (findApproxTreeDecompRooted G).width = (findApproxTreeDecomp G).width := by
  have hspec := findApproxTreeDecomp_spec G
  rw [← RootedTreeList.width_toRootedTreeDecomposition G.finGraph hspec.1]
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
    intro i
    rw [findApproxTreeDecompRooted_bag, Finset.card_map,
      ← RootedTreeList.toRootedTreeDecomposition_bag G.finGraph hspec.1 i]
    exact SimpleGraph.RootedTreeDecomposition.card_bag_le _ i
  · rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
    intro i
    have hcard := SimpleGraph.RootedTreeDecomposition.card_bag_le
      (findApproxTreeDecompRooted G) i
    rwa [findApproxTreeDecompRooted_bag, Finset.card_map,
      ← RootedTreeList.toRootedTreeDecomposition_bag G.finGraph hspec.1 i] at hcard

/-- `findApproxTreeDecompRooted G` has width at most `4 * G.induced.treewidth + 4`. -/
theorem width_findApproxTreeDecompRooted_le (G : Graph) :
    (findApproxTreeDecompRooted G).width ≤ 4 * G.induced.treewidth + 4 := by
  rw [width_findApproxTreeDecompRooted_eq]
  exact (findApproxTreeDecomp_spec G).2.1

/-- Boundary witness on the empty graph. -/
private example :
    findApproxTreeDecomp { vertices := [], edges := [] } =
      { nodes := [{ parent := 0, bag := [] }] } :=
  rfl

/-- Boundary witness on the 3-vertex path `0 - 1 - 2`. -/
private example :
    let G : Graph := { vertices := [0, 1, 2], edges := [(0, 1), (1, 2)] }
    (findApproxTreeDecomp G).width ≤ 4 ∧ (findApproxTreeDecomp G).nodes.length ≤ 7 := by
  decide

/-- Boundary witness on `K_4`. -/
private example :
    let G : Graph :=
      { vertices := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] }
    (findApproxTreeDecomp G).Valid G.finGraph ∧
      (findApproxTreeDecomp G).width ≤ 4 * G.induced.treewidth + 4 ∧
      (findApproxTreeDecomp G).nodes.length ≤ 9 := by
  intro G
  have h := findApproxTreeDecomp_spec G
  exact ⟨h.1, h.2.1, h.2.2.trans (by decide)⟩

/-! ### Section 3: Polynomial-time certificates for `BoundedSeparator` subroutines -/

namespace TreewidthApprox

section PolyTimeSubroutines

private abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

private abbrev encParentTable : List (Option ℕ) ↪ List Bool := encList (encSilentOption encUnary)

private enc_structure encBoundedSepResult : BoundedSepResult where
  sep : encBits,
  side : encBits

private enc_structure encSepLoopState : SepLoopState where
  flow : encUnaryList,
  found : (encSilentOption encBoundedSepResult)

private structure SepInput where
  n : ℕ
  adj : List Bool
  Z : List Bool
  A : List Bool
  B : List Bool
  bound : ℕ

private enc_structure encSepInput : SepInput where
  n : encUnary,
  adj : encBits,
  Z : encBits,
  A : encBits,
  B : encBits,
  bound : encUnary

private structure AugmentInput where
  m : ℕ
  flow : List ℕ
  path : List ℕ

private enc_structure encAugmentInput : AugmentInput where
  m : encUnary,
  flow : encUnaryList,
  path : encUnaryList

private enc_structure encWorkItem : WorkItem where
  parentIdx : encUnary,
  comp : encBits,
  boundary : encBits

private enc_structure encBalancedSepChoice : BalancedSepChoice where
  left : encBits,
  right : encBits,
  result : encBoundedSepResult

private enc_structure encApproxState : ApproxState where
  nodes : (encList encTreeBagNode),
  worklist : (encList encWorkItem),
  ok : encBool

private structure ApproxInput where
  n : ℕ
  adj : List Bool
  k : ℕ
  maskLimit : ℕ

private enc_structure encApproxInput : ApproxInput where
  n : encUnary,
  adj : encBits,
  k : encUnary,
  maskLimit : encUnary

private structure BalancedSepInput where
  args : ApproxInput
  item : WorkItem
  wVerts : List ℕ

private enc_structure encBalancedSepInput : BalancedSepInput where
  args : encApproxInput,
  item : encWorkItem,
  wVerts : encUnaryList

private structure TryMaskInput where
  sub : BalancedSepInput
  m : ℕ

private enc_structure encTryMaskInput : TryMaskInput where
  sub : encBalancedSepInput,
  m : encUnary

private theorem length_encTreeBagNode_le (nd : TreeBagNode) {p b : ℕ}
    (hp : nd.parent ≤ p) (hlen : nd.bag.length ≤ b) (hmem : ∀ v ∈ nd.bag, v ≤ b) :
    (encTreeBagNode nd).length ≤ 2 * p + b * (2 * b + 1) + 1 := by
  have hp' : (encNat nd.parent).length ≤ p := (length_encNat_le_self nd.parent).trans hp
  have hbag : (encList encNat nd.bag).length ≤ b * (2 * b + 1) :=
    length_encList_le_mul encNat hlen fun v hv => (length_encNat_le_self v).trans (hmem v hv)
  enc_len [encTreeBagNode_apply]

private theorem length_encRootedTreeList_le (R : RootedTreeList) {m p b : ℕ}
    (hlen : R.nodes.length ≤ m)
    (hnd : ∀ nd ∈ R.nodes, nd.parent ≤ p ∧ nd.bag.length ≤ b ∧ ∀ v ∈ nd.bag, v ≤ b) :
    (encRootedTreeList R).length ≤ m * (2 * (2 * p + b * (2 * b + 1) + 1) + 1) := by
  have hlist : (encList encTreeBagNode R.nodes).length ≤
      m * (2 * (2 * p + b * (2 * b + 1) + 1) + 1) :=
    length_encList_le_mul encTreeBagNode hlen fun nd h =>
      length_encTreeBagNode_le nd (hnd nd h).1 (hnd nd h).2.1 (hnd nd h).2.2
  enc_len [encRootedTreeList_apply]

@[local fun_prop]
private theorem computableInPolyTime_indicesOfBits_unary {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {bs : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => indicesOfBits (n x) (bs x)) encIn encUnaryList := by
  polytime [indicesOfBits]

@[local fun_prop]
private theorem computableInPolyTime_indicesOfBits_nat {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {bs : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => indicesOfBits (n x) (bs x)) encIn (encList encNat) :=
  reencodeList (computableInPolyTime_indicesOfBits_unary hn hbs) unary_to_binary

@[local fun_prop]
private theorem computableInPolyTime_splitCap :
    ComputableInPolyTime
      (fun p : (SepInput × ℕ) × ℕ =>
        splitCap p.1.1.n p.1.1.adj p.1.1.Z p.1.1.A p.1.1.B p.1.2 p.2)
      (encProd (encProd encSepInput encUnary) encUnary) encUnary := by
  polytime [splitCap, adjAt]

@[local fun_prop]
private theorem computableInPolyTime_splitResPos :
    ComputableInPolyTime
      (fun p : ((SepInput × List ℕ) × ℕ) × ℕ =>
        splitResPos p.1.1.1.n p.1.1.1.adj p.1.1.1.Z p.1.1.1.A p.1.1.1.B p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encSepInput encUnaryList) encUnary) encUnary) encBool := by
  polytime [splitResPos]

/-- One residual-BFS relaxation round `bfsRound` on the vertex-split network is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfsRound :
    ComputableInPolyTime
      (fun p : (SepInput × List ℕ) × List (Option ℕ) =>
        bfsRound (p.1.1.n + p.1.1.n + 2)
          (splitResPos p.1.1.n p.1.1.adj p.1.1.Z p.1.1.A p.1.1.B p.1.2) p.2)
      (encProd (encProd encSepInput encUnaryList) encParentTable) encParentTable := by
  let encP := encProd (encProd encSepInput encUnaryList) encParentTable
  unfold bfsRound
  refine mapWithInput (by polytime) ?_
  have hget : ComputableInPolyTime
      (fun q : ((SepInput × List ℕ) × List (Option ℕ)) × ℕ => q.1.2.getD q.2 none)
      (encProd encP encUnary) (encSilentOption encUnary) := by polytime
  have hfind : ComputableInPolyTime
      (fun q : ((SepInput × List ℕ) × List (Option ℕ)) × ℕ =>
        (List.range (q.1.1.1.n + q.1.1.1.n + 2)).find? fun u =>
          (q.1.2.getD u none).isSome &&
            splitResPos q.1.1.1.n q.1.1.1.adj q.1.1.1.Z q.1.1.1.A q.1.1.1.B q.1.1.2 u q.2)
      (encProd encP encUnary) (encSilentOption encUnary) := by polytime
  refine (hget.optionElimWithInput (body := fun _ p => some p)
    hfind (by polytime)).of_enc_eq fun q => congrArg _ ?_
  cases q.1.2.getD q.2 none <;> rfl

private theorem mem_bfsRound_le (m : ℕ) (resPos : ℕ → ℕ → Bool) {par : List (Option ℕ)}
    (hpar : ∀ x ∈ par, ∀ u, x = some u → u ≤ m) :
    ∀ x ∈ bfsRound m resPos par, ∀ u, x = some u → u ≤ m := by
  intro x hx u hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  cases hg : par.getD v none with
  | some p =>
    rw [hg] at hu
    obtain rfl := Option.some.inj hu
    exact (List.getD_mem_or par v none).elim (fun hm => hpar _ (hg ▸ hm) p rfl)
      fun heq => absurd (hg.symm.trans heq) (by simp)
  | none =>
    rw [hg] at hu
    exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hu))

/-- Full residual-BFS reachability on the vertex-split network is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfsReach :
    ComputableInPolyTime
      (fun p : SepInput × List ℕ =>
        bfsReach (p.1.n + p.1.n + 2) (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2))
      (encProd encSepInput encUnaryList) encParentTable := by
  let encIn := encProd encSepInput encUnaryList
  have hn : ∀ p : SepInput × List ℕ, p.1.n ≤ (encIn p).length := fun p => by
    have h1 := encSepInput_n_length_le p.1
    have h2 : (encSepInput p.1).length ≤ (encIn p).length := by
      dsimp only [encIn]
      enc_len
    simpa only [encUnary_apply, List.length_replicate] using h1.trans h2
  unfold bfsReach
  refine foldlWith_inv (encIn := encIn) (encP := encIn) (encA := encUnary)
    (encB := encParentTable) (encL := encUnaryList)
    (par := id) (list := fun p => List.range (p.1.n + p.1.n + 2))
    (init := fun p => bfsInit (p.1.n + p.1.n + 2))
    (step := fun p par _ => bfsRound (p.1.n + p.1.n + 2)
      (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2) par)
    id' (by polytime)
    (listSetWithInput (encSilentOption encUnary) (by polytime) (const 0) (const (some 0)))
    (computableInPolyTime_bfsRound.comp (fst _ _))
    (fun p par => par.length = p.1.n + p.1.n + 2 ∧
      ∀ x ∈ par, ∀ u, x = some u → u ≤ p.1.n + p.1.n + 2)
    (fun p => ⟨by simp [bfsInit], fun x hx u hu =>
      (List.mem_or_eq_of_mem_set hx).elim
        (fun h => absurd ((List.eq_of_mem_replicate h).symm.trans hu) (by simp))
        fun h => (Option.some.inj (h.symm.trans hu)) ▸ Nat.zero_le _⟩)
    (fun p par _ _ h => ⟨length_bfsRound .., mem_bfsRound_le _ _ h.2⟩)
    (size := fun p => (p.1.n + p.1.n + 2) * (2 * (p.1.n + p.1.n + 3) + 1))
    (by growth_poly [hn])
    (fun p par h => length_encList_le_mul (encSilentOption encUnary) h.1.le fun x hx =>
      length_encOption_le encUnary fun u hu => by
        simpa only [encUnary_apply, List.length_replicate] using h.2 x hx u hu)

private theorem val_le_encParentTable {par : List (Option ℕ)} {i u : ℕ}
    (h : par.getD i none = some u) : u ≤ (encParentTable par).length :=
  (List.getD_mem_or par i none).elim
    (fun hm => by
      have hle := length_le_encList_of_mem (encSilentOption encUnary) (h ▸ hm)
      simp only [encSilentOption_some, List.length_cons, encUnary_apply,
        List.length_replicate] at hle
      exact Nat.le_of_lt hle)
    fun heq => absurd (h.symm.trans heq) (by simp)

private theorem computableInPolyTime_traceStep :
    ComputableInPolyTime
      (fun p : List (Option ℕ) × (ℕ × List ℕ) => traceStep p.1 p.2)
      (encProd encParentTable (encProd encUnary encUnaryList)) (encProd encUnary encUnaryList) := by
  let encSt := encProd encUnary encUnaryList
  let encIn := encProd encParentTable encSt
  have hget : ComputableInPolyTime (fun p : List (Option ℕ) × (ℕ × List ℕ) => p.1.getD p.2.1 none)
      encIn (encSilentOption encUnary) := by polytime
  have hcont := hget.optionElimWithInput (body := fun p prev => (prev, prev :: p.2.2))
    (snd encParentTable encSt) (by polytime)
  refine (ite' (c := fun p : List (Option ℕ) × (ℕ × List ℕ) => p.2.1 == 0)
    (by polytime) (snd encParentTable encSt) hcont).of_enc_eq fun p => congrArg _ ?_
  dsimp only [Function.comp_apply, traceStep]
  split_ifs
  · rfl
  · cases p.1.getD p.2.1 none <;> rfl

/-- Backward path reconstruction `tracePath` from a BFS parent table is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_tracePath :
    ComputableInPolyTime (fun p : ℕ × List (Option ℕ) => tracePath p.1 p.2)
      (encProd encUnary encParentTable) encUnaryList := by
  let encIn := encProd encUnary encParentTable
  let encSt := encProd encUnary encUnaryList
  unfold tracePath
  refine (snd encUnary encUnaryList).comp (foldlWith_spec (encIn := encIn)
    (encP := encParentTable) (encA := encUnary) (encB := encSt) (encL := encUnaryList)
    (par := Prod.snd) (list := fun p => List.range p.1) (init := fun _ => (1, [1]))
    (step := fun par st _ => traceStep par st)
    (by polytime) (by polytime) (const (1, [1]))
    (computableInPolyTime_traceStep.comp (fst _ _))
    (fun p pre st =>
      let B := (encParentTable p.2).length + 1
      st.1 ≤ B ∧ st.2.length ≤ pre.length + 1 ∧ ∀ x ∈ st.2, x ≤ B)
    (fun p => ⟨by omega, by simp, fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      omega⟩)
    (fun p pre st _ _ h => by
      dsimp only [traceStep] at h ⊢
      split_ifs
      · exact ⟨h.1, h.2.1.trans (by simp), h.2.2⟩
      · cases hg : p.2.getD st.1 none with
        | none => exact ⟨h.1, h.2.1.trans (by simp), h.2.2⟩
        | some prev =>
          have hprev := (val_le_encParentTable hg).trans (Nat.le_succ _)
          exact ⟨hprev, by simpa [List.length_append] using Nat.add_le_add_right h.2.1 1,
            fun x hx => (List.mem_cons.mp hx).elim (· ▸ hprev) (h.2.2 x)⟩)
    (size := fun p =>
      2 * ((encParentTable p.2).length + 1) +
      (p.1 + 1) * (2 * ((encParentTable p.2).length + 1) + 1) + 1)
    (by growth_poly)
    (fun p pre st hpre h => by
      have hplen : pre.length ≤ p.1 := by simpa using hpre.length_le
      have h1 : (encUnary st.1).length ≤ (encParentTable p.2).length + 1 := by
        simpa only [encUnary_apply, List.length_replicate] using h.1
      have h2 : (encList encUnary st.2).length ≤
          (p.1 + 1) * (2 * ((encParentTable p.2).length + 1) + 1) :=
        length_encList_unary_le (h.2.1.trans (Nat.add_le_add_right hplen 1)) h.2.2
      dsimp only [encSt]
      enc_len [encUnaryList])).1

private theorem computableInPolyTime_augmentMatStep :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => augmentMatStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnaryList) (encProd encUnary encUnary)) encUnaryList := by
  unfold augmentMatStep
  exact ite_decide (by polytime)
    (listSetWithInput encUnary (by polytime) (by polytime) (by polytime))
    (listSetWithInput encUnary (by polytime) (by polytime) (by polytime))

private theorem computableInPolyTime_consecutivePairs :
    ComputableInPolyTime (fun p : List ℕ => p.consecutivePairs)
      encUnaryList (encList (encProd encUnary encUnary)) :=
  (zip encUnary encUnary).comp (id'.prod (listTail encUnary))

/-- Unit-flow augmentation `augmentMat` along a vertex path is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_augmentMat :
    ComputableInPolyTime (fun a : AugmentInput => augmentMat a.m a.flow a.path)
      encAugmentInput encUnaryList := by
  have hfl_len : ∀ a : AugmentInput, a.flow.length ≤ (encAugmentInput a).length := fun a =>
    (length_le_length_encList encUnary a.flow).trans (encAugmentInput_flow_length_le a)
  have hfl_enc : ∀ a : AugmentInput, (encUnaryList a.flow).length ≤ (encAugmentInput a).length :=
    encAugmentInput_flow_length_le
  have hp_len : ∀ a : AugmentInput, a.path.length ≤ (encAugmentInput a).length := fun a =>
    (length_le_length_encList encUnary a.path).trans (encAugmentInput_path_length_le a)
  unfold augmentMat
  refine (foldlWith_spec (encIn := encAugmentInput) (encP := encUnary)
    (encA := encProd encUnary encUnary) (encB := encUnaryList)
    (encL := encList (encProd encUnary encUnary))
    (par := AugmentInput.m) (list := fun a => a.path.consecutivePairs) (init := AugmentInput.flow)
    (step := augmentMatStep)
    (encAugmentInput_m_polyTime id')
    (computableInPolyTime_consecutivePairs.comp (encAugmentInput_path_polyTime id'))
    (encAugmentInput_flow_polyTime id')
    computableInPolyTime_augmentMatStep
    (fun a pre acc => acc.length = a.flow.length ∧
      ∀ x ∈ acc, x ≤ (encUnaryList a.flow).length + pre.length)
    (fun a => ⟨rfl, fun x hx => by
      have := length_le_encList_of_mem encUnary hx
      simpa only [encUnary_apply, List.length_replicate, List.length_nil, add_zero] using this⟩)
    (fun a pre acc e _ h => by
      refine ⟨(length_augmentMatStep _ _ _).trans h.1, fun x hx => ?_⟩
      have hget (idx : ℕ) : acc.getD idx 0 ≤ (encUnaryList a.flow).length + pre.length :=
        List.getD_le_of_forall_le h.2 idx
      dsimp only [augmentMatStep] at hx
      split_ifs at hx <;>
        exact (List.mem_or_eq_of_mem_set hx).elim
          (fun hm => (h.2 x hm).trans (by simp)) fun heq => by
          have := hget (e.2 * a.m + e.1)
          have := hget (e.1 * a.m + e.2)
          simp only [List.length_append, List.length_singleton]
          omega)
    (size := fun a => a.flow.length * (2 * ((encUnaryList a.flow).length + a.path.length) + 1))
    (by growth_poly [hfl_len, hfl_enc, hp_len])
    (fun a pre acc hpre h => by
      have hplen : pre.length ≤ a.path.length :=
        hpre.length_le.trans (by simp [List.consecutivePairs])
      exact length_encList_unary_le h.1.le fun x hx =>
        (h.2 x hx).trans (Nat.add_le_add_left hplen _))).1

@[local fun_prop]
private theorem computableInPolyTime_extractSepResult :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (Option ℕ) => extractSepResult p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encParentTable) encBoundedSepResult := by
  polytime [extractSepResult]

/-- One augmenting-path / cut-extraction round `sepLoopStep` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_sepLoopStep :
    ComputableInPolyTime
      (fun p : SepInput × SepLoopState => sepLoopStep p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2)
      (encProd encSepInput encSepLoopState) encSepLoopState := by
  let encIn := encProd encSepInput encSepLoopState
  have hpar : ComputableInPolyTime
      (fun p : SepInput × SepLoopState =>
        bfsReach (p.1.n + p.1.n + 2) (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow))
      encIn encParentTable := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsReach.comp
      ((fst encSepInput encSepLoopState).prod (encSepLoopState_flow_polyTime (snd _ _)))
  have hcut : ComputableInPolyTime
      (fun p : SepInput × SepLoopState =>
        SepLoopState.mk p.2.flow (some (extractSepResult p.1.n p.1.Z
          (bfsReach (p.1.n + p.1.n + 2)
            (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow)))))
      encIn encSepLoopState := by polytime
  have haug : ComputableInPolyTime
      (fun p : SepInput × SepLoopState =>
        SepLoopState.mk (augmentMat (p.1.n + p.1.n + 2) p.2.flow
          (tracePath (p.1.n + p.1.n + 2) (bfsReach (p.1.n + p.1.n + 2)
            (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow)))) p.2.found)
      encIn encSepLoopState := by
    have _ : ComputableInPolyTime
        (fun p : SepInput × SepLoopState =>
          augmentMat (p.1.n + p.1.n + 2) p.2.flow
            (tracePath (p.1.n + p.1.n + 2) (bfsReach (p.1.n + p.1.n + 2)
              (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow))))
        encIn encUnaryList :=
      computableInPolyTime_augmentMat.comp (by polytime : ComputableInPolyTime
        (fun p : SepInput × SepLoopState => AugmentInput.mk (p.1.n + p.1.n + 2) p.2.flow
          (tracePath (p.1.n + p.1.n + 2) (bfsReach (p.1.n + p.1.n + 2)
            (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow)))) encIn encAugmentInput)
    polytime
  have hcond : ComputableInPolyTime
      (fun p : SepInput × SepLoopState =>
        ((bfsReach (p.1.n + p.1.n + 2)
          (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2.flow)).getD 1 none).isNone)
      encIn encBool := by polytime
  have hfull := (encSepLoopState_found_polyTime (snd _ _)).optionElimWithInput
    (body := fun p _ => p.2) (ite' hcond hcut haug) (by polytime)
  refine hfull.of_enc_eq fun p => congrArg _ ?_
  dsimp only [Function.comp_apply, sepLoopStep]
  cases p.2.found with
  | some _ => rfl
  | none =>
    dsimp only
    split_ifs <;> rfl

/-- **Polynomial-time bounded minimum vertex separator:** `boundedMinSeparator` is computable in
polynomial time when `n` and `bound` are encoded in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_boundedMinSeparator :
    ComputableInPolyTime
      (fun a : SepInput => boundedMinSeparator a.n a.adj a.Z a.A a.B a.bound)
      encSepInput (encSilentOption encBoundedSepResult) := by
  have hn : ∀ a : SepInput, a.n ≤ (encSepInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encSepInput_n_length_le a
  have hb : ∀ a : SepInput, a.bound ≤ (encSepInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encSepInput_bound_length_le a
  unfold boundedMinSeparator
  refine encSepLoopState_found_polyTime (foldlWith_spec (encIn := encSepInput) (encP := encSepInput)
    (encA := encUnary) (encB := encSepLoopState) (encL := encUnaryList)
    (par := id) (list := fun a => List.range (a.bound + 1)) (init := fun a => sepLoopInit a.n)
    (step := fun a st _ => sepLoopStep a.n a.adj a.Z a.A a.B st)
    id' (by polytime) (by polytime [sepLoopInit])
    (computableInPolyTime_sepLoopStep.comp (fst _ _))
    (fun a pre st =>
      st.flow.length = (a.n + a.n + 2) * (a.n + a.n + 2) ∧
      (∀ x ∈ st.flow, x ≤ pre.length * (a.n + a.n + 3)) ∧
      (∀ res, st.found = some res → res.sep.length = a.n ∧ res.side.length = a.n))
    (fun a => ⟨by simp [sepLoopInit], fun x hx => by
      simp [sepLoopInit] at hx
      omega, fun _ h => absurd h (by simp [sepLoopInit])⟩)
    (fun a pre st _ _ h => ⟨(length_sepLoopStep_flow ..).trans h.1,
      fun x hx => by
        have h1 := mem_sepLoopStep_flow_le h.2.1 x hx
        simpa [List.length_append, Nat.add_mul] using h1,
      fun res hres => length_sepLoopStep_found h.2.2 res hres⟩)
    (size := fun a =>
      2 * ((a.n + a.n + 2) * (a.n + a.n + 2) * (2 * ((a.bound + 1) * (a.n + a.n + 3)) + 1)) +
      (2 * a.n + a.n + 2) + 1)
    (by growth_poly [hn, hb])
    (fun a pre st hpre h => by
      have hplen : pre.length ≤ a.bound + 1 := by simpa using hpre.length_le
      have hflow : (encList encUnary st.flow).length ≤
          (a.n + a.n + 2) * (a.n + a.n + 2) * (2 * ((a.bound + 1) * (a.n + a.n + 3)) + 1) :=
        length_encList_unary_le h.1.le fun x hx =>
          (h.2.1 x hx).trans (Nat.mul_le_mul_right _ hplen)
      have hfound : (encSilentOption encBoundedSepResult st.found).length ≤
          2 * a.n + a.n + 2 :=
        length_encOption_le encBoundedSepResult fun res hres => by
          obtain ⟨hs1, hs2⟩ := h.2.2 res hres
          have h1 : (encBits res.sep).length = a.n := by simpa only [encBits_apply] using hs1
          have h2 : (encBits res.side).length = a.n := by simpa only [encBits_apply] using hs2
          enc_len [encBoundedSepResult_apply]
      enc_len [encSepLoopState_apply, encUnaryList])).1

/-! ### Section 4: Polynomial-time certificates for `Approx` subroutines -/

/-- Testing one bipartition mask `tryMaskSep` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_tryMaskSep :
    ComputableInPolyTime
      (fun a : TryMaskInput => tryMaskSep a.sub.args.n a.sub.args.adj a.sub.item.comp
        a.sub.item.boundary a.sub.wVerts a.sub.args.k a.m)
      encTryMaskInput (encSilentOption encBalancedSepChoice) := by
  have hbit : ComputableInPolyTime
      (fun p : TryMaskInput × ℕ => p.1.m.testBit (p.1.sub.wVerts.idxOf p.2))
      (encProd encTryMaskInput encUnary) encBool :=
    binary_testBit (unary_to_binary.comp (by polytime)) (idxOfWithInput (by polytime) (by polytime))
  have hW₁ : ComputableInPolyTime
      (fun a : TryMaskInput => (List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && a.m.testBit (a.sub.wVerts.idxOf v))
      encTryMaskInput encBits := by polytime
  have hW₂ : ComputableInPolyTime
      (fun a : TryMaskInput => (List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && !(a.m.testBit (a.sub.wVerts.idxOf v)))
      encTryMaskInput encBits := by polytime
  have hZ : ComputableInPolyTime
      (fun a : TryMaskInput => (List.range a.sub.args.n).map fun v =>
        !(a.sub.item.comp.getD v false || a.sub.item.boundary.getD v false))
      encTryMaskInput encBits := by polytime
  have hsep := computableInPolyTime_boundedMinSeparator.comp
    (encSepInput_mk_polyTime
      (by polytime : ComputableInPolyTime (fun a : TryMaskInput => a.sub.args.n) _ encUnary)
      (by polytime : ComputableInPolyTime (fun a : TryMaskInput => a.sub.args.adj) _ encBits)
      hZ hW₁ hW₂
      (by polytime : ComputableInPolyTime (fun a : TryMaskInput => a.sub.args.k + 1) _ encUnary))
  have hmap := hsep.optionMapWithInput
    (f := fun a res => BalancedSepChoice.mk
      ((List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && a.m.testBit (a.sub.wVerts.idxOf v))
      ((List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && !(a.m.testBit (a.sub.wVerts.idxOf v))) res)
    (by polytime)
  unfold tryMaskSep
  exact ite' (by polytime) hmap (const none)

/-- Searching bipartitions up to unary `maskLimit` (`findBalancedSep`) is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_findBalancedSep :
    ComputableInPolyTime
      (fun a : BalancedSepInput => findBalancedSep a.args.n a.args.adj a.item.comp a.item.boundary
        a.wVerts a.args.k a.args.maskLimit)
      encBalancedSepInput (encSilentOption encBalancedSepChoice) := by
  have htry := computableInPolyTime_tryMaskSep.comp
    (by polytime : ComputableInPolyTime (fun p : BalancedSepInput × ℕ => TryMaskInput.mk p.1 p.2)
      (encProd encBalancedSepInput encUnary) encTryMaskInput)
  unfold findBalancedSep
  exact optionBindWithInput (findWithInput (by polytime) (optionIsSome htry)) htry

private def approxBranch1Some (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) (v : ℕ) : ApproxState :=
  let W' := (List.range a.n).map fun x => item.boundary.getD x false || decide (x = v)
  let C' := (List.range a.n).map fun x => item.comp.getD x false && decide (x ≠ v)
  ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits a.n W')])
    (if C'.any id then WorkItem.mk st.nodes.length C' W' :: rest else rest) true

private def approxBranch1 (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) : ApproxState :=
  match (List.range a.n).find? fun v => item.comp.getD v false with
  | none => ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx
      (indicesOfBits a.n item.boundary)]) rest true
  | some v => approxBranch1Some a st item rest v

private def approxBranch2Some (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) (ch : BalancedSepChoice) : ApproxState :=
  let B := (List.range a.n).map fun x => item.boundary.getD x false || ch.result.sep.getD x false
  let C₁ := (List.range a.n).map fun x =>
    item.comp.getD x false && !(ch.result.sep.getD x false) && ch.result.side.getD x false
  let C₂ := (List.range a.n).map fun x =>
    item.comp.getD x false && !(ch.result.sep.getD x false) && !(ch.result.side.getD x false)
  let W₁' := (List.range a.n).map fun x => ch.left.getD x false || ch.result.sep.getD x false
  let W₂' := (List.range a.n).map fun x => ch.right.getD x false || ch.result.sep.getD x false
  let wl₁ := if C₂.any id then WorkItem.mk st.nodes.length C₂ W₂' :: rest else rest
  ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits a.n B)])
    (if C₁.any id then WorkItem.mk st.nodes.length C₁ W₁' :: wl₁ else wl₁) true

private def approxBranch2 (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) : ApproxState :=
  match findBalancedSep a.n a.adj item.comp item.boundary
      (indicesOfBits a.n item.boundary) a.k a.maskLimit with
  | none => { st with ok := false }
  | some ch => approxBranch2Some a st item rest ch

private theorem computableInPolyTime_approxBranch1 :
    ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        approxBranch1 p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encApproxInput encApproxState) (encProd encWorkItem (encList encWorkItem)))
      encApproxState := by
  let encIn := encProd (encProd encApproxInput encApproxState)
    (encProd encWorkItem (encList encWorkItem))
  have hfind : ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        (List.range p.1.1.n).find? fun v => p.2.1.comp.getD v false)
      encIn (encSilentOption encUnary) := by polytime
  have hnone : ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        ApproxState.mk (p.1.2.nodes ++ [TreeBagNode.mk p.2.1.parentIdx
          (indicesOfBits p.1.1.n p.2.1.boundary)]) p.2.2 true)
      encIn encApproxState := by polytime
  refine (hfind.optionElimWithInput (body := fun p v => approxBranch1Some p.1.1 p.1.2 p.2.1 p.2.2 v)
    hnone (by polytime [approxBranch1Some])).of_enc_eq fun p => congrArg _ (by
      dsimp only [approxBranch1, Function.comp_apply]
      cases (List.range p.1.1.n).find? fun v => p.2.1.comp.getD v false <;> rfl)

private theorem computableInPolyTime_approxBranch2 :
    ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        approxBranch2 p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encApproxInput encApproxState) (encProd encWorkItem (encList encWorkItem)))
      encApproxState := by
  let encIn := encProd (encProd encApproxInput encApproxState)
    (encProd encWorkItem (encList encWorkItem))
  have hfb := computableInPolyTime_findBalancedSep.comp
    (by polytime : ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        BalancedSepInput.mk p.1.1 p.2.1 (indicesOfBits p.1.1.n p.2.1.boundary))
      encIn encBalancedSepInput)
  have hnone : ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        { p.1.2 with ok := false })
      encIn encApproxState := by polytime
  refine (hfb.optionElimWithInput (body := fun p ch => approxBranch2Some p.1.1 p.1.2 p.2.1 p.2.2 ch)
    hnone (by polytime [approxBranch2Some])).of_enc_eq fun p => congrArg _ (by
      dsimp only [approxBranch2, Function.comp_apply]
      cases findBalancedSep p.1.1.n p.1.1.adj p.2.1.comp p.2.1.boundary
          (indicesOfBits p.1.1.n p.2.1.boundary) p.1.1.k p.1.1.maskLimit <;> rfl)

/-- One worklist step `approxStep` is computable in polynomial time in unary `n`, `k`,
`maskLimit`. -/
@[local fun_prop]
private theorem computableInPolyTime_approxStep :
    ComputableInPolyTime
      (fun p : ApproxInput × ApproxState => approxStep p.1.n p.1.adj p.1.k p.1.maskLimit p.2)
      (encProd encApproxInput encApproxState) encApproxState := by
  let encIn := encProd encApproxInput encApproxState
  have hhead : ComputableInPolyTime
      (fun p : ApproxInput × ApproxState => p.2.worklist.head?)
      encIn (encSilentOption encWorkItem) := by polytime
  have hpair : ComputableInPolyTime
      (fun q : (ApproxInput × ApproxState) × WorkItem =>
        (q.1, q.2, q.1.2.worklist.tail))
      (encProd encIn encWorkItem)
      (encProd encIn (encProd encWorkItem (encList encWorkItem))) := by polytime
  have hcons := ite_decide
    (by polytime : ComputableInPolyTime
      (fun q : (ApproxInput × ApproxState) × WorkItem =>
        decide ((indicesOfBits q.1.1.n q.2.boundary).length < 3 * q.1.1.k + 4))
      (encProd encIn encWorkItem) encBool)
    (computableInPolyTime_approxBranch1.comp hpair)
    (computableInPolyTime_approxBranch2.comp hpair)
  refine (ite'
    (by polytime : ComputableInPolyTime (fun p : ApproxInput × ApproxState => !p.2.ok)
      encIn encBool)
    (snd _ _) (hhead.optionElimWithInput (body := fun p item =>
      if (indicesOfBits p.1.n item.boundary).length < 3 * p.1.k + 4 then
        approxBranch1 p.1 p.2 item p.2.worklist.tail
      else approxBranch2 p.1 p.2 item p.2.worklist.tail) (snd _ _) hcons)).of_enc_eq
    fun p => congrArg _ ?_
  dsimp only [Function.comp_apply, approxStep, approxBranch1, approxBranch1Some,
    approxBranch2, approxBranch2Some]
  split_ifs
  · rfl
  · cases p.2.worklist with
    | nil => rfl
    | cons item rest =>
      dsimp only [List.head?_cons, Option.elim_some, List.tail_cons]
      split_ifs <;> rfl

private theorem length_encApproxState_of_bound {n t : ℕ} {st : ApproxState}
    (hb : ApproxStructuralBound n t st) :
    (encApproxState st).length ≤
      2 * ((t + 1) * (2 * (2 * (t + 1) + n * (2 * n + 1) + 1) + 1)) +
      2 * ((t + 1) * (2 * (2 * (t + 1) + 2 * n + n + 2) + 1)) + 3 := by
  have hnodes : (encList encTreeBagNode st.nodes).length ≤
      (t + 1) * (2 * (2 * (t + 1) + n * (2 * n + 1) + 1) + 1) :=
    length_encList_le_mul encTreeBagNode hb.nodes_len fun nd hnd =>
      length_encTreeBagNode_le nd ((hb.nodes_ok nd hnd).1.trans (Nat.le_succ _))
        (hb.nodes_ok nd hnd).2.1 fun v hv => Nat.le_of_lt ((hb.nodes_ok nd hnd).2.2 v hv)
  have hwl : (encList encWorkItem st.worklist).length ≤
      (t + 1) * (2 * (2 * (t + 1) + 2 * n + n + 2) + 1) :=
    length_encList_le_mul encWorkItem hb.wl_len fun it hit => by
      obtain ⟨hp, hc, hw⟩ := hb.wl_ok it hit
      have h1 : (encUnary it.parentIdx).length ≤ t + 1 := by
        simpa only [encUnary_apply, List.length_replicate] using hp
      have h2 : (encBits it.comp).length = n := by simpa only [encBits_apply] using hc
      have h3 : (encBits it.boundary).length = n := by simpa only [encBits_apply] using hw
      enc_len [encWorkItem_apply]
  have hok : (encBool st.ok).length = 1 := by simp [encBool]
  enc_len [encApproxState_apply]

/-- **Polynomial-time budgeted treewidth 4-approximation:** `twApproxWithBudget` is computable in
polynomial time when `n`, `k`, and `maskLimit` are given in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_twApproxWithBudget :
    ComputableInPolyTime
      (fun a : ApproxInput => twApproxWithBudget a.n a.adj a.k a.maskLimit)
      encApproxInput (encSilentOption encRootedTreeList) := by
  have hn := encApproxInput_n_polyTime (id' (encIn := encApproxInput))
  have hn_le : ∀ a : ApproxInput, a.n ≤ (encApproxInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encApproxInput_n_length_le a
  have hinit : ComputableInPolyTime (fun a : ApproxInput => approxInit a.n)
      encApproxInput encApproxState := by
    unfold approxInit
    exact ite' (unary_beq hn (const 0))
      (const ({ nodes := [{ parent := 0, bag := [] }], worklist := [], ok := true } : ApproxState))
      (encApproxState_mk_polyTime (const [])
        (cons' (encWorkItem_mk_polyTime (const 0) ((bitsReplicate true).comp hn)
          ((bitsReplicate false).comp hn)) (const [])) (const true))
  have hfold : ComputableInPolyTime
      (fun a : ApproxInput => (List.range (2 * a.n)).foldl
        (fun st _ => approxStep a.n a.adj a.k a.maskLimit st) (approxInit a.n))
      encApproxInput encApproxState :=
    (foldlWith_spec (encIn := encApproxInput) (encP := encApproxInput)
      (encA := encUnary) (encB := encApproxState) (encL := encUnaryList)
      (par := id) (list := fun a => List.range (2 * a.n)) (init := fun a => approxInit a.n)
      (step := fun a st _ => approxStep a.n a.adj a.k a.maskLimit st)
      id' (range.comp (unary_mul' (const 2) hn)) hinit
      (computableInPolyTime_approxStep.comp (fst _ _))
      (fun a pre st => ApproxStructuralBound a.n pre.length st)
      (fun a => approxStructuralBound_init a.n)
      (fun a pre st _ _ h => by
        simpa only [id_eq, List.length_append, List.length_singleton] using
          approxStructuralBound_step a.n a.adj a.k a.maskLimit pre.length h)
      (size := fun a =>
        2 * ((2 * a.n + 1) * (2 * (2 * (2 * a.n + 1) + a.n * (2 * a.n + 1) + 1) + 1)) +
        2 * ((2 * a.n + 1) * (2 * (2 * (2 * a.n + 1) + 2 * a.n + a.n + 2) + 1)) + 3)
      (by growth_poly [hn_le])
      (fun a pre st hpre h => by
        have hplen : pre.length ≤ 2 * a.n := by simpa using hpre.length_le
        refine (length_encApproxState_of_bound h).trans ?_
        gcongr)).1
  unfold twApproxWithBudget
  polytime

/-! ### Section 5: Native Multi-Tape TM FPT certification via `iterateWhile` -/

/-- State of the outer `iterateWhile` search loop over `k = 0, 1, ...` with unary bipartition
budget `maskLimit = 16 * 8 ^ k`. -/
private structure SearchState where
  n : ℕ
  adj : List Bool
  k : ℕ
  maskLimit : ℕ
  result : Option RootedTreeList

private enc_structure encSearchState : SearchState where
  n : encUnary,
  adj : encBits,
  k : encUnary,
  maskLimit : encUnary,
  result : (encSilentOption encRootedTreeList)

private def searchInit (G : Graph) : Option SearchState :=
  some { n := G.distinctVertices.length, adj := G.adjBits, k := 0, maskLimit := 16, result := none }

private def searchStepSome (st : SearchState) : Option SearchState :=
  match st.result with
  | some _ => none
  | none =>
    match twApproxWithBudget st.n st.adj st.k st.maskLimit with
    | some R => some { st with result := some R }
    | none => some { st with k := st.k + 1, maskLimit := 8 * st.maskLimit, result := none }

private def searchStep : Option SearchState → Option SearchState
  | none => none
  | some st => searchStepSome st

private def searchFin : Option SearchState → RootedTreeList
  | some st => st.result.getD { nodes := [{ parent := 0, bag := [] }] }
  | none => { nodes := [{ parent := 0, bag := [] }] }

private theorem computableInPolyTime_searchInit :
    ComputableInPolyTime searchInit encGraph (encSilentOption encSearchState) := by
  polytime [searchInit]

private theorem computableInPolyTime_searchStep :
    ComputableInPolyTime searchStep
      (encSilentOption encSearchState) (encSilentOption encSearchState) := by
  have htw := computableInPolyTime_twApproxWithBudget.comp
    (by polytime : ComputableInPolyTime
      (fun st : SearchState => ApproxInput.mk st.n st.adj st.k st.maskLimit)
      encSearchState encApproxInput)
  have hnone : ComputableInPolyTime
      (fun st : SearchState =>
        some { st with k := st.k + 1, maskLimit := 8 * st.maskLimit, result := none })
      encSearchState (encSilentOption encSearchState) := by polytime
  have hnores := htw.optionElimWithInput
    (body := fun st R => some { st with result := some R }) hnone (by polytime)
  have hbody : ComputableInPolyTime searchStepSome encSearchState
      (encSilentOption encSearchState) :=
    ((encSearchState_result_polyTime id').optionElimWithInput
      (body := fun _ _ => none) hnores (const none)).of_enc_eq fun st => congrArg _ (by
        cases st with
        | mk n adj k ml res =>
          dsimp only [searchStepSome, Function.comp_apply]
          cases res with
          | some _ => rfl
          | none => cases twApproxWithBudget n adj k ml <;> rfl)
  refine ((id' (encIn := encSilentOption encSearchState)).optionElimWithInput
    (body := fun _ st => searchStepSome st) (const none) (hbody.comp (snd _ _))).of_enc_eq
      fun o => congrArg _ (by cases o <;> rfl)

private theorem computableInPolyTime_searchFin :
    ComputableInPolyTime searchFin (encSilentOption encSearchState) encRootedTreeList := by
  let dflt : RootedTreeList := { nodes := [{ parent := 0, bag := [] }] }
  refine ((id' (encIn := encSilentOption encSearchState)).optionElimWithInput
    (body := fun _ st => st.result.getD dflt) (const dflt)
    (optionGetDWithInput (encSearchState_result_polyTime (snd _ _)) (const dflt))).of_enc_eq
      fun o => congrArg _ ?_
  cases o <;> rfl

private theorem search_trajectory (G : Graph) :
    ∃ r ≤ G.induced.treewidth,
      (∀ t ≤ r, searchStep^[t] (searchInit G) =
        some { n := G.distinctVertices.length, adj := G.adjBits,
               k := t, maskLimit := 16 * 8 ^ t, result := none }) ∧
      searchStep^[r + 1] (searchInit G) =
        some { n := G.distinctVertices.length, adj := G.adjBits,
               k := r, maskLimit := 16 * 8 ^ r, result := some (findApproxTreeDecomp G) } ∧
      searchStep^[r + 2] (searchInit G) = none := by
  obtain ⟨r, hr, hnone, hsome⟩ := findApproxTreeDecomp_first_hit G
  have hpre : ∀ t ≤ r, searchStep^[t] (searchInit G) =
      some { n := G.distinctVertices.length, adj := G.adjBits,
             k := t, maskLimit := 16 * 8 ^ t, result := none } := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      simp only [searchStep, searchStepSome, hnone t ht]
      congr 2
      rw [pow_succ]
      ring
  refine ⟨r, hr, hpre, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', hpre r le_rfl]
    simp only [searchStep, searchStepSome, hsome]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpre r le_rfl]
    simp only [searchStep, searchStepSome, hsome]

private theorem length_encRootedTreeList_findApprox (G : Graph) :
    let n := G.distinctVertices.length
    (encRootedTreeList (findApproxTreeDecomp G)).length ≤
      (2 * n + 1) * (2 * (2 * (2 * n + 1) + n * (2 * n + 1) + 1) + 1) := by
  intro n
  obtain ⟨r, -, -, hsome⟩ := findApproxTreeDecomp_first_hit G
  unfold twApproxWithBudget at hsome
  dsimp only at hsome
  split_ifs at hsome with hok
  have hR := Option.some.inj hsome
  rw [← hR]
  have hbound : ∀ t, ApproxStructuralBound n t
      ((List.range t).foldl (fun st _ => approxStep n G.adjBits r (16 * 8 ^ r) st)
        (approxInit n)) := by
    intro t
    induction t with
    | zero => exact approxStructuralBound_init n
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact approxStructuralBound_step n G.adjBits r (16 * 8 ^ r) t ih
  have hb := hbound (2 * n)
  exact length_encRootedTreeList_le _ hb.nodes_len fun nd hnd =>
    ⟨(hb.nodes_ok nd hnd).1.trans (Nat.le_succ _), (hb.nodes_ok nd hnd).2.1,
      fun v hv => Nat.le_of_lt ((hb.nodes_ok nd hnd).2.2 v hv)⟩

private theorem length_encSearchState_le (G : Graph) {k m : ℕ} {res : Option RootedTreeList}
    (hk : k ≤ G.induced.treewidth) (hm : m ≤ 16 * 8 ^ G.induced.treewidth)
    (hres : ∀ R, res = some R → R = findApproxTreeDecomp G) :
    let N := (encGraph G).length + 1
    (encSilentOption encSearchState
      (some { n := G.distinctVertices.length, adj := G.adjBits,
              k := k, maskLimit := m, result := res })).length ≤
      (2 * G.induced.treewidth + 32 * 8 ^ G.induced.treewidth + 50) * N ^ 4 := by
  intro N
  have hn : G.distinctVertices.length ≤ (encGraph G).length := G.length_distinctVertices_le
  have hadj : (encBits G.adjBits).length = G.distinctVertices.length * G.distinctVertices.length :=
    by simp only [encBits_apply, Graph.length_adjBits]
  have h1 : (encUnary G.distinctVertices.length).length ≤ N := by
    simpa only [encUnary_apply, List.length_replicate] using Nat.le_succ_of_le hn
  have h2 : (encBits G.adjBits).length ≤ N * N := hadj ▸ Nat.mul_le_mul (by omega) (by omega)
  have h3 : (encUnary k).length ≤ G.induced.treewidth := by
    simpa only [encUnary_apply, List.length_replicate] using hk
  have h4 : (encUnary m).length ≤ 16 * 8 ^ G.induced.treewidth := by
    simpa only [encUnary_apply, List.length_replicate] using hm
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  have h5 : (encSilentOption encRootedTreeList res).length ≤ 9 * N ^ 4 :=
    (length_encOption_le encRootedTreeList (b := 8 * N ^ 4) fun R hR => by
      have hReq := hres R hR
      subst hReq
      have hRlen := length_encRootedTreeList_findApprox G
      dsimp only at hRlen
      set n := G.distinctVertices.length
      have h3 : (n + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
      nlinarith [sq_nonneg n]).trans (by omega)
  have hstep : (encSilentOption encSearchState
      (some { n := G.distinctVertices.length, adj := G.adjBits,
              k := k, maskLimit := m, result := res })).length ≤
      2 * (encUnary G.distinctVertices.length).length + 2 * (encBits G.adjBits).length +
      2 * (encUnary k).length + 2 * (encUnary m).length +
      (encSilentOption encRootedTreeList res).length + 5 := by
    enc_len [encSearchState_apply]
  have hN2 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
  have hN3 : N * N ≤ N ^ 4 := (sq N).symm ▸ Nat.pow_le_pow_right hN1 (by omega)
  nlinarith

end PolyTimeSubroutines

end TreewidthApprox

open TreewidthApprox in
/-- **Native multi-tape Turing machine FPT certification of treewidth 4-approximation:**
`findApproxTreeDecomp` is computable in time `F (G.induced.treewidth) * (|encGraph G| + 1) ^ c`
on a deterministic multi-tape Turing machine, taking only `encGraph G` as input. -/
theorem computableInFPTTime_findApproxTreeDecomp :
    ComputableInFPTTime findApproxTreeDecomp encGraph encRootedTreeList
      (fun G => G.induced.treewidth) := by
  choose r₀ hr₀ hpre hhit hstop using search_trajectory
  let r : Graph → ℕ := fun G => r₀ G + 1
  let F₀ : ℕ → ℕ := fun tw => 2 * tw + 32 * 8 ^ tw + 50
  let l : Graph → ℕ := fun G => F₀ G.induced.treewidth * ((encGraph G).length + 1) ^ 4
  have hl : ∀ G, ∀ t ≤ r G,
      (encSilentOption encSearchState (searchStep^[t] (searchInit G))).length ≤ l G := fun G t ht =>
    (Nat.lt_or_eq_of_le ht).elim
      (fun hlt => (hpre G t (Nat.le_of_lt_succ hlt)).symm ▸ length_encSearchState_le G
        ((Nat.le_of_lt_succ hlt).trans (hr₀ G))
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega)
          ((Nat.le_of_lt_succ hlt).trans (hr₀ G)))) fun _ h => absurd h (by simp))
      fun heq => heq ▸ (hhit G).symm ▸ length_encSearchState_le G (hr₀ G)
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (hr₀ G)))
        fun _ h => (Option.some.inj h).symm
  have hne : ∀ G, ∀ t < r G,
      encSilentOption encSearchState (searchStep^[t + 1] (searchInit G)) ≠ [] := fun G t ht =>
    (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht)).elim
      (fun hlt => (hpre G (t + 1) hlt).symm ▸ by simp [encSilentOption])
      fun heq => heq ▸ (hhit G).symm ▸ by simp [encSilentOption]
  have hnil : ∀ G, encSilentOption encSearchState (searchStep^[r G + 1] (searchInit G)) = [] :=
    fun G => congrArg (encSilentOption encSearchState) (hstop G)
  obtain ⟨c, d, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_searchInit computableInPolyTime_searchStep
    computableInPolyTime_searchFin hl hne hnil
  have hfun : (fun G => searchFin (searchStep^[r G] (searchInit G))) = findApproxTreeDecomp :=
    funext fun G => congrArg searchFin (hhit G)
  rw [hfun] at hcomp
  refine (hcomp.mono (fun G => ?_) fun _ => le_rfl).computableInFPTTime
    (F := fun tw => c * (tw + 2) * (F₀ tw + 1) ^ d) (c := 4 * d)
  set N := (encGraph G).length + 1
  have hNle : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
  have hbase : l G + (encGraph G).length + 1 ≤ (F₀ G.induced.treewidth + 1) * N ^ 4 := by
    change F₀ G.induced.treewidth * N ^ 4 + N ≤ (F₀ G.induced.treewidth + 1) * N ^ 4
    nlinarith
  have hpow : (l G + (encGraph G).length + 1) ^ d ≤
      (F₀ G.induced.treewidth + 1) ^ d * N ^ (4 * d) :=
    (Nat.pow_le_pow_left hbase d).trans_eq (by rw [mul_pow, ← pow_mul])
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.add_le_add_right (hr₀ G) 2)) hpow).trans_eq
    (by ring)

end Cslib.Complexity
