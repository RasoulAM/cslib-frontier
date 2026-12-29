/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.CohStepPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Single-Node Split-or-Johnson Step Engine

Native `Turing.MultiTapeTM` `ComputableInPolyTime` implementation of single-node expansion for
Babai's Uniprimitive and Bipartite Split-or-Johnson choice trees ([Babai2017GraphIsomorphism],
Section 7; tracking issue `https://github.com/cslib-community/cslib-frontier/issues/23324`),
bridged directly to `CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.Uniprimitive`,
`CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.BipOpsPolyTime`,
`CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.DaryWLPolyTime`,
`CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.CohStepPolyTime`, and
`CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.WL2PolyTime`.

Every stack frame (`SoJStackFrame`) expands in certified polynomial time (`sojStepFrame`,
`computableInPolyTime_sojStepFrame`), designed directly for downstream `iterateWhile` DFS worklist
trampolines:

* `kind = 0` (**Uniprimitive root**, `sojRootStep`): implements `Uniprimitive.soj` /
  `Uniprimitive.sojAt`, producing an immediate `ofColoring` partition leaf when no large fiber
  exists, or spawning a `kind = 1` bipartite frame carrying the root `extendOut` wrapper.
* `kind = 1` (**Bipartite Split-or-Johnson**, `bipartiteSojStep`): implements `Bipartite.bstep`
  (twin partition, exact binomial Johnson-scheme test via `binary_choose`, base-case handoff to
  `kind = 2`, `bigTwins` shrink, and capped `d`-ary WL + Design Lemma + `2`-WL `wl2Stabilize` +
  `cohSojStep`).
* `kind = 2` (**Incremental base-case enumeration**, `baseEnumStep`): traverses the `k!` base-case
  cell enumerations one cell per DFS step (so every step is strictly polynomial-time) and emits
  canonical rank-compressed neighborhood-code partitions whose blocks match `Bipartite.nbrCode`.

Complete semantic faithfulness and unified frame soundness (`sojStepFrame_sound`) live in the
companion module `CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.StepSoundness`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.buildCodeColoring`, `contBStep`, `dlContStep`,
  `bipartiteSojStep`, `nbrCodeRankPart`, `baseEnumStep`, `minNatPairList`, `sojAtStep`,
  `sojRootStep`, `sojStepFrame`: single-node Split-or-Johnson choice-tree expansion engine.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.nbrCodeRankPart_col_eq_iff`,
  `sojAtStep_no_big_eq`, `buildCodeColoring_toFun`,
  `minNatPairList_eq_unpair_min'`: core semantic agreement lemmas for base-case codes, bipartite
  pair-coloring construction, small-fiber uniprimitive leaves, and `Nat.pair`-ordered selection.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_buildCodeColoring`,
  `computableInPolyTime_contBStep`, `computableInPolyTime_dlContStep`,
  `computableInPolyTime_bipartiteSojStep`, `computableInPolyTime_nbrCodeRankPart`,
  `computableInPolyTime_baseEnumStep`, `computableInPolyTime_sojAtStep`,
  `computableInPolyTime_sojRootStep`, `computableInPolyTime_sojStepFrame`: native
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [StepProg.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJTree/StepProg.lean).
  Modified per Apache-2.0 Section 4(b): replaced the `Array`/PHOAS cost-language programs with
  native `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over framed `enc_structure`
  records; decomposed base-case enumeration into incremental `kind = 2` polytime frames with
  rank-compressed neighborhood codes; matched `Uniprimitive.sojAt`'s `Nat.pair` selection via
  `minNatPairList`; and reused `DaryWLPolyTime.wlKStabilizeCapped`, `WL2PolyTime.wl2Stabilize`,
  `CohStepPolyTime.cohSojStep`, and `ComputableInPolyTime.binary_choose`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. Single-node Split-or-Johnson expansion engine -/

/-- Build the concrete `PairColoring` encoding `Bipartite.code A (skel2 W x)` on `pts ++ cells`. -/
@[expose] def buildCodeColoring (fr : BipSoJFrame) (pts : List ℕ) (Y : PairColoring) :
    PairColoring :=
  let np := pts.length
  let nc := fr.cells.length
  let N := np + nc
  ⟨N, (List.range N).flatMap fun a => (List.range N).map fun b =>
    if decide (a < np) then
      if decide (b < np) then 0
      else if fr.edge (pts.getD a 0) (b - np) then 1 else 2
    else
      if decide (b < np) then
        if fr.edge (pts.getD b 0) (a - np) then 3 else 4
      else 5 + Y.getColor (a - np) (b - np)⟩

/-- `buildCodeColoring` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildCodeColoring {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {pts : γ → List ℕ} {Y : γ → PairColoring}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hY : ComputableInPolyTime Y encIn encPairColoring) :
    ComputableInPolyTime (fun a => buildCodeColoring (fr a) (pts a) (Y a))
      encIn encPairColoring := by
  polytime [buildCodeColoring, BipSoJFrame.edge, adjGet]

/-- Dominant-class continuation (`Bipartite.contB`) on a stabilized `2`-WL coloring `cQ` over
`pts ++ fr.cells`. -/
@[expose] def contBStep (fr : BipSoJFrame) (wraps : SoJWrapState) (pts : List ℕ)
    (cQ : PairColoring) : SoJStepOut :=
  let np := pts.length
  let nc := fr.cells.length
  let t₂ := 2 * nc / 3
  let drop₁ := fr.points.filter fun u => !(decide (u ∈ pts))
  let w' : SoJWrapState := { wraps with pieces := drop₁ :: wraps.pieces }
  let col₂ := (List.range nc).map fun j => cQ.getColor (np + j) (np + j)
  let cls₂ (j : ℕ) := (List.range nc).filter fun k => decide (col₂.getD k 0 = col₂.getD j 0)
  if (List.range nc).all fun j => decide ((cls₂ j).length ≤ t₂) then
    let js := pickSideData fr pts (selThirdData (List.range nc) col₂)
    if decide (3 * js.length ≤ 2 * nc) then
      ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
    else ⟨[], [], true⟩
  else
    let C₂ := (List.range nc).filter fun j => decide (t₂ < (cls₂ j).length)
    let col₁ := (List.range np).map fun i => cQ.getColor i i
    let cls₁ (i : ℕ) := (List.range np).filter fun k => decide (col₁.getD k 0 = col₁.getD i 0)
    let C₁Idx := (List.range np).filter fun i => decide (fr.threshold < (cls₁ i).length)
    if C₁Idx.isEmpty then
      let vcol := (List.range fr.deg).map fun x =>
        if decide (x ∈ pts) then col₁.getD (pts.idxOf x) 0 else 0
      let leaf := SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg pts vcol)
      ⟨[applyWraps fr.deg w' leaf], [], false⟩
    else if C₁Idx.all fun i => C₂.all fun j => C₁Idx.all fun i' => C₂.all fun j' =>
        decide (cQ.getColor i (np + j) = cQ.getColor i' (np + j')) then
      let js := (List.range nc).filter fun j => !(decide (j ∈ C₂))
      if decide (3 * js.length ≤ 2 * nc) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    else
      cohSojStep fr wraps pts cQ C₁Idx (C₂.map (np + ·))

/-- Design Lemma continuation (`Bipartite.dlCont`) at one good individualized list `xs`, reusing
`WL2PolyTime.wl2Stabilize`. -/
@[expose] def dlContStep (fr : BipSoJFrame) (wraps : SoJWrapState) (pts : List ℕ)
    (d : ℕ) (W : List ℕ) (xs : List ℕ) : SoJStepOut :=
  let nc := fr.cells.length
  let t₂ := 2 * nc / 3
  let s1 := skel1List nc d fr.tupleCap W xs
  let drop₁ := fr.points.filter fun u => !(decide (u ∈ pts))
  let w' : SoJWrapState := { wraps with pieces := drop₁ :: wraps.pieces }
  if (List.range nc).all fun j =>
      decide (((List.range nc).filter fun k => decide (s1.getD k 0 = s1.getD j 0)).length ≤ t₂) then
    let js := pickSideData fr pts (selThirdData (List.range nc) s1)
    if decide (3 * js.length ≤ 2 * nc) then
      ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
    else ⟨[], [], true⟩
  else
    let Y := skel2PairColoring nc d fr.tupleCap W xs
    let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
    contBStep fr wraps pts cQ

/-- Single-node Bipartite Split-or-Johnson expansion (`kind = 1`), matching `Bipartite.bstep`. -/
@[expose] def bipartiteSojStep (fr : BipSoJFrame) (wraps : SoJWrapState) : SoJStepOut :=
  let bd := bigDegsD fr
  if bd.isEmpty then
    ⟨[applyWraps fr.deg wraps (SoJLeaf.ofPart (twinPartData fr))], [], false⟩
  else
    let d₁ := minNatList bd
    let pts := tfDegD fr d₁
    let v := fr.cells.length
    let s := sOfD v d₁
    if chooseEqD v s pts.length then
      ⟨[applyWraps fr.deg wraps (SoJLeaf.ofJohnson (johnsonData fr pts d₁))], [], false⟩
    else if isBaseD fr.threshold v then
      ⟨[], [⟨2, default, fr, wraps, [], List.range v⟩], false⟩
    else
      let d := arityD v s pts.length
      let comp := decide (v < 2 * d₁)
      let hyperedges := (pts.map fun x =>
        (List.range v).filter fun j => if comp then !(fr.edge x j) else fr.edge x j).eraseDupsBy
          fun a b => decide (a = b)
      let cd := daryColList v d fr.tupleCap hyperedges
      let bigTw := bigTwinsList v d fr.tupleCap cd
      let drop₁ := fr.points.filter fun u => !(decide (u ∈ pts))
      let w' : SoJWrapState := { wraps with pieces := drop₁ :: wraps.pieces }
      if !bigTw.isEmpty then
        let js := pickSideData fr pts bigTw
        if decide (js.length < v) then
          ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
        else ⟨[], [], true⟩
      else
        let W := wlKStabilizeCapped v d fr.tupleCap cd
        let goods := goodListCapped v d fr.tupleCap (2 * v / 3) W
        mergeStepOuts (goods.map fun xs => dlContStep fr wraps pts d W xs)

/-- Canonical rank-compressed neighborhood-code partition for a completed base-case cell
enumeration `order`. Its blocks coincide with `ColoredPartition.ofColoring V₁ (nbrCode A e)`,
while all vertex colors remain strictly below `fr.deg`. -/
@[expose] def nbrCodeRankPart (fr : BipSoJFrame) (order : List ℕ) : SoJPartData :=
  let bits := (List.range fr.deg).map fun x =>
    order.map fun j => if fr.edge x j then 1 else 0
  SoJPartData.ofColoring fr.deg fr.points (compressRanks bits)

/-- Incremental base-case enumeration step (`kind = 2`): emits the wrapped canonical
`nbrCodeRankPart` leaf when `enumRest = []`, or spawns `|enumRest|` child frames extending
`enumPrefix` by one remaining cell index. -/
@[expose] def baseEnumStep (fr : BipSoJFrame) (wraps : SoJWrapState)
    (enumPrefix enumRest : List ℕ) : SoJStepOut :=
  if enumRest.isEmpty then
    ⟨[applyWraps fr.deg wraps (SoJLeaf.ofPart (nbrCodeRankPart fr enumPrefix))], [], false⟩
  else
    ⟨[], enumRest.map fun j =>
      ⟨2, default, fr, wraps, enumPrefix ++ [j], enumRest.filter fun k => decide (k ≠ j)⟩, false⟩

/-- Element of `ls` minimizing `Nat.pair p.1 p.2` (`(0, 0)` on empty input), matching
`Uniprimitive.sojAt`'s `Nat.unpair (pairs.min' hp)` pair selection. -/
@[expose] def minNatPairList : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | a :: l => l.foldl (fun acc x =>
      if decide (Nat.pair x.1 x.2 ≤ Nat.pair acc.1 acc.2) then x else acc) a

/-- Single-basepoint uniprimitive Split-or-Johnson expansion (`Uniprimitive.sojAt`). -/
@[expose] def sojAtStep (C : PairColoring) (t cap x : ℕ) : SoJStepOut :=
  let n := C.numVerts
  let row := (List.range n).map fun y => C.getColor x y
  let big := (List.range n).filter fun y =>
    decide (t < ((List.range n).filter fun z => decide (C.getColor x z = C.getColor x y)).length)
  if big.isEmpty then
    ⟨[SoJLeaf.ofPart (SoJPartData.ofColoring n (List.range n) row)], [], false⟩
  else
    let bigCols := big.map fun z => C.getColor x z
    let pairs := big.flatMap fun z =>
      ((List.range n).filter fun y =>
        !(decide (C.getColor x y ∈ bigCols)) && !(decide (C.getColor z y ∈ bigCols))).map fun y =>
          (C.getColor x y, C.getColor z y)
    if pairs.isEmpty then ⟨[], [], true⟩
    else
      let p := minNatPairList pairs
      let cells := ((List.range n).filter fun y => decide (C.getColor x y = p.1)).map fun y => [y]
      let adj := (List.range n).flatMap fun z =>
        cells.map fun s => s.any fun y => decide (C.getColor z y = p.2)
      let child : SoJStackFrame :=
        ⟨1, default, ⟨n, t, cap, big, cells, adj⟩, ⟨[], true, big, row⟩, [], []⟩
      ⟨[], [child], false⟩

/-- Uniprimitive root expansion (`kind = 0`), matching `Uniprimitive.soj`. -/
@[expose] def sojRootStep (C : PairColoring) (t cap : ℕ) : SoJStepOut :=
  mergeStepOuts ((List.range C.numVerts).map (sojAtStep C t cap))

/-- Unified single-node Split-or-Johnson expansion step for DFS stack frames:
dispatches on `f.kind` (`0` = root, `1` = bipartite node, `2` = base enumeration). -/
@[expose] def sojStepFrame (f : SoJStackFrame) : SoJStepOut :=
  if decide (f.kind = 0) then sojRootStep f.rootColoring f.bip.threshold f.bip.tupleCap
  else if decide (f.kind = 1) then bipartiteSojStep f.bip f.wraps
  else baseEnumStep f.bip f.wraps f.enumPrefix f.enumRest

/-! ### 2. Core semantic agreement lemmas -/

/-- Two points in `Fin fr.deg` receive equal `nbrCodeRankPart` colors iff they have identical
adjacency bit-vectors along `order` (and hence equal `Bipartite.nbrCode`). -/
theorem nbrCodeRankPart_col_eq_iff (fr : BipSoJFrame) (order : List ℕ) (x y : Fin fr.deg) :
    (SoJPartData.toColoredPartitionAt fr.deg (nbrCodeRankPart fr order)).col x =
      (SoJPartData.toColoredPartitionAt fr.deg (nbrCodeRankPart fr order)).col y ↔
    ∀ j ∈ order, fr.edge x.val j = fr.edge y.val j := by
  set bits := (List.range fr.deg).map fun u => order.map fun j => if fr.edge u j then 1 else 0
  have hget (u : Fin fr.deg) : (compressRanks bits).getD u.val 0 =
      (rankList bits).idxOf (order.map fun j => if fr.edge u.val j then 1 else 0) := by
    rw [compressRanks, List.getD_eq_getElem _ _ (by simp [bits, u.isLt]), List.getElem_map,
      List.getElem_map, List.getElem_range]
  have hmem (u : Fin fr.deg) : (order.map fun j => if fr.edge u.val j then 1 else 0) ∈ bits :=
    List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩
  dsimp only [nbrCodeRankPart]
  rw [SoJPartData.toColoredPartitionAt_ofColoring]
  simp only [ColoredPartition.ofColoring_col]
  change (compressRanks bits).getD x.val 0 = (compressRanks bits).getD y.val 0 ↔ _
  rw [hget x, hget y, idxOf_rankList_eq_iff (hmem x) (hmem y)]
  constructor
  · intro h j hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have hkeq := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.some.injEq] at hkeq
    cases hx : fr.edge x.val order[k] <;> cases hy : fr.edge y.val order[k] <;> simp_all
  · intro h
    exact List.map_congr_left fun j hj => by rw [h j hj]

/-- When `big` is empty, `sojAtStep` emits a single `ofColoring` partition leaf matching
`Uniprimitive.sojAt`. -/
theorem sojAtStep_no_big_eq (C : PairColoring) (t cap : ℕ) (x : Fin C.numVerts)
    (hno : ∀ y : Fin C.numVerts,
      (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x y).card ≤ t) :
    sojAtStep C t cap x.val =
      ⟨[SoJLeaf.ofPart (SoJPartData.ofColoring C.numVerts (List.range C.numVerts)
        ((List.range C.numVerts).map fun y => C.getColor x.val y))], [], false⟩ := by
  have hemp : ((List.range C.numVerts).filter fun y =>
      decide (t < ((List.range C.numVerts).filter fun z =>
        decide (C.getColor x.val z = C.getColor x.val y)).length)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    have hlt := List.mem_range.mp hy
    have hcard : ((List.range C.numVerts).filter fun z =>
        decide (C.getColor x.val z = C.getColor x.val y)).length =
        (univ.filter fun z : Fin C.numVerts => C.toFun x z = C.toFun x ⟨y, hlt⟩).card := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange C.numVerts).filter _)]
      congr 1
      ext z
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        mem_filter, mem_univ, Function.comp_apply]
      rfl
    simp only [decide_eq_true_eq, not_lt, hcard]
    exact hno ⟨y, hlt⟩
  simp [sojAtStep, hemp]

/-- Exact quadrant-by-quadrant agreement between `buildCodeColoring fr pts Y` and `Bipartite.code`
on `pts ++ fr.cells`. -/
theorem buildCodeColoring_toFun {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts : List ℕ}
    (hplt : ∀ u ∈ pts, u < fr.deg) (Y : PairColoring)
    {Y_cell : Finset (Fin fr.deg) → Finset (Fin fr.deg) → ℕ}
    (hY : ∀ (i j : ℕ), i < fr.cells.length → j < fr.cells.length →
      Y.getColor i j = Y_cell (setOf fr.deg (fr.cells.getD i []))
        (setOf fr.deg (fr.cells.getD j [])))
    (a b : Fin (pts.length + fr.cells.length)) :
    let toSum (k : Fin (pts.length + fr.cells.length)) : Fin fr.deg ⊕ Finset (Fin fr.deg) :=
      if h : k.val < pts.length then .inl ⟨pts[k.val], hplt _ (List.getElem_mem h)⟩
      else .inr (setOf fr.deg (fr.cells.getD (k.val - pts.length) []))
    (buildCodeColoring fr pts Y).getColor a.val b.val =
      code fr.toRel Y_cell (toSum a) (toSum b) := by
  dsimp only
  let N := pts.length + fr.cells.length
  let cell (i j : ℕ) : ℕ :=
    if decide (i < pts.length) then
      if decide (j < pts.length) then 0
      else if fr.edge (pts.getD i 0) (j - pts.length) then 1 else 2
    else if decide (j < pts.length) then
      if fr.edge (pts.getD j 0) (i - pts.length) then 3 else 4
    else 5 + Y.getColor (i - pts.length) (j - pts.length)
  have hget : (buildCodeColoring fr pts Y).getColor a.val b.val = cell a.val b.val := by
    change ((List.range N).flatMap fun i => (List.range N).map (cell i)).getD
      (a.val * N + b.val) 0 = cell a.val b.val
    rw [List.getD_eq_getElem?_getD, List.getElem?_flatMap_mul_add (List.range N) _ N
      (fun _ _ => by simp) (by rw [List.length_range]; exact a.isLt) b.isLt, List.getElem_range,
      List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact b.isLt),
      List.getElem_range]
    rfl
  rw [hget, code_eq]
  dsimp only [cell]
  by_cases ha : a.val < pts.length <;> by_cases hb : b.val < pts.length <;>
    simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
      Sum.elim_inl, Sum.elim_inr]
  · rw [List.getD_eq_getElem _ _ ha]
    have hrel := fr.toRel_cell hcnd ⟨pts[a.val], hplt _ (List.getElem_mem ha)⟩
      (show b.val - pts.length < fr.cells.length by omega)
    rw [hrel]
  · rw [List.getD_eq_getElem _ _ hb]
    have hrel := fr.toRel_cell hcnd ⟨pts[b.val], hplt _ (List.getElem_mem hb)⟩
      (show a.val - pts.length < fr.cells.length by omega)
    rw [hrel]
  · rw [hY _ _ (show a.val - pts.length < fr.cells.length by omega)
      (show b.val - pts.length < fr.cells.length by omega)]

/-- On a nonempty list of pairs, `minNatPairList` returns `Nat.unpair` of the minimum `Nat.pair`,
matching `Uniprimitive.sojAt` identically. -/
theorem minNatPairList_eq_unpair_min' {ls : List (ℕ × ℕ)}
    (hl : (ls.map fun p => Nat.pair p.1 p.2).toFinset.Nonempty) :
    minNatPairList ls =
      Nat.unpair ((ls.map fun p => Nat.pair p.1 p.2).toFinset.min' hl) := by
  have hfold (a : ℕ × ℕ) (t : List (ℕ × ℕ)) :
      let f := fun acc x : ℕ × ℕ =>
        if decide (Nat.pair x.1 x.2 ≤ Nat.pair acc.1 acc.2) then x else acc
      Nat.pair (t.foldl f a).1 (t.foldl f a).2 =
        (insert (Nat.pair a.1 a.2) (t.map fun p => Nat.pair p.1 p.2).toFinset : Finset ℕ).min'
          (insert_nonempty _ _) := by
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      dsimp only
      rw [List.foldl_cons, ih, List.map_cons, List.toFinset_cons]
      have hmin : Nat.pair
          (if decide (Nat.pair b.1 b.2 ≤ Nat.pair a.1 a.2) then b else a).1
          (if decide (Nat.pair b.1 b.2 ≤ Nat.pair a.1 a.2) then b else a).2 =
          min (Nat.pair a.1 a.2) (Nat.pair b.1 b.2) := by
        split_ifs with h
        · exact (min_eq_right (of_decide_eq_true h)).symm
        · exact (min_eq_left (Nat.le_of_not_ge (by simpa using h))).symm
      rw [hmin]
      rcases (t.map fun p => Nat.pair p.1 p.2).toFinset.eq_empty_or_nonempty with he | hne
      · simp [he]
      · rw [Finset.min'_insert _ _ hne, Finset.min'_insert _ _ (insert_nonempty _ _),
          Finset.min'_insert _ _ hne, min_assoc]
  cases ls with
  | nil => simp at hl
  | cons a t =>
    have hpair := hfold a t
    simp only [List.map_cons, List.toFinset_cons] at hl ⊢
    rw [← hpair, Nat.unpair_pair]
    rfl

/-! ### 3. `ComputableInPolyTime` certificates for the step engine -/

/-- `contBStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_contBStep {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState} {pts : γ → List ℕ}
    {cQ : γ → PairColoring}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hcQ : ComputableInPolyTime cQ encIn encPairColoring) :
    ComputableInPolyTime (fun a => contBStep (fr a) (wraps a) (pts a) (cQ a))
      encIn encSoJStepOut := by
  polytime [contBStep]

/-- `dlContStep` is computable in polynomial time (reusing `WL2PolyTime.wl2Stabilize`). -/
@[fun_prop] theorem computableInPolyTime_dlContStep {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState} {pts : γ → List ℕ}
    {d : γ → ℕ} {W xs : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hd : ComputableInPolyTime d encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => dlContStep (fr a) (wraps a) (pts a) (d a) (W a) (xs a))
      encIn encSoJStepOut := by
  polytime [dlContStep]

/-- `bipartiteSojStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bipartiteSojStep {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState) :
    ComputableInPolyTime (fun a => bipartiteSojStep (fr a) (wraps a)) encIn encSoJStepOut := by
  have hfn : ComputableInPolyTime (fun p : BipSoJFrame × SoJWrapState => bipartiteSojStep p.1 p.2)
      (encProd encBipSoJFrame encSoJWrapState) encSoJStepOut := by
    polytime [bipartiteSojStep, BipSoJFrame.edge, adjGet]
  exact hfn.comp (hfr.prod hw)

/-- `nbrCodeRankPart` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_nbrCodeRankPart {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {order : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (ho : ComputableInPolyTime order encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => nbrCodeRankPart (fr a) (order a)) encIn encSoJPartData := by
  have hbits : ComputableInPolyTime
      (fun a => (List.range (fr a).deg).map fun x =>
        (order a).map fun j => if (fr a).edge x j then 1 else 0)
      encIn (encList (encList encUnary)) := by
    polytime [BipSoJFrame.edge, adjGet]
  have hcomp := computableInPolyTime_compressRanks hbits list_lex_le_unary
  exact SoJPartData.computableInPolyTime_ofColoring (by fun_prop) (by fun_prop) hcomp

/-- `baseEnumStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_baseEnumStep {γ : Type} {encIn : γ ↪ List Bool}
    {fr : γ → BipSoJFrame} {wraps : γ → SoJWrapState} {ep er : γ → List ℕ}
    (hfr : ComputableInPolyTime fr encIn encBipSoJFrame)
    (hw : ComputableInPolyTime wraps encIn encSoJWrapState)
    (hep : ComputableInPolyTime ep encIn (encList encUnary))
    (her : ComputableInPolyTime er encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => baseEnumStep (fr a) (wraps a) (ep a) (er a))
      encIn encSoJStepOut := by
  polytime [baseEnumStep]

@[local fun_prop] private theorem computableInPolyTime_minNatPairList {γ : Type}
    {encIn : γ ↪ List Bool} {ls : γ → List (ℕ × ℕ)}
    (hls : ComputableInPolyTime ls encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun a => minNatPairList (ls a)) encIn (encProd encUnary encUnary) := by
  let step : (ℕ × ℕ) → (ℕ × ℕ) → ℕ × ℕ := fun acc x =>
    if decide (Nat.pair x.1 x.2 ≤ Nat.pair acc.1 acc.2) then x else acc
  have hfn : ComputableInPolyTime minNatPairList
      (encList (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
    have hne : ComputableInPolyTime (fun xs : List (ℕ × ℕ) => xs.foldl step (xs.headD (0, 0)))
        (encList (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
      refine foldl' (list := id) (init := fun xs : List (ℕ × ℕ) => xs.headD (0, 0))
        (step := step) (by fun_prop) (by polytime) (by polytime [step])
        (B := fun xs => (encList (encProd encUnary encUnary) xs).length + 4) (by growth_poly)
        fun xs i _ => ?_
      have hmem : ∀ (ys : List (ℕ × ℕ)) (init : ℕ × ℕ),
          ys.foldl step init = init ∨ ys.foldl step init ∈ ys := fun ys => by
        induction ys with
        | nil => intro init; exact Or.inl rfl
        | cons y ys ih =>
          intro init
          rcases ih (step init y) with h | h
          · rw [List.foldl_cons, h]
            dsimp only [step]
            split_ifs
            · exact Or.inr List.mem_cons_self
            · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem y h)
      dsimp only [id]
      rcases hmem (xs.take i) (xs.headD (0, 0)) with heq | hm
      · rw [heq]
        cases xs with
        | nil => decide
        | cons p l =>
          simp only [List.headD_cons]
          have h := SizedListEncoding.length_elem_le (encA := encProd encUnary encUnary)
            (encL := encList (encProd encUnary encUnary)) (p :: l) p List.mem_cons_self
          omega
      · have h := SizedListEncoding.length_elem_le (encA := encProd encUnary encUnary)
          (encL := encList (encProd encUnary encUnary)) xs _ ((List.take_sublist i xs).subset hm)
        omega
    refine hne.of_enc_eq fun xs => congrArg (encProd encUnary encUnary) ?_
    cases xs with
    | nil => rfl
    | cons p l => simp [minNatPairList, step]
  exact hfn.comp hls

/-- `sojAtStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sojAtStep {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → PairColoring} {t cap x : γ → ℕ}
    (hC : ComputableInPolyTime C encIn encPairColoring)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => sojAtStep (C a) (t a) (cap a) (x a)) encIn encSoJStepOut := by
  polytime [sojAtStep]

/-- `sojRootStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sojRootStep {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → PairColoring} {t cap : γ → ℕ}
    (hC : ComputableInPolyTime C encIn encPairColoring)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) :
    ComputableInPolyTime (fun a => sojRootStep (C a) (t a) (cap a)) encIn encSoJStepOut := by
  polytime [sojRootStep]

/-- **Main polytime certificate**: expanding any `SoJStackFrame` (uniprimitive root, bipartite
node, or incremental base-case enumeration frame) is computable in polynomial time on a
multi-tape Turing machine. -/
@[fun_prop] theorem computableInPolyTime_sojStepFrame :
    ComputableInPolyTime sojStepFrame encSoJStackFrame encSoJStepOut := by
  polytime [sojStepFrame]

/-! ### 4. Concrete regression witness -/

/-- Concrete `Nat.pair` ordering regression witness: `Nat.pair 1 0 = 2 < 4 = Nat.pair 0 2`, so
`minNatPairList` picks `(1, 0)` (matching `Uniprimitive.sojAt`), unlike lexicographic order,
and `mergeStepOuts []` reports `failed = true`. -/
private example :
    minNatPairList [(0, 2), (1, 0)] = (1, 0) ∧
      minNatPairList [(1, 0), (0, 2)] = (1, 0) ∧
      (mergeStepOuts []).failed = true := by
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
