/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.GroupTheory.Perm.BlocksWreath
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Partition Closure and Maximal Block Systems

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It implements and certifies native
`Turing.MultiTapeTM.ComputableInPolyTime` partition closure and maximal nontrivial block systems
for finite permutation groups acting on invariant windows, together with the induced block-index
quotient homomorphism and primitivity theorem:

* **Partition closure (`partitionClosure`):** given generators `G`, window `pts`, label table `cl`,
  and points `u, v`, computes the finest `G`-invariant partition coarser than `cl` that merges `u`
  and `v` (`closure_spec`) via a deterministic worklist (`PointPair`, `ClosureState`, `closeStep`,
  `closeFuel`) certified in `ComputableInPolyTime` (`computableInPolyTime_partitionClosure`).
* **Maximal block pass (`maxLabels`, `blocksOf`, `maxBlocks`):** starts from `discreteLabels n` and
  iteratively merges `u` with each window point `v` whenever the closure stays nontrivial, yielding
  a block list (`IsBlockList`) permuted by `G` (`StringIso.PermutesBlocks`) with at least two
  equal-sized blocks (`two_le_length_blocksOf`, `length_block_mul`) and a preprimitive quotient
  action (`isPreprimitive_blocksOf`, `maxBlocks_spec`) proved by reusing
  `Cslib.GroupTheory.Perm.isPreprimitive_blockOrbit_iff_maximal`,
  `Cslib.GroupTheory.Perm.isPreprimitive_of_equivariant`, and
  `Cslib.GroupTheory.Perm.isBlock_setOf_equiv_of_smul_invariant`.
* **Block-index quotient homomorphism (`blockReps`, `blockIndexOf`, `blockMap`, `blockHom`):**
  computable block-representative and block-index lookups (`computableInPolyTime_blockReps`,
  `computableInPolyTime_blockIndexOf`), exact homomorphism `blockHom : G →* Equiv.Perm (Fin k)`,
  kernel characterization (`blockHom_eq_one_iff`), and index factorization
  (`card_range_mul_card_blockKernel`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.PointPair`, `encPointPair`, `ClosureState`,
  `encClosureState`, `encBlockList`: named-field worklist structures and framed encodings.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.discreteLabels`, `relabelLabels`, `pairImages`,
  `closeStep`, `closeFuel`, `partitionClosure`: executable partition-closure worklist.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.oneClass`, `maxBlocksStep`, `maxLabels`, `leaders`,
  `blocksOf`, `maxBlocks`: maximal nontrivial block system computation.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.Win`, `LabelsOK`, `Stable`, `Coarser`, `InvRel`,
  `Refines`, `IsBlockList`, `blockSets`, `blockReps`, `blockIndexOf`, `blockMap`, `blockHom`:
  partition invariants, concrete block lists, and the induced block-index homomorphism.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.closure_spec`: exact finest-invariant-partition
  specification of `partitionClosure`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.maxLabels_spec`, `isBlockList_blocksOf`,
  `permutesBlocks_blocksOf`, `two_le_length_blocksOf`, `length_block_mul`, `blockHom_eq_one_iff`,
  `card_range_mul_card_blockKernel`, `isPreprimitive_blocksOf`, `maxBlocks_spec`: block-system
  correctness, equal block sizes, block-kernel factorization, and preprimitivity of the quotient
  action via `Cslib.GroupTheory.Perm.isPreprimitive_blockOrbit_iff_maximal`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.computableInPolyTime_partitionClosure`,
  `computableInPolyTime_maxLabels`, `computableInPolyTime_blocksOf`,
  `computableInPolyTime_maxBlocks`, `computableInPolyTime_blockReps`,
  `computableInPolyTime_blockIndexOf`: native `Turing.MultiTapeTM.ComputableInPolyTime`
  certificates total on all encoded inputs.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically lean/GraphIso/Luks/Basic.lean,
  lean/GraphIso/Luks/Closure.lean, lean/GraphIso/Luks/MaxBlocks.lean,
  lean/GraphIso/Luks/Primitive.lean, lean/GraphIso/Reductions/Blocks.lean, and
  lean/GraphIso/Reductions/BlockAction.lean.
  Modifications (Apache-2.0 Section 4(b)): replaced `Array`-based `applyWrites` and the PHOAS
  program/cost layer with plain `List ℕ` label tables, `PointPair`/`ClosureState` `enc_structure`
  records, `List.findIdx`-based `blockIndexOf`, and native `Turing.MultiTapeTM.ComputableInPolyTime`
  certificates; reused `PermRep.lean`, `PermSizeBound`, `Cslib.GroupTheory.StringIso`, and
  `Cslib.GroupTheory.Perm.isPreprimitive_blockOrbit_iff_maximal`,
  `Cslib.GroupTheory.Perm.isPreprimitive_of_equivariant`, and
  `Cslib.GroupTheory.Perm.isBlock_setOf_equiv_of_smul_invariant` from `BlocksWreath.lean` to prove
  preprimitivity of the maximal block quotient action.
* [Babai2017GraphIsomorphism]: maximal block systems and Luks reduction primitives (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: block systems, imprimitivity, and primitive quotient actions.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Luks

open Equiv Relation Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open scoped Pointwise

/-! ### 1. Worklist structures and executable partition-closure definitions -/

/-- Framed encoding of a concrete list of blocks (`List (List ℕ)` with unary point indices). -/
abbrev encBlockList : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-- An ordered pair of domain points queued for partition-closure merging. -/
@[ext] structure PointPair where
  /-- First domain point. -/
  fst : ℕ
  /-- Second domain point. -/
  snd : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `PointPair` with unary coordinates. -/
enc_structure encPointPair : PointPair where
  fst : encUnary,
  snd : encUnary

/-- Worklist state for partition closure: current label list and pending pairs to merge. -/
@[ext] structure ClosureState where
  /-- Current label table (`labels.getD p 0` is the class leader of `p`). -/
  labels : List ℕ
  /-- Pending point pairs whose classes must be merged and propagated under generators. -/
  pending : List PointPair
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ClosureState`. -/
enc_structure encClosureState : ClosureState where
  labels : (encList encUnary),
  pending : (encList encPointPair)

/-- The discrete partition label table on `Fin n`: every point labels itself. -/
@[expose] def discreteLabels (n : ℕ) : List ℕ :=
  List.range n

/-- Relabel every entry equal to `cb` to `ca` across the label list `cl`. -/
@[expose] def relabelLabels (cl : List ℕ) (cb ca : ℕ) : List ℕ :=
  cl.map fun c => if c = cb then ca else c

/-- Images of `(a, b)` under every generator in `G.gens`. -/
@[expose] def pairImages (G : PermGroupGen) (a b : ℕ) : List PointPair :=
  G.gens.map fun g => ⟨g.applyNat a, g.applyNat b⟩

/-- One deterministic partition-closure worklist step, fixing states with `pending = []`. -/
@[expose] def closeStep (G : PermGroupGen) (st : ClosureState) : ClosureState :=
  match st.pending with
  | [] => st
  | q :: rest =>
    let ca := st.labels.getD q.fst 0
    let cb := st.labels.getD q.snd 0
    if ca = cb then ⟨st.labels, rest⟩
    else ⟨relabelLabels st.labels cb ca, pairImages G q.fst q.snd ++ rest⟩

/-- Iteration budget sufficient for `closeStep` to drain `pending`. -/
@[expose] def closeFuel (numGens winLen : ℕ) : ℕ :=
  (numGens + 1) * winLen + 2

/-- Finest `G`-invariant partition on `pts` coarser than `cl` joining `u` and `v`. -/
@[expose] def partitionClosure (G : PermGroupGen) (pts : List ℕ) (cl : List ℕ) (u v : ℕ) :
    List ℕ :=
  ((closeStep G)^[closeFuel G.gens.length pts.length] ⟨cl, [⟨u, v⟩]⟩).labels

/-- Check whether every window point has the same label as `u`. -/
@[expose] def oneClass (cl : List ℕ) (pts : List ℕ) (u : ℕ) : Bool :=
  pts.all fun p => decide (cl.getD p 0 = cl.getD u 0)

/-- Process one candidate window point `v` in the maximal-block pass from `u`. -/
@[expose] def maxBlocksStep (G : PermGroupGen) (pts : List ℕ) (u : ℕ) (cl : List ℕ) (v : ℕ) :
    List ℕ :=
  if cl.getD v 0 = cl.getD u 0 then cl
  else
    let cl' := partitionClosure G pts cl u v
    if oneClass cl' pts u then cl else cl'

/-- Maximal nontrivial block labels on `pts` starting from the discrete partition and `u`. -/
@[expose] def maxLabels (n : ℕ) (G : PermGroupGen) (pts : List ℕ) (u : ℕ) : List ℕ :=
  pts.foldl (maxBlocksStep G pts u) (discreteLabels n)

/-- Window points that label themselves under `cl`. -/
@[expose] def leaders (cl : List ℕ) (pts : List ℕ) : List ℕ :=
  pts.filter fun p => decide (cl.getD p 0 = p)

/-- Partition classes of `cl` on `pts`, one block per leader in window order. -/
@[expose] def blocksOf (cl : List ℕ) (pts : List ℕ) : List (List ℕ) :=
  (leaders cl pts).map fun l => pts.filter fun p => decide (cl.getD p 0 = l)

/-- Maximal nontrivial block system of `G` on `pts`, seeded at the first window point. -/
@[expose] def maxBlocks (n : ℕ) (G : PermGroupGen) (pts : List ℕ) : List (List ℕ) :=
  match pts with
  | [] => []
  | u :: _ => blocksOf (maxLabels n G pts u) pts

/-! ### 2. Basic label-table equations and size preservation -/

/-- Length of `discreteLabels n` is `n`. -/
@[simp, scoped grind =] theorem discreteLabels_length (n : ℕ) : (discreteLabels n).length = n :=
  List.length_range

/-- In-range lookup in `discreteLabels n` returns the index itself. -/
@[scoped grind =] theorem discreteLabels_getD {n p : ℕ} (hp : p < n) :
    (discreteLabels n).getD p 0 = p := by
  rw [discreteLabels, List.getD_eq_getElem _ _ (by simpa only [List.length_range] using hp),
    List.getElem_range]

/-- Length of `relabelLabels cl cb ca` equals `cl.length`. -/
@[simp, scoped grind =] theorem relabelLabels_length (cl : List ℕ) (cb ca : ℕ) :
    (relabelLabels cl cb ca).length = cl.length :=
  List.length_map _

/-- In-range lookup in `relabelLabels cl cb ca`. -/
@[scoped grind =] theorem relabelLabels_getD {cl : List ℕ} {cb ca p : ℕ} (hp : p < cl.length) :
    (relabelLabels cl cb ca).getD p 0 = if cl.getD p 0 = cb then ca else cl.getD p 0 := by
  rw [relabelLabels, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hp),
    List.getElem_map, List.getD_eq_getElem _ _ hp]

private theorem relabelLabels_mem_le {cl : List ℕ} {cb ca M : ℕ} (hcl : ∀ c ∈ cl, c ≤ M)
    (hca : ca ≤ M) : ∀ c ∈ relabelLabels cl cb ca, c ≤ M := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  split_ifs
  · exact hca
  · exact hcl x hx

private theorem closeStep_labels_length (G : PermGroupGen) (st : ClosureState) :
    (closeStep G st).labels.length = st.labels.length := by
  rcases st with ⟨cl, _ | ⟨q, rest⟩⟩
  · rfl
  · simp only [closeStep]
    split_ifs
    · rfl
    · exact relabelLabels_length _ _ _

private theorem iterate_closeStep_labels_length (G : PermGroupGen) (m : ℕ) (st : ClosureState) :
    ((closeStep G)^[m] st).labels.length = st.labels.length := by
  induction m generalizing st with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (closeStep_labels_length G st)

private theorem closeStep_labels_mem_le (G : PermGroupGen) (st : ClosureState) {M : ℕ}
    (hcl : ∀ c ∈ st.labels, c ≤ M) : ∀ c ∈ (closeStep G st).labels, c ≤ M := by
  rcases st with ⟨cl, _ | ⟨q, rest⟩⟩
  · exact hcl
  · simp only [closeStep]
    split_ifs
    · exact hcl
    · exact relabelLabels_mem_le hcl (List.getD_le_of_forall_le hcl q.fst)

private theorem iterate_closeStep_labels_mem_le (G : PermGroupGen) (m : ℕ) (st : ClosureState)
    {M : ℕ} (hcl : ∀ c ∈ st.labels, c ≤ M) :
    ∀ c ∈ ((closeStep G)^[m] st).labels, c ≤ M := by
  induction m generalizing st with
  | zero => exact hcl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (closeStep_labels_mem_le G st hcl)

/-- `partitionClosure` unconditionally preserves label-list length. -/
@[simp, scoped grind =] theorem partitionClosure_length (G : PermGroupGen) (pts cl : List ℕ)
    (u v : ℕ) : (partitionClosure G pts cl u v).length = cl.length :=
  iterate_closeStep_labels_length G _ ⟨cl, [⟨u, v⟩]⟩

private theorem partitionClosure_mem_le (G : PermGroupGen) (pts cl : List ℕ) (u v : ℕ) {M : ℕ}
    (hcl : ∀ c ∈ cl, c ≤ M) : ∀ c ∈ partitionClosure G pts cl u v, c ≤ M :=
  iterate_closeStep_labels_mem_le G _ ⟨cl, [⟨u, v⟩]⟩ hcl

/-! ### 3. Partition closure invariants and correctness (`closure_spec`) -/

/-- Window hypotheses for partition closure: `pts` is duplicate-free, below `n`, and preserved by
every generator in `G.gens`. -/
structure Win (n : ℕ) (G : PermGroupGen) (pts : List ℕ) : Prop where
  /-- Window points are distinct. -/
  nodup : pts.Nodup
  /-- Every window point lies below `n`. -/
  lt : ∀ p ∈ pts, p < n
  /-- Every generator maps window points into `pts`. -/
  maps : ∀ g ∈ G.gens, ∀ p ∈ pts, g.applyNat p ∈ pts

/-- Valid partition labels on `pts`: length `n`, values in `pts`, and idempotent on `pts`. -/
structure LabelsOK (n : ℕ) (pts : List ℕ) (cl : List ℕ) : Prop where
  /-- Label list has length `n`. -/
  length : cl.length = n
  /-- Every window point's label is a window point. -/
  mem : ∀ p ∈ pts, cl.getD p 0 ∈ pts
  /-- Every window point's label labels itself. -/
  idem : ∀ p ∈ pts, cl.getD (cl.getD p 0) 0 = cl.getD p 0

/-- Labels `cl` are invariant under all generators in `G.gens` on `pts`. -/
def Stable (G : PermGroupGen) (pts : List ℕ) (cl : List ℕ) : Prop :=
  ∀ g ∈ G.gens, ∀ a ∈ pts, ∀ b ∈ pts,
    cl.getD a 0 = cl.getD b 0 → cl.getD (g.applyNat a) 0 = cl.getD (g.applyNat b) 0

/-- Pointwise characterization of `Stable`. -/
theorem stable_iff {G : PermGroupGen} {pts cl : List ℕ} :
    Stable G pts cl ↔
      ∀ g ∈ G.gens, ∀ a ∈ pts, ∀ b ∈ pts,
        cl.getD a 0 = cl.getD b 0 → cl.getD (g.applyNat a) 0 = cl.getD (g.applyNat b) 0 :=
  Iff.rfl

/-- Label table `cl'` is coarser than `cl` on `pts`. -/
def Coarser (pts : List ℕ) (cl cl' : List ℕ) : Prop :=
  ∀ a ∈ pts, ∀ b ∈ pts, cl.getD a 0 = cl.getD b 0 → cl'.getD a 0 = cl'.getD b 0

/-- Pointwise characterization of `Coarser`. -/
theorem coarser_iff {pts cl cl' : List ℕ} :
    Coarser pts cl cl' ↔
      ∀ a ∈ pts, ∀ b ∈ pts, cl.getD a 0 = cl.getD b 0 → cl'.getD a 0 = cl'.getD b 0 :=
  Iff.rfl

/-- `F` is a `G`-invariant equivalence relation on `pts`. -/
def InvRel (G : PermGroupGen) (pts : List ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  Equivalence F ∧ ∀ g ∈ G.gens, ∀ a ∈ pts, ∀ b ∈ pts, F a b → F (g.applyNat a) (g.applyNat b)

/-- Pointwise characterization of `InvRel`. -/
theorem invRel_iff {G : PermGroupGen} {pts : List ℕ} {F : ℕ → ℕ → Prop} :
    InvRel G pts F ↔
      Equivalence F ∧
        ∀ g ∈ G.gens, ∀ a ∈ pts, ∀ b ∈ pts, F a b → F (g.applyNat a) (g.applyNat b) :=
  Iff.rfl

/-- Labels `cl` refine `F` on `pts`. -/
def Refines (pts : List ℕ) (cl : List ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ a ∈ pts, ∀ b ∈ pts, cl.getD a 0 = cl.getD b 0 → F a b

/-- Pointwise characterization of `Refines`. -/
theorem refines_iff {pts cl : List ℕ} {F : ℕ → ℕ → Prop} :
    Refines pts cl F ↔ ∀ a ∈ pts, ∀ b ∈ pts, cl.getD a 0 = cl.getD b 0 → F a b :=
  Iff.rfl

section ClosureProofs

variable {n : ℕ} {G : PermGroupGen} {pts : List ℕ}

private theorem Coarser.trans {cl₁ cl₂ cl₃ : List ℕ} (h₁ : Coarser pts cl₁ cl₂)
    (h₂ : Coarser pts cl₂ cl₃) : Coarser pts cl₁ cl₃ :=
  fun a ha b hb h => h₂ a ha b hb (h₁ a ha b hb h)

private theorem get_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl) {a b p : ℕ}
    (hp : p ∈ pts) :
    (relabelLabels cl (cl.getD b 0) (cl.getD a 0)).getD p 0 =
      if cl.getD p 0 = cl.getD b 0 then cl.getD a 0 else cl.getD p 0 :=
  relabelLabels_getD (hcl.length ▸ hW.lt p hp)

private theorem labelsOK_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    {a b : ℕ} (ha : a ∈ pts) (hne : cl.getD a 0 ≠ cl.getD b 0) :
    LabelsOK n pts (relabelLabels cl (cl.getD b 0) (cl.getD a 0)) := by
  refine ⟨(relabelLabels_length _ _ _).trans hcl.length, fun p hp => ?_, fun p hp => ?_⟩
  · rw [get_merge hW hcl hp]
    split_ifs
    · exact hcl.mem a ha
    · exact hcl.mem p hp
  · rw [get_merge hW hcl hp]
    split_ifs with h
    · rw [get_merge hW hcl (hcl.mem a ha), hcl.idem a ha, ite_eq_right hne]
    · rw [get_merge hW hcl (hcl.mem p hp), hcl.idem p hp, ite_eq_right h]

private theorem coarser_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    (a b : ℕ) : Coarser pts cl (relabelLabels cl (cl.getD b 0) (cl.getD a 0)) := by
  intro x hx y hy hxy
  rw [get_merge hW hcl hx, get_merge hW hcl hy, hxy]

private theorem joins_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    {a b : ℕ} (ha : a ∈ pts) (hb : b ∈ pts) (hne : cl.getD a 0 ≠ cl.getD b 0) :
    (relabelLabels cl (cl.getD b 0) (cl.getD a 0)).getD a 0 =
      (relabelLabels cl (cl.getD b 0) (cl.getD a 0)).getD b 0 := by
  rw [get_merge hW hcl ha, get_merge hW hcl hb, ite_eq_right hne, ite_eq_left rfl]

private theorem eq_or_of_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    {a b x y : ℕ} (hx : x ∈ pts) (hy : y ∈ pts)
    (h : (relabelLabels cl (cl.getD b 0) (cl.getD a 0)).getD x 0 =
      (relabelLabels cl (cl.getD b 0) (cl.getD a 0)).getD y 0) :
    cl.getD x 0 = cl.getD y 0 ∨
      (cl.getD x 0 = cl.getD b 0 ∧ cl.getD y 0 = cl.getD a 0) ∨
      (cl.getD x 0 = cl.getD a 0 ∧ cl.getD y 0 = cl.getD b 0) := by
  rw [get_merge hW hcl hx, get_merge hW hcl hy] at h
  split_ifs at h with h₁ h₂ h₂
  · exact Or.inl (h₁.trans h₂.symm)
  · exact Or.inr (Or.inl ⟨h₁, h.symm⟩)
  · exact Or.inr (Or.inr ⟨h, h₂⟩)
  · exact Or.inl h

private theorem leaders_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    {a b : ℕ} (ha : a ∈ pts) (hb : b ∈ pts) (hne : cl.getD a 0 ≠ cl.getD b 0) :
    (leaders (relabelLabels cl (cl.getD b 0) (cl.getD a 0)) pts).length + 1 =
      (leaders cl pts).length := by
  have hl : leaders (relabelLabels cl (cl.getD b 0) (cl.getD a 0)) pts =
      (leaders cl pts).filter (· != cl.getD b 0) := by
    rw [leaders, leaders, List.filter_filter]
    refine List.filter_congr fun p hp => Bool.eq_iff_iff.2 ?_
    simp only [get_merge hW hcl hp, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    split_ifs with h
    · exact ⟨fun h' => absurd ((hcl.idem a ha).symm.trans (h' ▸ h)) hne,
        fun ⟨hne', e⟩ => absurd (e.symm.trans h) hne'⟩
    · exact ⟨fun e => ⟨fun h' => h (e.trans h'), e⟩, And.right⟩
  have hmem : cl.getD b 0 ∈ leaders cl pts :=
    List.mem_filter.2 ⟨hcl.mem b hb, decide_eq_true (hcl.idem b hb)⟩
  have hnd : (leaders cl pts).Nodup := hW.nodup.filter _
  rw [hl, ← hnd.erase_eq_filter, List.length_erase_of_mem hmem]
  exact Nat.sub_add_cancel (List.length_pos_of_mem hmem)

private def closureRel (pts : List ℕ) (st : ClosureState) (x y : ℕ) : Prop :=
  (x ∈ pts ∧ y ∈ pts ∧ st.labels.getD x 0 = st.labels.getD y 0) ∨ ⟨x, y⟩ ∈ st.pending

private structure ClosureInv (n : ℕ) (G : PermGroupGen) (pts : List ℕ) (u v : ℕ)
    (st : ClosureState) : Prop where
  labels : LabelsOK n pts st.labels
  pend : ∀ q ∈ st.pending, q.fst ∈ pts ∧ q.snd ∈ pts
  joined : EqvGen (closureRel pts st) u v
  stable : ∀ g ∈ G.gens, ∀ a ∈ pts, ∀ b ∈ pts,
    st.labels.getD a 0 = st.labels.getD b 0 →
      EqvGen (closureRel pts st) (g.applyNat a) (g.applyNat b)

private def ClosureSound (pts : List ℕ) (F : ℕ → ℕ → Prop) (st : ClosureState) : Prop :=
  Refines pts st.labels F ∧ ∀ q ∈ st.pending, F q.fst q.snd

private def closurePot (s : ℕ) (pts : List ℕ) (st : ClosureState) : ℕ :=
  st.pending.length + (s + 1) * (leaders st.labels pts).length

private theorem eqvGen_of_le {r p : ℕ → ℕ → Prop} (h : ∀ x y, r x y → EqvGen p x y) {a b : ℕ}
    (hab : EqvGen r a b) : EqvGen p a b :=
  (EqvGen.equivalence p).eqvGen_iff.1 (hab.mono h)

private theorem eq_of_eqvGen_rel_nil {cl : List ℕ} {x y : ℕ}
    (h : EqvGen (closureRel pts ⟨cl, []⟩) x y) : cl.getD x 0 = cl.getD y 0 :=
  ((⟨fun _ => rfl, Eq.symm, Eq.trans⟩ :
    Equivalence fun a b => cl.getD a 0 = cl.getD b 0).eqvGen_iff).1
    (h.mono fun _ _ hxy =>
      Or.elim hxy (fun h => h.2.2) fun h => absurd h List.not_mem_nil)

private theorem closeStep_drop {u v : ℕ} {st : ClosureState} {q : PointPair}
    {rest : List PointPair} (hI : ClosureInv n G pts u v st) (hp : st.pending = q :: rest)
    (he : st.labels.getD q.fst 0 = st.labels.getD q.snd 0) :
    ClosureInv n G pts u v ⟨st.labels, rest⟩ ∧
      closurePot G.gens.length pts ⟨st.labels, rest⟩ < closurePot G.gens.length pts st ∧
      ∀ F, ClosureSound pts F st → ClosureSound pts F ⟨st.labels, rest⟩ := by
  rcases st with ⟨cl, _⟩
  cases hp
  have hab := hI.pend q List.mem_cons_self
  have hle : ∀ x y, closureRel pts ⟨cl, q :: rest⟩ x y →
      EqvGen (closureRel pts ⟨cl, rest⟩) x y := fun _ _ h => h.elim
    (fun h => EqvGen.rel _ _ (Or.inl h))
    (fun h => (List.mem_cons.1 h).elim
      (fun hq => hq.symm.subst (motive := fun p => EqvGen (closureRel pts ⟨cl, rest⟩) p.fst p.snd)
        (EqvGen.rel _ _ (Or.inl ⟨hab.1, hab.2, he⟩)))
      fun h => EqvGen.rel _ _ (Or.inr h))
  exact ⟨⟨hI.labels, fun r hr => hI.pend r (List.mem_cons_of_mem _ hr), eqvGen_of_le hle hI.joined,
      fun g hg x hx y hy hxy => eqvGen_of_le hle (hI.stable g hg x hx y hy hxy)⟩,
    Nat.add_lt_add_right (Nat.lt_succ_self _) _,
    fun F hF => ⟨hF.1, fun r hr => hF.2 r (List.mem_cons_of_mem _ hr)⟩⟩

private theorem refines_merge (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    {a b : ℕ} (ha : a ∈ pts) (hb : b ∈ pts) {R : ℕ → ℕ → Prop} (hReq : Equivalence R)
    (hR : Refines pts cl R) (hRab : R a b) :
    Refines pts (relabelLabels cl (cl.getD b 0) (cl.getD a 0)) R := fun x hx y hy hxy => by
  rcases eq_or_of_merge hW hcl hx hy hxy with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hR x hx y hy h
  · exact hReq.trans (hR x hx b hb h₁) (hReq.trans (hReq.symm hRab) (hR a ha y hy h₂.symm))
  · exact hReq.trans (hR x hx a ha h₁) (hReq.trans hRab (hR b hb y hy h₂.symm))

private theorem closeStep_merge (hW : Win n G pts) {u v : ℕ} {st : ClosureState} {q : PointPair}
    {rest : List PointPair} (hI : ClosureInv n G pts u v st) (hp : st.pending = q :: rest)
    (hne : st.labels.getD q.fst 0 ≠ st.labels.getD q.snd 0) :
    let st' : ClosureState :=
      ⟨relabelLabels st.labels (st.labels.getD q.snd 0) (st.labels.getD q.fst 0),
        pairImages G q.fst q.snd ++ rest⟩
    ClosureInv n G pts u v st' ∧
      closurePot G.gens.length pts st' < closurePot G.gens.length pts st ∧
      Coarser pts st.labels st'.labels ∧
      ∀ F, InvRel G pts F → ClosureSound pts F st → ClosureSound pts F st' := by
  rcases st with ⟨cl, _⟩
  cases hp
  have hab := hI.pend q List.mem_cons_self
  set cl' := relabelLabels cl (cl.getD q.snd 0) (cl.getD q.fst 0)
  set pend' := pairImages G q.fst q.snd ++ rest
  have hco := coarser_merge hW hI.labels q.fst q.snd
  have hjoin := joins_merge hW hI.labels hab.1 hab.2 hne
  have hle : ∀ x y, closureRel pts ⟨cl, q :: rest⟩ x y →
      EqvGen (closureRel pts ⟨cl', pend'⟩) x y := fun _ _ h => h.elim
    (fun ⟨hx, hy, h⟩ => EqvGen.rel _ _ (Or.inl ⟨hx, hy, hco _ hx _ hy h⟩))
    (fun h => (List.mem_cons.1 h).elim
      (fun hq => hq.symm.subst
        (motive := fun p => EqvGen (closureRel pts ⟨cl', pend'⟩) p.fst p.snd)
        (EqvGen.rel _ _ (Or.inl ⟨hab.1, hab.2, hjoin⟩)))
      fun h => EqvGen.rel _ _ (Or.inr (List.mem_append_right _ h)))
  refine ⟨⟨labelsOK_merge hW hI.labels hab.1 hne, fun r hr => (List.mem_append.1 hr).elim
      (fun hr => let ⟨g, hg, h⟩ := List.mem_map.1 hr
        h ▸ ⟨hW.maps g hg q.fst hab.1, hW.maps g hg q.snd hab.2⟩)
      fun hr => hI.pend r (List.mem_cons_of_mem _ hr),
    eqvGen_of_le hle hI.joined, fun g hg => refines_merge hW hI.labels hab.1 hab.2
      ⟨fun _ => EqvGen.refl _, fun h => EqvGen.symm _ _ h, fun h₁ h₂ => EqvGen.trans _ _ _ h₁ h₂⟩
      (fun x hx y hy hxy => eqvGen_of_le hle (hI.stable g hg x hx y hy hxy))
      (EqvGen.rel _ _ (Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))))⟩, ?_, hco,
    fun F hF hS => ⟨refines_merge hW hI.labels hab.1 hab.2 hF.1 hS.1 (hS.2 q List.mem_cons_self),
      fun r hr => (List.mem_append.1 hr).elim
        (fun hr => let ⟨g, hg, h⟩ := List.mem_map.1 hr
          h ▸ hF.2 g hg q.fst hab.1 q.snd hab.2 (hS.2 q List.mem_cons_self))
        fun hr => hS.2 r (List.mem_cons_of_mem _ hr)⟩⟩
  simp only [closurePot, cl', pend', List.length_append, List.length_cons, pairImages,
    List.length_map, ← leaders_merge hW hI.labels hab.1 hab.2 hne, Nat.mul_succ]
  omega

private theorem iter_closeStep (hW : Win n G pts) {u v : ℕ} :
    ∀ (m : ℕ) (st : ClosureState), ClosureInv n G pts u v st →
      closurePot G.gens.length pts st < m →
      ClosureInv n G pts u v ((closeStep G)^[m] st) ∧
        ((closeStep G)^[m] st).pending = [] ∧
        Coarser pts st.labels ((closeStep G)^[m] st).labels ∧
        ∀ F, InvRel G pts F → ClosureSound pts F st →
          ClosureSound pts F ((closeStep G)^[m] st)
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, st, hI, hm => by
    rw [Function.iterate_succ_apply]
    rcases hp : st.pending with _ | ⟨q, rest⟩
    · have hfix : closeStep G st = st := by simp only [closeStep, hp]
      rw [hfix, Function.iterate_fixed hfix]
      exact ⟨hI, hp, fun _ _ _ _ h => h, fun _ _ h => h⟩
    · by_cases he : st.labels.getD q.fst 0 = st.labels.getD q.snd 0
      · obtain ⟨hI', hpot, hS⟩ := closeStep_drop hI hp he
        rw [show closeStep G st = ⟨st.labels, rest⟩ by simp only [closeStep, hp, he, ↓reduceIte]]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := iter_closeStep hW m _ hI' (by omega)
        exact ⟨h₁, h₂, h₃, fun F hF hS₀ => h₄ F hF (hS F hS₀)⟩
      · obtain ⟨hI', hpot, hco, hS⟩ := closeStep_merge hW hI hp he
        rw [show closeStep G st = ⟨relabelLabels st.labels (st.labels.getD q.snd 0)
            (st.labels.getD q.fst 0), pairImages G q.fst q.snd ++ rest⟩ by
          simp only [closeStep, hp, he, ↓reduceIte]]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := iter_closeStep hW m _ hI' (by omega)
        exact ⟨h₁, h₂, hco.trans h₃, fun F hF hS₀ => h₄ F hF (hS F hF hS₀)⟩

/-- **Partition-closure specification:** `partitionClosure G pts cl u v` is the finest
`G`-invariant partition on `pts` coarser than `cl` that merges `u` and `v`. -/
theorem closure_spec (hW : Win n G pts) {cl : List ℕ} (hcl : LabelsOK n pts cl)
    (hst : Stable G pts cl) {u v : ℕ} (hu : u ∈ pts) (hv : v ∈ pts) :
    LabelsOK n pts (partitionClosure G pts cl u v) ∧
      Stable G pts (partitionClosure G pts cl u v) ∧
      Coarser pts cl (partitionClosure G pts cl u v) ∧
      (partitionClosure G pts cl u v).getD u 0 = (partitionClosure G pts cl u v).getD v 0 ∧
      ∀ F, InvRel G pts F → Refines pts cl F → F u v →
        Refines pts (partitionClosure G pts cl u v) F := by
  have hI : ClosureInv n G pts u v ⟨cl, [⟨u, v⟩]⟩ :=
    ⟨hcl, fun q hq => List.mem_singleton.1 hq ▸ ⟨hu, hv⟩,
      EqvGen.rel _ _ (Or.inr List.mem_cons_self),
      fun g hg a ha b hb hab => EqvGen.rel _ _
        (Or.inl ⟨hW.maps g hg a ha, hW.maps g hg b hb, hst g hg a ha b hb hab⟩)⟩
  have hpot : closurePot G.gens.length pts ⟨cl, [⟨u, v⟩]⟩ <
      closeFuel G.gens.length pts.length := by
    have hle := Nat.mul_le_mul_left (G.gens.length + 1)
      (List.length_filter_le (fun p => decide (cl.getD p 0 = p)) pts)
    simp only [closurePot, closeFuel, leaders, List.length_singleton]
    omega
  obtain ⟨hI', hnil, hco, hS⟩ := iter_closeStep hW _ _ hI hpot
  rw [partitionClosure]
  set st := (closeStep G)^[closeFuel G.gens.length pts.length] ⟨cl, [⟨u, v⟩]⟩
  rcases st with ⟨cl', pend⟩
  simp only at hnil hI' hco hS ⊢
  subst hnil
  refine ⟨hI'.labels,
    fun g hg a ha b hb hab => eq_of_eqvGen_rel_nil (hI'.stable g hg a ha b hb hab),
    hco, eq_of_eqvGen_rel_nil hI'.joined, fun F hF hR hFuv => ?_⟩
  exact (hS F hF ⟨hR, fun q hq => List.mem_singleton.1 hq ▸ hFuv⟩).1

end ClosureProofs

/-! ### 4. Maximal-block pass invariants and correctness (`maxLabels_spec`) -/

/-- `oneClass cl pts u = true` iff every window point has the same label as `u`. -/
@[simp, scoped grind =] theorem oneClass_eq_true_iff {cl pts : List ℕ} {u : ℕ} :
    oneClass cl pts u = true ↔ ∀ p ∈ pts, cl.getD p 0 = cl.getD u 0 := by
  simp only [oneClass, List.all_eq_true, decide_eq_true_eq]

/-- Invariant of the maximal-block pass after processing the prefix `done`. -/
structure MaxPassInv (n : ℕ) (G : PermGroupGen) (pts : List ℕ) (u : ℕ) (done : List ℕ)
    (cl : List ℕ) : Prop where
  /-- Current labels are valid on `pts`. -/
  labels : LabelsOK n pts cl
  /-- Current labels are invariant under `G.gens`. -/
  stable : Stable G pts cl
  /-- At least two distinct classes remain on `pts`. -/
  two : ∃ p ∈ pts, cl.getD p 0 ≠ cl.getD u 0
  /-- Every processed point is in `u`'s class or collapses the partition to one class. -/
  maximal : ∀ v ∈ done, cl.getD v 0 = cl.getD u 0 ∨
    oneClass (partitionClosure G pts cl u v) pts u = true

section MaxPassProofs

variable {n : ℕ} {G : PermGroupGen} {pts : List ℕ}

private theorem oneClass_closure_mono (hW : Win n G pts) {cl cl' : List ℕ}
    (hcl : LabelsOK n pts cl) (hst : Stable G pts cl) (hcl' : LabelsOK n pts cl')
    (hst' : Stable G pts cl') (hco : Coarser pts cl cl') {u v : ℕ} (hu : u ∈ pts) (hv : v ∈ pts)
    (h : oneClass (partitionClosure G pts cl u v) pts u = true) :
    oneClass (partitionClosure G pts cl' u v) pts u = true := by
  obtain ⟨-, hst₂, hco₂, hj₂, -⟩ := closure_spec hW hcl' hst' hu hv
  obtain ⟨-, -, -, -, hmin⟩ := closure_spec hW hcl hst hu hv
  have hF : InvRel G pts fun a b =>
      (partitionClosure G pts cl' u v).getD a 0 = (partitionClosure G pts cl' u v).getD b 0 :=
    ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, hst₂⟩
  have hR := hmin _ hF (fun a ha b hb hab => hco₂ a ha b hb (hco a ha b hb hab)) hj₂
  rw [oneClass_eq_true_iff] at h ⊢
  exact fun p hp => hR p hp u hu (h p hp)

private theorem maxBlocksStep_spec (hW : Win n G pts) {u v : ℕ} (hu : u ∈ pts) (hv : v ∈ pts)
    {done cl : List ℕ} (hdone : ∀ v' ∈ done, v' ∈ pts) (hI : MaxPassInv n G pts u done cl) :
    MaxPassInv n G pts u (done ++ [v]) (maxBlocksStep G pts u cl v) := by
  unfold maxBlocksStep
  by_cases h₁ : cl.getD v 0 = cl.getD u 0
  · simp only [h₁, ↓reduceIte]
    refine ⟨hI.labels, hI.stable, hI.two, fun v' hv' => ?_⟩
    rcases List.mem_append.1 hv' with hv' | hv'
    · exact hI.maximal v' hv'
    · exact Or.inl ((List.mem_singleton.1 hv').symm ▸ h₁)
  · simp only [h₁, ↓reduceIte]
    by_cases h₂ : oneClass (partitionClosure G pts cl u v) pts u = true
    · simp only [h₂, ↓reduceIte]
      refine ⟨hI.labels, hI.stable, hI.two, fun v' hv' => ?_⟩
      rcases List.mem_append.1 hv' with hv' | hv'
      · exact hI.maximal v' hv'
      · exact Or.inr ((List.mem_singleton.1 hv').symm ▸ h₂)
    · simp only [h₂, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hcl', hst', hco, hj, -⟩ := closure_spec hW hI.labels hI.stable hu hv
      refine ⟨hcl', hst', ?_, fun v' hv' => ?_⟩
      · rw [oneClass_eq_true_iff] at h₂
        push Not at h₂
        exact h₂
      · rcases List.mem_append.1 hv' with hv' | hv'
        · rcases hI.maximal v' hv' with h | h
          · exact Or.inl (hco v' (hdone v' hv') u hu h)
          · exact Or.inr (oneClass_closure_mono hW hI.labels hI.stable hcl' hst' hco hu
              (hdone v' hv') h)
        · exact Or.inl ((List.mem_singleton.1 hv').symm ▸ hj.symm)

private theorem foldl_maxBlocksStep (hW : Win n G pts) {u : ℕ} (hu : u ∈ pts) :
    ∀ (l done cl : List ℕ), (∀ v ∈ l, v ∈ pts) → (∀ v ∈ done, v ∈ pts) →
      MaxPassInv n G pts u done cl →
      MaxPassInv n G pts u (done ++ l) (l.foldl (maxBlocksStep G pts u) cl)
  | [], _, _, _, _, hI => by simpa only [List.append_nil, List.foldl_nil] using hI
  | v :: l, done, cl, hl, hdone, hI => by
    have h := foldl_maxBlocksStep hW hu l (done ++ [v]) (maxBlocksStep G pts u cl v)
      (fun v' hv' => hl v' (List.mem_cons_of_mem _ hv'))
      (fun v' hv' => (List.mem_append.1 hv').elim (hdone v')
        fun h => List.mem_singleton.1 h ▸ hl v List.mem_cons_self)
      (maxBlocksStep_spec hW hu (hl v List.mem_cons_self) hdone hI)
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using h

/-- **Maximal-block pass correctness:** whenever `pts` contains at least two points, `maxLabels`
produces valid, `G`-stable, nontrivial labels on `pts` such that merging `u` with any point
outside its class collapses the entire window to one class. -/
theorem maxLabels_spec (hW : Win n G pts) {u : ℕ} (hu : u ∈ pts) (htwo : ∃ p ∈ pts, p ≠ u) :
    MaxPassInv n G pts u pts (maxLabels n G pts u) := by
  have hdis : LabelsOK n pts (discreteLabels n) :=
    ⟨discreteLabels_length n, fun p hp => by rw [discreteLabels_getD (hW.lt p hp)]; exact hp,
      fun p hp => by rw [discreteLabels_getD (hW.lt p hp), discreteLabels_getD (hW.lt p hp)]⟩
  have hst : Stable G pts (discreteLabels n) := fun _ _ a ha b hb hab => by
    rw [discreteLabels_getD (hW.lt a ha), discreteLabels_getD (hW.lt b hb)] at hab
    rw [hab]
  obtain ⟨p, hp, hpu⟩ := htwo
  have h₀ : MaxPassInv n G pts u [] (discreteLabels n) :=
    ⟨hdis, hst, ⟨p, hp, by
      rw [discreteLabels_getD (hW.lt p hp), discreteLabels_getD (hW.lt u hu)]
      exact hpu⟩, fun _ hv => absurd hv List.not_mem_nil⟩
  simpa only [maxLabels, List.nil_append] using
    foldl_maxBlocksStep hW hu pts [] (discreteLabels n) (fun _ h => h)
      (fun _ h => absurd h List.not_mem_nil) h₀

end MaxPassProofs

/-! ### 5. Concrete block lists, block-index homomorphism, and primitivity -/

/-- A concrete block list `bs` partitions `pts` into nonempty blocks, listing every point once. -/
def IsBlockList (pts : List ℕ) (bs : List (List ℕ)) : Prop :=
  bs.flatten.Perm pts ∧ ∀ b ∈ bs, b ≠ []

/-- Pointwise characterization of `IsBlockList`. -/
theorem isBlockList_iff {pts : List ℕ} {bs : List (List ℕ)} :
    IsBlockList pts bs ↔ bs.flatten.Perm pts ∧ ∀ b ∈ bs, b ≠ [] := by
  rfl

/-- Interpret a concrete block list `bs` as a list of subsets of `Fin n`. -/
@[expose] def blockSets (n : ℕ) (bs : List (List ℕ)) : List (Set (Fin n)) :=
  bs.map fun b => {i : Fin n | i.val ∈ b}

/-- First point of each block in `bs` (defaulting to `0` on empty blocks). -/
@[expose] def blockReps (bs : List (List ℕ)) : List ℕ :=
  bs.map fun b => b.headD 0

/-- Index of the first block in `bs` containing `u`. -/
@[expose] def blockIndexOf (bs : List (List ℕ)) (u : ℕ) : ℕ :=
  bs.findIdx fun b => decide (u ∈ b)

/-- Length of `blockReps bs` equals `bs.length`. -/
@[simp, scoped grind =] theorem blockReps_length (bs : List (List ℕ)) :
    (blockReps bs).length = bs.length :=
  List.length_map _

/-- Length of `blockSets n bs` equals `bs.length`. -/
@[simp, scoped grind =] theorem blockSets_length (n : ℕ) (bs : List (List ℕ)) :
    (blockSets n bs).length = bs.length :=
  List.length_map _

/-- Length of `blocksOf cl pts` equals `(leaders cl pts).length`. -/
@[simp, scoped grind =] theorem blocksOf_length (cl pts : List ℕ) :
    (blocksOf cl pts).length = (leaders cl pts).length :=
  List.length_map _

/-- Membership characterization for `leaders`. -/
@[simp, scoped grind =] theorem mem_leaders {cl pts : List ℕ} {l : ℕ} :
    l ∈ leaders cl pts ↔ l ∈ pts ∧ cl.getD l 0 = l := by
  simp only [leaders, List.mem_filter, decide_eq_true_eq]

/-- Membership characterization for `blocksOf`. -/
theorem mem_blocksOf {cl pts b : List ℕ} :
    b ∈ blocksOf cl pts ↔
      ∃ l ∈ leaders cl pts, b = pts.filter fun p => decide (cl.getD p 0 = l) := by
  simp only [blocksOf, List.mem_map]
  exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩⟩

/-- Two window points lie in a common block of `blocksOf cl pts` iff they share the same label. -/
theorem mem_blocksOf_iff {n : ℕ} {pts cl : List ℕ} (hcl : LabelsOK n pts cl) {p q : ℕ}
    (hp : p ∈ pts) (hq : q ∈ pts) :
    (∃ b ∈ blocksOf cl pts, p ∈ b ∧ q ∈ b) ↔ cl.getD p 0 = cl.getD q 0 := by
  constructor
  · rintro ⟨b, hb, hpb, hqb⟩
    obtain ⟨l, -, rfl⟩ := mem_blocksOf.1 hb
    rw [List.mem_filter, decide_eq_true_eq] at hpb hqb
    exact hpb.2.trans hqb.2.symm
  · intro h
    refine ⟨pts.filter fun r => decide (cl.getD r 0 = cl.getD p 0),
      mem_blocksOf.2 ⟨cl.getD p 0, mem_leaders.2 ⟨hcl.mem p hp, hcl.idem p hp⟩, rfl⟩,
      List.mem_filter.2 ⟨hp, decide_eq_true rfl⟩, List.mem_filter.2 ⟨hq, decide_eq_true h.symm⟩⟩

/-- `blocksOf cl pts` is a concrete `IsBlockList` for `pts`. -/
theorem isBlockList_blocksOf {n : ℕ} {pts cl : List ℕ} (hnd : pts.Nodup)
    (hcl : LabelsOK n pts cl) : IsBlockList pts (blocksOf cl pts) := by
  refine ⟨?_, fun b hb => ?_⟩
  · have hnd' : (blocksOf cl pts).flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun b hb => ?_, ?_⟩
      · obtain ⟨l, -, rfl⟩ := mem_blocksOf.1 hb
        exact hnd.filter _
      · unfold blocksOf
        rw [List.pairwise_map]
        refine (hnd.filter _).imp fun {l l'} hne p hp hp' => ?_
        rw [List.mem_filter, decide_eq_true_eq] at hp hp'
        exact hne (hp.2.symm.trans hp'.2)
    refine (List.perm_ext_iff_of_nodup hnd' hnd).2 fun p => ?_
    rw [List.mem_flatten]
    constructor
    · rintro ⟨b, hb, hpb⟩
      obtain ⟨l, -, rfl⟩ := mem_blocksOf.1 hb
      exact (List.mem_filter.1 hpb).1
    · intro hp
      exact ⟨_, mem_blocksOf.2 ⟨cl.getD p 0, mem_leaders.2 ⟨hcl.mem p hp, hcl.idem p hp⟩, rfl⟩,
        List.mem_filter.2 ⟨hp, decide_eq_true rfl⟩⟩
  · obtain ⟨l, hl, rfl⟩ := mem_blocksOf.1 hb
    rw [mem_leaders] at hl
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hl.1, decide_eq_true hl.2⟩)

/-- If some point lies outside `u`'s class, `blocksOf cl pts` has at least two blocks. -/
theorem two_le_length_blocksOf {n : ℕ} {pts cl : List ℕ} (hcl : LabelsOK n pts cl) {u : ℕ}
    (hu : u ∈ pts) (h : ∃ p ∈ pts, cl.getD p 0 ≠ cl.getD u 0) :
    2 ≤ (blocksOf cl pts).length := by
  obtain ⟨p, hp, hpu⟩ := h
  rw [blocksOf_length]
  have h1 : cl.getD p 0 ∈ leaders cl pts := mem_leaders.2 ⟨hcl.mem p hp, hcl.idem p hp⟩
  have h2 : cl.getD u 0 ∈ leaders cl pts := mem_leaders.2 ⟨hcl.mem u hu, hcl.idem u hu⟩
  cases hL : leaders cl pts with
  | nil =>
    rw [hL] at h1
    exact absurd h1 List.not_mem_nil
  | cons a tl =>
    cases tl with
    | nil =>
      rw [hL, List.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hpu
    | cons _ _ =>
      simp only [List.length_cons]
      omega

/-- Any `IsBlockList` for `pts` decodes to a `StringIso.IsBlockPartition` on `Fin n`. -/
theorem isBlockPartition_blockSets {n : ℕ} {pts : List ℕ} {bs : List (List ℕ)}
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs) :
    StringIso.IsBlockPartition {i : Fin n | i.val ∈ pts} (blockSets n bs) := by
  have hndf : bs.flatten.Nodup := hbs.1.nodup_iff.2 hnd
  refine ⟨?_, fun B hB => ?_, ?_⟩
  · ext u
    simp only [StringIso.mem_seqUnion, blockSets, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hu⟩
      exact hbs.1.mem_iff.1 (List.mem_flatten.2 ⟨b, hb, hu⟩)
    · intro hu
      obtain ⟨b, hb, hub⟩ := List.mem_flatten.1 (hbs.1.mem_iff.2 hu)
      exact ⟨_, ⟨b, hb, rfl⟩, hub⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil b (hbs.2 b hb)
    exact ⟨⟨u, hlt u (hbs.1.mem_iff.1 (List.mem_flatten.2 ⟨b, hb, hu⟩))⟩, hu⟩
  · rw [blockSets, List.pairwise_map]
    refine (List.nodup_flatten.1 hndf).2.imp fun hdisj => Set.disjoint_left.2 fun u hu₁ hu₂ =>
      hdisj hu₁ hu₂

/-- Generator-level label stability lifts to the entire generated subgroup `G.toSubgroupAt`. -/
theorem stable_toSubgroupAt {n : ℕ} {G : PermGroupGen} {pts cl : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid)
    (hmaps : ∀ g ∈ G.gens, ∀ p ∈ pts, g.applyNat p ∈ pts) (hst : Stable G pts cl)
    {π : Perm (Fin n)} (hπ : π ∈ G.toSubgroupAt hG_deg hG) (a : Fin n) (ha : a.val ∈ pts) :
    (π a).val ∈ pts ∧
      ∀ b : Fin n, b.val ∈ pts → cl.getD a.val 0 = cl.getD b.val 0 →
        cl.getD (π a).val 0 = cl.getD (π b).val 0 := by
  let M : Submonoid (Perm (Fin n)) :=
    { carrier := {σ | ∀ x : Fin n, x.val ∈ pts → (σ x).val ∈ pts ∧
        ∀ y : Fin n, y.val ∈ pts → cl.getD x.val 0 = cl.getD y.val 0 →
          cl.getD (σ x).val 0 = cl.getD (σ y).val 0}
      one_mem' := fun _ hx => ⟨hx, fun _ _ h => h⟩
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ x hx => by
        obtain ⟨hx₂, hs₂⟩ := h₂ x hx
        obtain ⟨hx₁, hs₁⟩ := h₁ _ hx₂
        exact ⟨hx₁, fun y hy hxy => hs₁ _ (h₂ y hy).1 (hs₂ y hy hxy)⟩ }
  have hgen : {σ : Perm (Fin n) | ∃ (g : FinPerm) (hg : g ∈ G.gens),
      σ = g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2} ⊆ M := by
    rintro _ ⟨g, hg, rfl⟩ x hx
    rw [FinPerm.toPermAt_apply]
    refine ⟨hmaps g hg _ hx, fun y hy hxy => ?_⟩
    rw [FinPerm.toPermAt_apply]
    exact hst g hg _ hx _ hy hxy
  rw [PermGroupGen.toSubgroupAt_eq_closure, ← Subgroup.mem_toSubmonoid,
    Subgroup.closure_toSubmonoid_of_finite] at hπ
  exact (Submonoid.closure_le.2 hgen) hπ a ha

/-- `G.toSubgroupAt` permutes the blocks `blockSets n (blocksOf cl pts)` of stable labels. -/
theorem permutesBlocks_blocksOf {n : ℕ} {G : PermGroupGen} {pts cl : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hW : Win n G pts) (hcl : LabelsOK n pts cl)
    (hst : Stable G pts cl) :
    StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n (blocksOf cl pts)) := by
  rw [StringIso.permutesBlocks_iff]
  intro g hg B hB
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
  obtain ⟨l, hl, rfl⟩ := mem_blocksOf.1 hb
  rw [mem_leaders] at hl
  have hgl := stable_toSubgroupAt hG_deg hG hW.maps hst hg ⟨l, hW.lt l hl.1⟩ hl.1
  let b' := pts.filter fun p => decide (cl.getD p 0 = cl.getD (g ⟨l, hW.lt l hl.1⟩).val 0)
  have hb' : b' ∈ blocksOf cl pts :=
    mem_blocksOf.2 ⟨cl.getD (g ⟨l, hW.lt l hl.1⟩).val 0,
      mem_leaders.2 ⟨hcl.mem _ hgl.1, hcl.idem _ hgl.1⟩, rfl⟩
  refine ⟨{i : Fin n | i.val ∈ b'}, List.mem_map.2 ⟨b', hb', rfl⟩, fun u hu => ?_⟩
  rw [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hu ⊢
  obtain ⟨hgu, -⟩ := stable_toSubgroupAt hG_deg hG hW.maps hst hg u hu.1
  exact ⟨hgu, (hgl.2 u hu.1 (hl.2.trans hu.2.symm)).symm⟩

section BlockHom

variable {n : ℕ} {pts : List ℕ} {bs : List (List ℕ)} {G : Subgroup (Perm (Fin n))}

/-- Every point in a block of `bs` belongs to `pts`. -/
theorem mem_of_block (hbs : IsBlockList pts bs) {t : ℕ} (ht : t < bs.length) {u : ℕ}
    (hu : u ∈ bs[t]) : u ∈ pts :=
  hbs.1.mem_iff.1 (List.mem_flatten.2 ⟨bs[t], List.getElem_mem ht, hu⟩)

/-- The representative `(blockReps bs).getD t 0` belongs to block `bs[t]`. -/
theorem blockReps_mem (hbs : IsBlockList pts bs) {t : ℕ} (ht : t < bs.length) :
    (blockReps bs).getD t 0 ∈ bs[t] := by
  have hne := hbs.2 bs[t] (List.getElem_mem ht)
  rw [blockReps, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  exact List.mem_cons_self

/-- `blockIndexOf bs u` recovers the unique block index `t` containing `u`. -/
theorem blockIndexOf_eq (hnd : pts.Nodup) (hbs : IsBlockList pts bs) {t : ℕ} (ht : t < bs.length)
    {u : ℕ} (hu : u ∈ bs[t]) : blockIndexOf bs u = t := by
  have hndf : bs.flatten.Nodup := hbs.1.nodup_iff.2 hnd
  clear hnd hbs
  induction bs generalizing t with
  | nil => exact absurd ht (Nat.not_lt_zero _)
  | cons b tl ih =>
    rw [List.flatten_cons, List.nodup_append] at hndf
    cases t with
    | zero =>
      simp only [blockIndexOf, List.findIdx_cons]
      have hmem : u ∈ b := by simpa only [List.getElem_cons_zero] using hu
      simp only [hmem, decide_true, ↓reduceIte]
    | succ t =>
      simp only [blockIndexOf, List.findIdx_cons]
      have ht' : t < tl.length := Nat.lt_of_succ_lt_succ ht
      have hmem : u ∈ tl[t]'ht' := by simpa only [List.getElem_cons_succ] using hu
      have hnot : u ∉ b := fun hb =>
        hndf.2.2 u hb u (List.mem_flatten.2 ⟨tl[t]'ht', List.getElem_mem ht', hmem⟩) rfl
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Nat.succ (ih ht' hmem hndf.2.1)

/-- Block membership determines the block index uniquely. -/
theorem block_unique (hnd : pts.Nodup) (hbs : IsBlockList pts bs) {t t' : ℕ}
    (ht : t < bs.length) (ht' : t' < bs.length) {u : ℕ} (hu : u ∈ bs[t]) (hu' : u ∈ bs[t']) :
    t = t' := by
  rw [← blockIndexOf_eq hnd hbs ht hu, ← blockIndexOf_eq hnd hbs ht' hu']

/-- The block index containing `g` applied to the representative of block `t`. -/
@[expose] def blockMap (n : ℕ) (bs : List (List ℕ)) (g : Perm (Fin n)) (t : ℕ) : ℕ :=
  if h : (blockReps bs).getD t 0 < n then
    blockIndexOf bs (g ⟨(blockReps bs).getD t 0, h⟩).val
  else 0

/-- An element of `G` permuting `bs` maps block `t` into block `blockMap n bs g t`. -/
theorem blockMap_spec (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs)) {g : Perm (Fin n)} (hg : g ∈ G)
    {t : ℕ} (ht : t < bs.length) :
    ∃ ht' : blockMap n bs g t < bs.length,
      ∀ u : Fin n, u.val ∈ bs[t] → (g u).val ∈ bs[blockMap n bs g t] := by
  obtain ⟨B', hB', himg⟩ := (StringIso.permutesBlocks_iff.1 hG) g hg _
    (List.mem_map.2 ⟨bs[t], List.getElem_mem ht, rfl⟩)
  obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hB'
  obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hb'
  have hr : (blockReps bs).getD t 0 < n := hlt _ (mem_of_block hbs ht (blockReps_mem hbs ht))
  have hbm : blockMap n bs g t = t' := by
    unfold blockMap
    rw [dite_eq_left hr]
    exact blockIndexOf_eq hnd hbs ht' (himg ⟨_, hr⟩ (blockReps_mem hbs ht))
  exact ⟨hbm.symm ▸ ht', fun u hu => by
    have h' := himg u hu
    simp only [hbm]
    exact h'⟩

/-- `blockIndexOf` of any mapped point of block `t` equals `blockMap n bs g t`. -/
theorem blockMap_eq (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs)) {g : Perm (Fin n)} (hg : g ∈ G)
    {t : ℕ} (ht : t < bs.length) {u : Fin n} (hu : u.val ∈ bs[t]) :
    blockIndexOf bs (g u).val = blockMap n bs g t := by
  obtain ⟨ht', himg⟩ := blockMap_spec hnd hlt hbs hG hg ht
  exact blockIndexOf_eq hnd hbs ht' (himg u hu)

private theorem blockMap_one (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hbs : IsBlockList pts bs) {t : ℕ} (ht : t < bs.length) : blockMap n bs 1 t = t := by
  have hr : (blockReps bs).getD t 0 < n := hlt _ (mem_of_block hbs ht (blockReps_mem hbs ht))
  unfold blockMap
  rw [dite_eq_left hr]
  exact blockIndexOf_eq hnd hbs ht (blockReps_mem hbs ht)

private theorem blockMap_mul (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hbs : IsBlockList pts bs) (hG : StringIso.PermutesBlocks G (blockSets n bs))
    {g h : Perm (Fin n)} (hg : g ∈ G) (hh : h ∈ G) {t : ℕ} (ht : t < bs.length) :
    blockMap n bs (g * h) t = blockMap n bs g (blockMap n bs h t) := by
  obtain ⟨ht₁, himg₁⟩ := blockMap_spec hnd hlt hbs hG hh ht
  have hr : (blockReps bs).getD t 0 < n := hlt _ (mem_of_block hbs ht (blockReps_mem hbs ht))
  have hu : (h ⟨_, hr⟩).val ∈ bs[blockMap n bs h t] := himg₁ _ (blockReps_mem hbs ht)
  rw [← blockMap_eq hnd hlt hbs hG hg ht₁ hu]
  unfold blockMap
  rw [dite_eq_left hr]
  rfl

/-- Induced homomorphism `G →* Equiv.Perm (Fin bs.length)` acting on block indices. -/
def blockHom (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs)) : G →* Perm (Fin bs.length) where
  toFun g :=
    { toFun := fun t => ⟨blockMap n bs g t.val, (blockMap_spec hnd hlt hbs hG g.property t.isLt).1⟩
      invFun := fun t =>
        ⟨blockMap n bs (g⁻¹ : G) t.val, (blockMap_spec hnd hlt hbs hG (g⁻¹ : G).property t.isLt).1⟩
      left_inv := fun t => Fin.ext <| by
        change blockMap n bs (g⁻¹ : G) (blockMap n bs g t.val) = t.val
        rw [← blockMap_mul hnd hlt hbs hG (g⁻¹ : G).property g.property t.isLt, Subgroup.coe_inv,
          inv_mul_cancel, blockMap_one hnd hlt hbs t.isLt]
      right_inv := fun t => Fin.ext <| by
        change blockMap n bs g (blockMap n bs (g⁻¹ : G) t.val) = t.val
        rw [← blockMap_mul hnd hlt hbs hG g.property (g⁻¹ : G).property t.isLt, Subgroup.coe_inv,
          mul_inv_cancel, blockMap_one hnd hlt hbs t.isLt] }
  map_one' := by
    ext t
    exact blockMap_one hnd hlt hbs t.isLt
  map_mul' g h := by
    ext t
    exact blockMap_mul hnd hlt hbs hG g.property h.property t.isLt

/-- Evaluation formula for `blockHom` on block index `t`. -/
@[simp, scoped grind =] theorem blockHom_apply (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hbs : IsBlockList pts bs) (hG : StringIso.PermutesBlocks G (blockSets n bs))
    (g : G) (t : Fin bs.length) :
    (blockHom hnd hlt hbs hG g t).val = blockMap n bs g t.val := by
  rfl

/-- The block action of a transitive group is transitive on block indices. -/
theorem exists_blockHom_eq (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs))
    (htr : StringIso.IsTransitiveOn G {i : Fin n | i.val ∈ pts}) (t t' : Fin bs.length) :
    ∃ g : G, blockHom hnd hlt hbs hG g t = t' := by
  have hp := blockReps_mem hbs t.isLt
  have hq := blockReps_mem hbs t'.isLt
  have hp' := mem_of_block hbs t.isLt hp
  have hq' := mem_of_block hbs t'.isLt hq
  obtain ⟨g, hg, hgt⟩ := (StringIso.isTransitiveOn_iff.1 htr) ⟨_, hlt _ hp'⟩ hp' ⟨_, hlt _ hq'⟩ hq'
  refine ⟨⟨g, hg⟩, Fin.ext ?_⟩
  rw [blockHom_apply, ← blockMap_eq hnd hlt hbs hG hg t.isLt (u := ⟨_, hlt _ hp'⟩) hp, hgt]
  exact blockIndexOf_eq hnd hbs t'.isLt hq

/-- Every block of a transitive group has size `pts.length / bs.length`. -/
theorem length_block_mul (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs))
    (htr : StringIso.IsTransitiveOn G {i : Fin n | i.val ∈ pts}) {b : List ℕ} (hb : b ∈ bs) :
    b.length * bs.length = pts.length := by
  have hle (t t' : Fin bs.length) : bs[t.val].length ≤ bs[t'.val].length := by
    obtain ⟨g, hg⟩ := exists_blockHom_eq hnd hlt hbs hG htr t t'
    obtain ⟨_, himg⟩ := blockMap_spec hnd hlt hbs hG g.property t.isLt
    have hbm : blockMap n bs g t.val = t'.val := by
      simpa only [blockHom_apply] using congrArg Fin.val hg
    let f : ℕ → ℕ := fun p => if h : p < n then (g.val ⟨p, h⟩).val else p
    have hnd_b : bs[t.val].Nodup :=
      (List.nodup_flatten.1 (hbs.1.nodup_iff.2 hnd)).1 _ (List.getElem_mem _)
    have hinj : ∀ p ∈ bs[t.val], ∀ q ∈ bs[t.val], f p = f q → p = q := fun p hp q hq hpq => by
      have hpn := hlt p (mem_of_block hbs t.isLt hp)
      have hqn := hlt q (mem_of_block hbs t.isLt hq)
      simp only [f, hpn, hqn, ↓reduceDIte] at hpq
      exact congrArg Fin.val (g.val.injective (Fin.ext hpq))
    have hsub := (List.subperm_of_subset (hnd_b.map_on hinj) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hpn := hlt p (mem_of_block hbs t.isLt hp)
      simp only [f, hpn, ↓reduceDIte]
      have hmem := himg ⟨p, hpn⟩ hp
      simpa only [hbm] using hmem).length_le
    simpa only [List.length_map] using hsub
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
  have hall : ∀ b' ∈ bs, b'.length = bs[t].length := fun b' hb' => by
    obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hb'
    exact le_antisymm (hle ⟨t', ht'⟩ ⟨t, ht⟩) (hle ⟨t, ht⟩ ⟨t', ht'⟩)
  rw [← hbs.1.length_eq, List.length_flatten, List.map_congr_left hall, List.map_const',
    List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- The kernel of `blockHom` is `StringIso.blockKernel G (blockSets n bs)`. -/
theorem blockHom_eq_one_iff (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hG : StringIso.PermutesBlocks G (blockSets n bs)) (g : G) :
    blockHom hnd hlt hbs hG g = 1 ↔
      (g : Perm (Fin n)) ∈ StringIso.blockKernel G (blockSets n bs) := by
  rw [StringIso.mem_blockKernel_of_finite (fun _ _ => Set.toFinite _)]
  constructor
  · intro h
    refine ⟨g.property, fun B hB u hu => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨_, himg⟩ := blockMap_spec hnd hlt hbs hG g.property ht
    have he : blockMap n bs g t = t := by
      have hval := congrArg (fun π : Perm (Fin bs.length) => (π ⟨t, ht⟩).val) h
      simpa only [blockHom_apply, Perm.coe_one, id_eq] using hval
    have hgu := himg u hu
    simp only [he] at hgu
    exact hgu
  · intro h
    ext t
    rw [blockHom_apply, Perm.coe_one, id_eq]
    have hr : (blockReps bs).getD t.val 0 < n :=
      hlt _ (mem_of_block hbs t.isLt (blockReps_mem hbs t.isLt))
    unfold blockMap
    rw [dite_eq_left hr]
    have hmem := h.2 _ (List.mem_map.2 ⟨bs[t.val], List.getElem_mem t.isLt, rfl⟩)
      ⟨_, hr⟩ (blockReps_mem hbs t.isLt)
    exact blockIndexOf_eq hnd hbs t.isLt hmem

/-- **Index factorization:** the order of `(blockHom ...).range` times the order of
`StringIso.blockKernel G (blockSets n bs)` equals `Nat.card G`. -/
theorem card_range_mul_card_blockKernel (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hbs : IsBlockList pts bs) (hG : StringIso.PermutesBlocks G (blockSets n bs)) :
    Nat.card (blockHom hnd hlt hbs hG).range *
        Nat.card (StringIso.blockKernel G (blockSets n bs)) = Nat.card G := by
  have hker : Nat.card (blockHom hnd hlt hbs hG).ker =
      Nat.card (StringIso.blockKernel G (blockSets n bs)) :=
    Nat.card_congr
      { toFun := fun g => ⟨(g : G), (blockHom_eq_one_iff hnd hlt hbs hG g).1 g.property⟩
        invFun := fun g => ⟨⟨g.val, StringIso.blockKernel_le G _ g.property⟩,
          (blockHom_eq_one_iff hnd hlt hbs hG ⟨g.val, _⟩).2 g.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hker, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

end BlockHom

section Primitivity

private theorem isInvariant_of_win {n : ℕ} {G : PermGroupGen} {pts : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hW : Win n G pts) :
    StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts} := by
  rw [PermGroupGen.toSubgroupAt_eq_closure, StringIso.isInvariant_closure_iff (Set.toFinite _)]
  rintro _ ⟨g, hg, rfl⟩ u hu
  simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using hW.maps g hg u.val hu

private def winSubMulAction {n : ℕ} {G : PermGroupGen} {pts : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hW : Win n G pts) :
    SubMulAction (G.toSubgroupAt hG_deg hG) (Fin n) where
  carrier := {i : Fin n | i.val ∈ pts}
  smul_mem' g _ hx := (isInvariant_of_win hG_deg hG hW).apply_mem g.property hx

private theorem block_maximal_of_maxPass {n : ℕ} {G : PermGroupGen} {pts cl : List ℕ} {u : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hW : Win n G pts) (hcl : LabelsOK n pts cl)
    (hst : Stable G pts cl) (hu : u ∈ pts)
    (htr : StringIso.IsTransitiveOn (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts})
    (hmax : ∀ v ∈ pts, cl.getD v 0 = cl.getD u 0 ∨
      oneClass (partitionClosure G pts cl u v) pts u = true)
    (B' : Set (winSubMulAction hG_deg hG hW))
    (hB' : MulAction.IsBlock (G.toSubgroupAt hG_deg hG) B')
    (hssub : {x : winSubMulAction hG_deg hG hW | cl.getD u 0 = cl.getD x.val.val 0} ⊂ B') :
    B' = Set.univ := by
  let H := G.toSubgroupAt hG_deg hG
  let subW := winSubMulAction hG_deg hG hW
  let u₀ : subW := ⟨⟨u, hW.lt u hu⟩, hu⟩
  obtain ⟨v, hvB', hvB₀⟩ := Set.exists_of_ssubset hssub
  have hone := oneClass_eq_true_iff.1 ((hmax v.val.val v.property).resolve_left (hvB₀ ∘ Eq.symm))
  let F : ℕ → ℕ → Prop := fun a b => a = b ∨
    ∃ (g : H) (xa xb : subW), xa.val.val = a ∧ xb.val.val = b ∧ xa ∈ g • B' ∧ xb ∈ g • B'
  have hsame (g g' : H) {x : subW} (hx : x ∈ g • B') (hx' : x ∈ g' • B') : g • B' = g' • B' :=
    by_contra fun hne => Set.disjoint_left.1 (hB' hne) hx hx'
  have hFeq : Equivalence F := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (Or.inl ∘ Eq.symm) fun ⟨g, x, y, hx, hy, h1, h2⟩ =>
      Or.inr ⟨g, y, x, hy, hx, h2, h1⟩,
    fun h₁ h₂ => h₁.elim (· ▸ h₂) fun ⟨g, x, y, hx, hy, h1, h2⟩ =>
      h₂.elim (· ▸ Or.inr ⟨g, x, y, hx, hy, h1, h2⟩) fun ⟨g', y', z, hy', hz, h2', h3⟩ =>
        Or.inr ⟨g, x, z, hx, hz, h1,
          hsame g g' h2 ((Subtype.ext (Fin.ext (hy.trans hy'.symm)) : y = y') ▸ h2') ▸ h3⟩⟩
  have hFinv : InvRel G pts F := ⟨hFeq, fun p hp _ _ _ _ hab =>
    hab.elim (fun h => Or.inl (congrArg p.applyNat h)) fun ⟨g, x, y, hx, hy, h1, h2⟩ =>
      let g₀ : H := ⟨p.toPermAt ((hG p hp).1.trans hG_deg) (hG p hp).2,
        G.mem_toSubgroupAt_of_mem_gens hG_deg hG hp⟩
      Or.inr ⟨g₀ * g, g₀ • x, g₀ • y, (FinPerm.toPermAt_apply _ _ _ _).trans (congrArg _ hx),
        (FinPerm.toPermAt_apply _ _ _ _).trans (congrArg _ hy),
        mul_smul g₀ g B' ▸ Set.smul_mem_smul_set h1,
        mul_smul g₀ g B' ▸ Set.smul_mem_smul_set h2⟩⟩
  have hFref : Refines pts cl F := fun a ha b hb hab => by
    obtain ⟨g, hg, hga⟩ := (StringIso.isTransitiveOn_iff.1 htr) u₀.val hu ⟨a, hW.lt a ha⟩ ha
    let gH : H := ⟨g, hg⟩
    exact Or.inr ⟨gH, ⟨⟨a, hW.lt a ha⟩, ha⟩, ⟨⟨b, hW.lt b hb⟩, hb⟩, rfl, rfl,
      ⟨u₀, hssub.subset rfl, Subtype.ext hga⟩, ⟨gH⁻¹ • ⟨⟨b, hW.lt b hb⟩, hb⟩, hssub.subset <|
        (show (g⁻¹ ⟨a, hW.lt a ha⟩).val = u from congrArg Fin.val
          (hga ▸ Equiv.symm_apply_apply g u₀.val)) ▸ (stable_toSubgroupAt hG_deg hG hW.maps hst
            (H.inv_mem hg) ⟨a, hW.lt a ha⟩ ha).2 ⟨b, hW.lt b hb⟩ hb hab,
        smul_inv_smul gH _⟩⟩
  have hR := (closure_spec hW hcl hst hu v.property).2.2.2.2 F hFinv hFref
    (Or.inr ⟨1, u₀, v, rfl, rfl, (one_smul H B').symm ▸ hssub.subset rfl,
      (one_smul H B').symm ▸ hvB'⟩)
  exact Set.eq_univ_of_forall fun x =>
    (hR x.val.val x.property u hu (hone x.val.val x.property)).elim
      (fun hxu => hssub.subset (show cl.getD u 0 = cl.getD x.val.val 0 by rw [hxu]))
      fun ⟨g, xa, xb, hxa, hxb, hxa', hxb'⟩ =>
        ((hsame g 1 ((Subtype.ext (Fin.ext hxb) : xb = u₀) ▸ hxb')
          ((one_smul H B').symm ▸ hssub.subset rfl)).trans (one_smul H B')) ▸
          (Subtype.ext (Fin.ext hxa) : xa = x) ▸ hxa'

/-- **Preprimitivity of the maximal block quotient action** (reusing
`Cslib.GroupTheory.Perm.isPreprimitive_blockOrbit_iff_maximal`,
`Cslib.GroupTheory.Perm.isPreprimitive_of_equivariant`, and
`Cslib.GroupTheory.Perm.isBlock_setOf_equiv_of_smul_invariant`). -/
theorem isPreprimitive_blocksOf {n : ℕ} {G : PermGroupGen} {pts cl : List ℕ} {u : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hW : Win n G pts) (hcl : LabelsOK n pts cl)
    (hst : Stable G pts cl) (hu : u ∈ pts)
    (htr : StringIso.IsTransitiveOn (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts})
    (hmax : ∀ v ∈ pts, cl.getD v 0 = cl.getD u 0 ∨
      oneClass (partitionClosure G pts cl u v) pts u = true) :
    MulAction.IsPreprimitive
      (blockHom hW.nodup hW.lt (isBlockList_blocksOf hW.nodup hcl)
        (permutesBlocks_blocksOf hG_deg hG hW hcl hst)).range
      (Fin (blocksOf cl pts).length) := by
  let H := G.toSubgroupAt hG_deg hG
  let subW := winSubMulAction hG_deg hG hW
  let bs := blocksOf cl pts
  have hbs := isBlockList_blocksOf hW.nodup hcl
  have hpb := permutesBlocks_blocksOf hG_deg hG hW hcl hst
  let φ := blockHom hW.nodup hW.lt hbs hpb
  have : MulAction.IsPretransitive H subW := ⟨fun x y =>
    let ⟨g, hg, hxy⟩ := (StringIso.isTransitiveOn_iff.1 htr) x.val x.property y.val y.property
    ⟨⟨g, hg⟩, Subtype.ext hxy⟩⟩
  let B₀ : Set subW := {x : subW | cl.getD u 0 = cl.getD x.val.val 0}
  have hB₀ : MulAction.IsBlock H B₀ := Cslib.GroupTheory.Perm.isBlock_setOf_equiv_of_smul_invariant
    (r := fun x y : subW => cl.getD x.val.val 0 = cl.getD y.val.val 0)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun g x y hxy => (stable_toSubgroupAt hG_deg hG hW.maps hst g.property x.val x.property).2
      y.val y.property hxy) ⟨⟨u, hW.lt u hu⟩, hu⟩
  have : MulAction.IsPreprimitive H (MulAction.orbit H B₀) :=
    (Cslib.GroupTheory.Perm.isPreprimitive_blockOrbit_iff_maximal hB₀
      ⟨⟨⟨u, hW.lt u hu⟩, hu⟩, rfl⟩).2 (block_maximal_of_maxPass hG_deg hG hW hcl hst hu htr hmax)
  let blockSet (t : Fin bs.length) : Set subW := {x : subW | x.val.val ∈ bs[t.val]}
  have hsub (g : H) (t : Fin bs.length) : g • blockSet t ⊆ blockSet (φ g t) :=
    fun _ ⟨y, hy, hgy⟩ => hgy ▸ (blockMap_spec hW.nodup hW.lt hbs hpb g.property t.isLt).2 y.val hy
  have heq (g : H) (t : Fin bs.length) : blockSet (φ g t) = g • blockSet t :=
    Set.Subset.antisymm (fun x hx => ⟨g⁻¹ • x, by
      simpa only [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.coe_one, id_eq] using
        hsub g⁻¹ (φ g t) (Set.smul_mem_smul_set hx),
      smul_inv_smul g x⟩) (hsub g t)
  obtain ⟨i₀, hi₀, hbi₀⟩ := List.getElem_of_mem (mem_blocksOf.2
    ⟨cl.getD u 0, mem_leaders.2 ⟨hcl.mem u hu, hcl.idem u hu⟩, rfl⟩)
  have ht₀ : blockSet ⟨i₀, hi₀⟩ = B₀ := Set.ext fun x => by
    simpa only [blockSet, B₀, bs, hbi₀, Set.mem_ofPred_eq, List.mem_filter,
      show x.val.val ∈ pts from x.property, true_and, decide_eq_true_eq] using eq_comm
  have hmem_orb (t : Fin bs.length) : blockSet t ∈ MulAction.orbit H B₀ :=
    let ⟨g, hg⟩ := exists_blockHom_eq hW.nodup hW.lt hbs hpb htr ⟨i₀, hi₀⟩ t
    ⟨g, ((congrArg (g • ·) ht₀.symm).trans (heq g ⟨i₀, hi₀⟩).symm).trans (congrArg blockSet hg)⟩
  refine Cslib.GroupTheory.Perm.isPreprimitive_of_equivariant φ
    (Equiv.ofBijective (fun t => ⟨blockSet t, hmem_orb t⟩)
      ⟨fun t₁ t₂ h => Fin.ext <|
         let h1 := blockReps_mem hbs t₁.isLt
         block_unique hW.nodup hbs t₁.isLt t₂.isLt h1 ((Set.ext_iff.1 (congrArg Subtype.val h)
           ⟨⟨_, hW.lt _ (mem_of_block hbs t₁.isLt h1)⟩, mem_of_block hbs t₁.isLt h1⟩).1 h1),
       fun C => let ⟨g, hg⟩ := C.property
         ⟨φ g ⟨i₀, hi₀⟩, Subtype.ext ((heq g ⟨i₀, hi₀⟩).trans ((congrArg (g • ·) ht₀).trans hg))⟩⟩)
    fun g t => Subtype.ext (heq g t)

private theorem win_of_valid {n : ℕ} {G : PermGroupGen} {pts : List ℕ} (hG_deg : G.deg = n)
    (hG : G.Valid) (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hinv : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts}) :
    Win n G pts := by
  refine ⟨hnd, hlt, fun g hg p hp => ?_⟩
  have h := hinv.apply_mem (G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg) (u := ⟨p, hlt p hp⟩) hp
  change (g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2 ⟨p, hlt p hp⟩).val ∈ pts at h
  rwa [FinPerm.toPermAt_apply] at h

/-- **Maximal nontrivial block system specification:** for a valid group `G` acting transitively on
a duplicate-free invariant window `pts` of at least two points, `maxBlocks n G pts` returns a
concrete block list permuted by `G`, with at least two blocks of equal size, on which `G` acts
preprimitively. -/
theorem maxBlocks_spec {n : ℕ} {G : PermGroupGen} {pts : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n)
    (hinv : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts})
    (htr : StringIso.IsTransitiveOn (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ pts})
    (htwo : 2 ≤ pts.length) :
    ∃ (hbs : IsBlockList pts (maxBlocks n G pts))
      (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG)
        (blockSets n (maxBlocks n G pts))),
      2 ≤ (maxBlocks n G pts).length ∧
      (∀ b ∈ maxBlocks n G pts, b.length * (maxBlocks n G pts).length = pts.length) ∧
      MulAction.IsPreprimitive (blockHom hnd hlt hbs hpb).range
        (Fin (maxBlocks n G pts).length) := by
  cases pts with
  | nil =>
    simp only [List.length_nil] at htwo
    omega
  | cons u rest =>
    have hrest : rest ≠ [] := fun h => by
      subst h
      simp only [List.length_cons, List.length_nil] at htwo
      omega
    have hW := win_of_valid hG_deg hG hnd hlt hinv
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil rest hrest
    have hpu : p ≠ u := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hp)
    have hI := maxLabels_spec hW List.mem_cons_self ⟨p, List.mem_cons_of_mem _ hp, hpu⟩
    have hbs := isBlockList_blocksOf hnd hI.labels
    have hpb := permutesBlocks_blocksOf hG_deg hG hW hI.labels hI.stable
    exact ⟨hbs, hpb, two_le_length_blocksOf hI.labels List.mem_cons_self hI.two,
      fun b hb => length_block_mul hnd hlt hbs hpb htr hb,
      isPreprimitive_blocksOf hG_deg hG hW hI.labels hI.stable List.mem_cons_self htr
        hI.maximal⟩

end Primitivity

/-! ### 6. Native `MultiTapeTM` polynomial-time certificates -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `discreteLabels` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_discreteLabels {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => discreteLabels (n x)) encIn (encList encUnary) := by
  polytime [discreteLabels]

/-- `relabelLabels` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_relabelLabels {cl : γ → List ℕ} {cb ca : γ → ℕ}
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hcb : ComputableInPolyTime cb encIn encUnary)
    (hca : ComputableInPolyTime ca encIn encUnary) :
    ComputableInPolyTime (fun x => relabelLabels (cl x) (cb x) (ca x))
      encIn (encList encUnary) := by
  polytime [relabelLabels]

/-- `pairImages` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pairImages {G : γ → PermGroupGen} {a b : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => pairImages (G x) (a x) (b x))
      encIn (encList encPointPair) := by
  polytime [pairImages]

/-- `closeStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_closeStep {G : γ → PermGroupGen} {st : γ → ClosureState}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hst : ComputableInPolyTime st encIn encClosureState) :
    ComputableInPolyTime (fun x => closeStep (G x) (st x)) encIn encClosureState := by
  have hcond : ComputableInPolyTime (fun x => (st x).pending.isEmpty) encIn encBool := by polytime
  have hstep : ComputableInPolyTime
      (fun x =>
        let q := (st x).pending.headD default
        let ca := (st x).labels.getD q.fst 0
        let cb := (st x).labels.getD q.snd 0
        if decide (ca = cb) then ClosureState.mk (st x).labels (st x).pending.tail
        else ClosureState.mk (relabelLabels (st x).labels cb ca)
          (pairImages (G x) q.fst q.snd ++ (st x).pending.tail))
      encIn encClosureState := by
    polytime
  exact (hcond.ite' hst hstep).of_enc_eq fun x => by
    unfold closeStep
    cases (st x).pending with
    | nil => rfl
    | cons q rest =>
      by_cases h : (st x).labels.getD q.fst 0 = (st x).labels.getD q.snd 0 <;>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, h, decide_true, decide_false]

/-- `closeFuel` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_closeFuel {s m : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => closeFuel (s x) (m x)) encIn encUnary := by
  polytime [closeFuel]

private structure ClosureInput where
  group : PermGroupGen
  pts : List ℕ
  labels : List ℕ
  u : ℕ
  v : ℕ

private enc_structure encClosureInput : ClosureInput where
  group : encPermGroupGen,
  pts : (encList encUnary),
  labels : (encList encUnary),
  u : encUnary,
  v : encUnary

private theorem computableInPolyTime_partitionClosure_raw :
    ComputableInPolyTime
      (fun inp : ClosureInput => partitionClosure inp.group inp.pts inp.labels inp.u inp.v)
      encClosureInput (encList encUnary) := by
  refine encClosureState_labels_polyTime (iterateWith_spec (par := ClosureInput.group)
    (count := fun inp => closeFuel inp.group.gens.length inp.pts.length)
    (init := fun inp => ClosureState.mk inp.labels [⟨inp.u, inp.v⟩])
    (step := closeStep) (by fun_prop) (by polytime) (by polytime) (by fun_prop)
    (fun inp t st => let L := (encClosureInput inp).length
      st.labels.length = inp.labels.length ∧ (∀ c ∈ st.labels, c ≤ L) ∧
        st.pending.length ≤ 1 + t * inp.group.gens.length ∧
        ∀ q ∈ st.pending, q.fst ≤ L ∧ q.snd ≤ L)
    (fun inp => ⟨rfl, fun c hc => by
        have h := (SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          inp.labels c hc).trans (encClosureInput_labels_length_le inp)
        enc_len at h,
      by simp only [List.length_singleton, zero_mul, Nat.add_zero, le_refl],
      fun q hq => List.mem_singleton.1 hq ▸ by
        have hu := encClosureInput_u_length_le inp
        have hv := encClosureInput_v_length_le inp
        exact ⟨by enc_len at hu, by enc_len at hv⟩⟩)
    (fun inp t st _ ⟨hlen, hcl, hplen, hpend⟩ => by
      refine ⟨(closeStep_labels_length inp.group st).trans hlen,
        closeStep_labels_mem_le inp.group st hcl, ?_⟩
      rcases st with ⟨cl, _ | ⟨q, rest⟩⟩
      · exact ⟨Nat.zero_le _, fun _ hr => absurd hr List.not_mem_nil⟩
      · simp only [closeStep]
        split_ifs
        · exact ⟨(Nat.le_of_succ_le hplen).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) 1),
            fun r hr => hpend r (List.mem_cons_of_mem _ hr)⟩
        · refine ⟨?_, fun r hr => (List.mem_append.1 hr).elim (fun hr =>
            let ⟨g, hg, h⟩ := List.mem_map.1 hr
            let hB := ((PermSizeBound.of_mem_permGroupGen hg).mono
              (encClosureInput_group_length_le inp)).2.2
            h ▸ ⟨List.getD_le_of_forall_le hB _, List.getD_le_of_forall_le hB _⟩)
            fun hr => hpend r (List.mem_cons_of_mem _ hr)⟩
          simp only [List.length_cons, List.length_append, pairImages, List.length_map,
            Nat.succ_mul] at hplen ⊢
          omega)
    (size := fun inp => let L := (encClosureInput inp).length
      2 * (L * (2 * L + 1)) + 1 +
        (1 + ((L + 1) * L + 2) * L) * (2 * (2 * L + 1 + (2 * L + 1)) + 1))
    (by growth_poly)
    (fun inp t st ht ⟨hlen, hcl, hplen, hpend⟩ => by
      set L := (encClosureInput inp).length
      have hgs : inp.group.gens.length ≤ L := (length_le_length_encList encFinPerm _).trans
        ((encPermGroupGen_gens_length_le inp.group).trans (encClosureInput_group_length_le inp))
      have hfuel : closeFuel inp.group.gens.length inp.pts.length ≤ (L + 1) * L + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hgs 1)
          ((length_le_length_encList encUnary _).trans (encClosureInput_pts_length_le inp))) 2
      have hlab_enc : (encList encUnary st.labels).length ≤ L * (2 * L + 1) :=
        length_encList_unary_le (hlen ▸ (length_le_length_encList encUnary _).trans
          (encClosureInput_labels_length_le inp)) hcl
      have hpend_enc : (encList encPointPair st.pending).length ≤
          (1 + ((L + 1) * L + 2) * L) * (2 * (2 * L + 1 + (2 * L + 1)) + 1) :=
        length_encList_le_mul encPointPair
          (hplen.trans (Nat.add_le_add_left (Nat.mul_le_mul (ht.trans hfuel) hgs) 1))
          fun q hq => by
            have ⟨h1, h2⟩ := hpend q hq
            enc_len [encPointPair_apply, encPointPairFields]
      enc_len [encClosureState_apply, encClosureStateFields])).1

/-- `partitionClosure` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_partitionClosure {G : γ → PermGroupGen}
    {pts cl : γ → List ℕ} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => partitionClosure (G x) (pts x) (cl x) (u x) (v x))
      encIn (encList encUnary) :=
  computableInPolyTime_partitionClosure_raw.comp
    (encClosureInput_mk_polyTime hG hpts hcl hu hv)

/-- `oneClass` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oneClass {cl pts : γ → List ℕ} {u : γ → ℕ}
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => oneClass (cl x) (pts x) (u x)) encIn encBool := by
  polytime [oneClass]

/-- `maxBlocksStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_maxBlocksStep {G : γ → PermGroupGen}
    {pts cl : γ → List ℕ} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => maxBlocksStep (G x) (pts x) (u x) (cl x) (v x))
      encIn (encList encUnary) := by
  polytime [maxBlocksStep]

private structure MaxLabelsParam where
  group : PermGroupGen
  pts : List ℕ
  u : ℕ

private enc_structure encMaxLabelsParam : MaxLabelsParam where
  group : encPermGroupGen,
  pts : (encList encUnary),
  u : encUnary

private structure MaxLabelsInput where
  deg : ℕ
  group : PermGroupGen
  pts : List ℕ
  u : ℕ

private enc_structure encMaxLabelsInput : MaxLabelsInput where
  deg : encUnary,
  group : encPermGroupGen,
  pts : (encList encUnary),
  u : encUnary

private theorem computableInPolyTime_maxLabels_raw :
    ComputableInPolyTime (fun inp : MaxLabelsInput => maxLabels inp.deg inp.group inp.pts inp.u)
      encMaxLabelsInput (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun ((par, cl), v) => maxBlocksStep par.group par.pts par.u cl v)
      (encProd (encProd encMaxLabelsParam (encList encUnary)) encUnary)
      (encList encUnary) := by polytime
  exact foldlWith_inv
    (par := fun inp : MaxLabelsInput => MaxLabelsParam.mk inp.group inp.pts inp.u)
    (list := fun inp : MaxLabelsInput => inp.pts)
    (init := fun inp : MaxLabelsInput => discreteLabels inp.deg)
    (step := fun p cl v => maxBlocksStep p.group p.pts p.u cl v)
    (by polytime) (by fun_prop) (by fun_prop) hstep
    (fun inp cl => cl.length = inp.deg ∧ ∀ c ∈ cl, c ≤ inp.deg)
    (fun inp => ⟨discreteLabels_length inp.deg,
      fun c hc => (List.mem_range.1 hc).le⟩)
    (fun inp cl v _ ⟨hlen, hle⟩ => by
      dsimp only [maxBlocksStep]
      split_ifs
      · exact ⟨hlen, hle⟩
      · exact ⟨hlen, hle⟩
      · exact ⟨(partitionClosure_length _ _ _ _ _).trans hlen,
          partitionClosure_mem_le _ _ _ _ _ hle⟩)
    (size := fun inp => (encMaxLabelsInput inp).length * (2 * (encMaxLabelsInput inp).length + 1))
    (by growth_poly)
    (fun inp cl ⟨hlen, hle⟩ => by
      have hd : inp.deg ≤ (encMaxLabelsInput inp).length := by
        have h := encMaxLabelsInput_deg_length_le inp
        enc_len at h
      exact length_encList_unary_le (hlen ▸ hd) fun c hc => (hle c hc).trans hd)

/-- `maxLabels` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_maxLabels {n : γ → ℕ} {G : γ → PermGroupGen}
    {pts : γ → List ℕ} {u : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => maxLabels (n x) (G x) (pts x) (u x))
      encIn (encList encUnary) :=
  computableInPolyTime_maxLabels_raw.comp (encMaxLabelsInput_mk_polyTime hn hG hpts hu)

/-- `leaders` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_leaders {cl pts : γ → List ℕ}
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hpts : ComputableInPolyTime pts encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => leaders (cl x) (pts x)) encIn (encList encUnary) := by
  polytime [leaders]

/-- `blocksOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blocksOf {cl pts : γ → List ℕ}
    (hcl : ComputableInPolyTime cl encIn (encList encUnary))
    (hpts : ComputableInPolyTime pts encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => blocksOf (cl x) (pts x)) encIn encBlockList := by
  polytime [blocksOf]

/-- `maxBlocks` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_maxBlocks {n : γ → ℕ} {G : γ → PermGroupGen}
    {pts : γ → List ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hpts : ComputableInPolyTime pts encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => maxBlocks (n x) (G x) (pts x)) encIn encBlockList := by
  have hemp : ComputableInPolyTime (fun x => (pts x).isEmpty) encIn encBool :=
    (listIsEmpty' encUnary).comp hpts
  have hhead : ComputableInPolyTime (fun x => (pts x).headD 0) encIn encUnary :=
    listHeadDWithInput hpts (const 0)
  have hbody : ComputableInPolyTime
      (fun x => blocksOf (maxLabels (n x) (G x) (pts x) ((pts x).headD 0)) (pts x))
      encIn encBlockList := by fun_prop
  exact (hemp.ite' (const []) hbody).of_enc_eq fun x => by
    unfold maxBlocks
    cases pts x <;> rfl

/-- `blockReps` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blockReps {bs : γ → List (List ℕ)}
    (hbs : ComputableInPolyTime bs encIn encBlockList) :
    ComputableInPolyTime (fun x => blockReps (bs x)) encIn (encList encUnary) := by
  polytime [blockReps]

/-- `blockIndexOf` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blockIndexOf {bs : γ → List (List ℕ)} {u : γ → ℕ}
    (hbs : ComputableInPolyTime bs encIn encBlockList)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => blockIndexOf (bs x) (u x)) encIn encUnary :=
  findIdxWithInput (encB := encList encUnary) (pred := fun x b => decide (u x ∈ b)) hbs
    (by polytime)

end PolyTime

private example :
    let d4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 3, 0]⟩, ⟨4, [0, 3, 2, 1]⟩]⟩
    let c6 : PermGroupGen := ⟨6, [⟨6, [1, 2, 3, 4, 5, 0]⟩]⟩
    let s3 : PermGroupGen := ⟨3, [⟨3, [1, 0, 2]⟩, ⟨3, [0, 2, 1]⟩]⟩
    let a4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩, ⟨4, [1, 0, 3, 2]⟩]⟩
    let d4Sub : PermGroupGen := ⟨5, [⟨5, [0, 2, 3, 4, 1]⟩, ⟨5, [0, 1, 4, 3, 2]⟩]⟩
    maxBlocks 0 ⟨0, []⟩ [] = [] ∧
      maxBlocks 1 ⟨1, [FinPerm.id 1]⟩ [0] = [[0]] ∧
      maxBlocks 4 d4 [0, 1, 2, 3] = [[0, 2], [1, 3]] ∧
      maxBlocks 6 c6 [0, 1, 2, 3, 4, 5] = [[0, 2, 4], [1, 3, 5]] ∧
      maxBlocks 3 s3 [0, 1, 2] = [[0], [1], [2]] ∧
      maxBlocks 4 a4 [0, 1, 2, 3] = [[0], [1], [2], [3]] ∧
      maxBlocks 5 d4Sub [1, 2, 3, 4] = [[1, 3], [2, 4]] := by
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai.Luks
