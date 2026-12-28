/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.WLBridge

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time `2`-WL Refinement Stabilization

Native `Turing.MultiTapeTM` `ComputableInPolyTime` implementation of `2`-dimensional
Weisfeiler-Leman (`2`-WL) refinement stabilization for Babai's quasipolynomial Graph Isomorphism
algorithm ([Babai2017GraphIsomorphism]; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`), bridged directly to
`CslibFrontier.Foundations.Combinatorics.CoherentConfig.WLBridge`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.PairColoring`, `encPairColoring`,
  `PairColoring.Valid`, `PairColoring.isValid`, `PairColoring.getColor`, `PairColoring.toFun`,
  `PairColoring.ofFn`, `PairColoring.ofGraph`, `PairColoring.relabel`: framed concrete binary
  colorings on `Fin numVerts`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.wl2Init`, `wl2Step`, `wl2Stabilize`:
  canonical sort-and-rank `2`-WL initialization, single refinement round, and `n ^ 2`-round
  stabilization.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.computableInPolyTime_wl2Init`,
  `computableInPolyTime_wl2Step`, `computableInPolyTime_wl2Stabilize`: native
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates via `iterateWith_spec`,
  `mergeSortWithInput`, and `ComputableInPolyTime.list_lex_le`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.isCoherent2_wl2Stabilize`,
  `wl2Stabilize_refines`, `wl2Stabilize_relabel`, `isTwin2_wl2Stabilize_iff`,
  `wl2Stabilize_ofGraph_eq_iff`: exact coherence, refinement, permutation canonicity, twin
  preservation, and exact kernel equivalence with `CoherentConfig.stableWL2`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [WLArray.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/WLArray.lean)
  and
  [Coherent.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Solver/Coherent.lean).
  Modified per Apache-2.0 Section 4(b): replaced the `Array`-based PHOAS cost-language programs
  with native `cslib-frontier` `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over
  `enc_structure`-encoded `PairColoring`, stabilized `2`-WL in `n ^ 2` rounds via
  `iterateWith_spec`, reused Mathlib lexicographic ordering via `ComputableInPolyTime.list_lex_le`
  and `Foundations/Data/List` row-major helpers, and proved exact kernel agreement with
  `CoherentConfig.stableWL2`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 6.
* [CaiFurerImmerman1992], Section 5.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

open Finset Turing.MultiTapeTM ComputableInPolyTime Cslib.Combinatorics.CoherentConfig
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq)
open Cslib.SetPartition (blocks blocks_lt_of_lt blocks_le_card blocks_pos)

/-! ### 1. Concrete pair-coloring contract and row-major table helpers -/

/-- A concrete binary (pair) coloring on `Fin numVerts`, stored row-major as a flat list of
length `numVerts * numVerts` whose entry at `u * numVerts + v` is the color of `(u, v)`. -/
@[ext] structure PairColoring where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Row-major flat color table of length `numVerts * numVerts`. -/
  colors : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `PairColoring` with unary vertex count and unary-encoded pair colors. -/
enc_structure encPairColoring : PairColoring where
  numVerts : encUnary,
  colors : (encList encUnary)

attribute [fun_prop] encPairColoring_numVerts_polyTime encPairColoring_colors_polyTime
  encPairColoring_mk_polyTime

namespace PairColoring

/-- Validity of `PairColoring`: the flat table has exact length `numVerts * numVerts`. -/
structure Valid (C : PairColoring) : Prop where
  /-- Table length matches `numVerts * numVerts`. -/
  colors_length : C.colors.length = C.numVerts * C.numVerts

/-- Executable Boolean validity check for `PairColoring`. -/
@[expose] def isValid (C : PairColoring) : Bool :=
  decide (C.colors.length = C.numVerts * C.numVerts)

/-- `PairColoring.isValid` decides `PairColoring.Valid`. -/
@[simp, scoped grind =]
theorem isValid_eq_true_iff (C : PairColoring) : C.isValid = true ↔ C.Valid := by
  simp only [isValid, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.colors_length⟩

instance (C : PairColoring) : Decidable C.Valid :=
  decidable_of_iff _ (isValid_eq_true_iff C)

/-- `PairColoring.isValid` is computable in polynomial time on `encPairColoring`. -/
@[fun_prop]
theorem computableInPolyTime_isValid {γ : Type} {encIn : γ ↪ List Bool} {C : γ → PairColoring}
    (hC : ComputableInPolyTime C encIn encPairColoring) :
    ComputableInPolyTime (fun x => (C x).isValid) encIn encBool := by
  polytime [isValid]

/-- Look up the color of `(u, v)` in `C`, defaulting to `0` out of range. -/
@[expose] def getColor (C : PairColoring) (u v : ℕ) : ℕ :=
  C.colors.getD (u * C.numVerts + v) 0

/-- `PairColoring.getColor` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_getColor {γ : Type} {encIn : γ ↪ List Bool} {C : γ → PairColoring}
    {u v : γ → ℕ} (hC : ComputableInPolyTime C encIn encPairColoring)
    (hu : ComputableInPolyTime u encIn encUnary) (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => (C x).getColor (u x) (v x)) encIn encUnary := by
  polytime [getColor]

/-- Interpret `C` semantically as a binary coloring `Fin C.numVerts → Fin C.numVerts → ℕ`. -/
@[expose] def toFun (C : PairColoring) (u v : Fin C.numVerts) : ℕ :=
  C.getColor u.val v.val

/-- Build a concrete `PairColoring` from a pair function on `Fin n`. -/
@[expose] def ofFn {n : ℕ} (f : Fin n → Fin n → ℕ) : PairColoring :=
  ⟨n, (List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v⟩

/-- Build a concrete `PairColoring` from a finite simple graph `G : SimpleGraph (Fin n)`:
diagonal pairs receive `0`, edges receive `1`, and non-edges receive `2`. -/
@[expose] def ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : PairColoring :=
  ofFn fun u v => if u = v then 0 else if G.Adj u v then 1 else 2

/-- Relabel `C` by a vertex permutation `π : Equiv.Perm (Fin C.numVerts)`. -/
@[expose] def relabel (C : PairColoring) (π : Equiv.Perm (Fin C.numVerts)) : PairColoring :=
  ofFn fun u v => C.toFun (π.symm u) (π.symm v)

end PairColoring

private def tabulatePairs {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range n).flatMap fun u => (List.range n).map fun v => f u v

private theorem length_tabulatePairs {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) :
    (tabulatePairs n f).length = n * n := by
  rw [tabulatePairs, List.length_flatMap_of_forall_length_eq (k := n) (fun _ _ => by simp),
    List.length_range]

private theorem getElem_tabulatePairs {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    (tabulatePairs n f)[u * n + v]'(by rw [length_tabulatePairs]; exact List.mul_add_lt_sq hu hv) =
      f u v := by
  have h := List.getElem?_flatMap_mul_add (List.range n)
    (fun u => (List.range n).map fun v => f u v) n (fun _ _ => by simp) (by simpa using hu) hv
  have hlt : u * n + v < (tabulatePairs n f).length := by
    rw [length_tabulatePairs]; exact List.mul_add_lt_sq hu hv
  rw [← tabulatePairs, List.getElem?_eq_getElem hlt, List.getElem_range,
    List.getElem?_eq_getElem (by simpa using hv), List.getElem_map, List.getElem_range] at h
  exact Option.some.inj h

private theorem mem_tabulatePairs {α : Type*} {n : ℕ} {f : ℕ → ℕ → α} {a : α} :
    a ∈ tabulatePairs n f ↔ ∃ u < n, ∃ v < n, f u v = a := by
  simp only [tabulatePairs, List.mem_flatMap, List.mem_map, List.mem_range]

private theorem map_finRange_eq_range {α : Type*} (n : ℕ) (g : ℕ → α) :
    (List.finRange n).map (fun i : Fin n => g i.val) = (List.range n).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

/-- `PairColoring.ofFn` always satisfies `PairColoring.Valid`. -/
theorem PairColoring.ofFn_valid {n : ℕ} (f : Fin n → Fin n → ℕ) : (PairColoring.ofFn f).Valid where
  colors_length := List.length_flatMap_finRange f

/-- Evaluating `(PairColoring.ofFn f).toFun` recovers `f`. -/
@[simp, scoped grind =]
theorem PairColoring.ofFn_toFun {n : ℕ} (f : Fin n → Fin n → ℕ) (u v : Fin n) :
    (PairColoring.ofFn f).toFun u v = f u v := by
  have hlt : u.val * n + v.val < (PairColoring.ofFn f).colors.length := by
    rw [(ofFn_valid f).colors_length]
    exact List.mul_add_lt_sq u.isLt v.isLt
  change (PairColoring.ofFn f).colors.getD (u.val * n + v.val) 0 = f u v
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_flatMap_finRange f u v hlt

/-- `PairColoring.ofGraph G` is valid. -/
theorem PairColoring.ofGraph_valid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (PairColoring.ofGraph G).Valid :=
  PairColoring.ofFn_valid _

/-- Evaluating `(PairColoring.ofGraph G).toFun` encodes equality and graph adjacency. -/
@[simp, scoped grind =]
theorem PairColoring.ofGraph_toFun {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (PairColoring.ofGraph G).toFun u v = if u = v then 0 else if G.Adj u v then 1 else 2 :=
  PairColoring.ofFn_toFun _ u v

/-- `PairColoring.relabel` preserves validity. -/
theorem PairColoring.relabel_valid (C : PairColoring) (π : Equiv.Perm (Fin C.numVerts)) :
    (C.relabel π).Valid :=
  PairColoring.ofFn_valid _

/-- Evaluating `(C.relabel π).toFun` pulls back `C.toFun` along `π.symm`. -/
@[simp, scoped grind =]
theorem PairColoring.relabel_toFun (C : PairColoring) (π : Equiv.Perm (Fin C.numVerts))
    (u v : Fin C.numVerts) : (C.relabel π).toFun u v = C.toFun (π.symm u) (π.symm v) :=
  PairColoring.ofFn_toFun _ u v

/-! ### 2. Computable lexicographic sorting, signature compression, and `2`-WL stabilization -/

private def rankPalette {α : Type*} [DecidableEq α] [LinearOrder α] (sigs : List α) : List α :=
  (sigs.mergeSort fun a b => decide (a ≤ b)).eraseDupsBy fun a b => decide (a = b)

private def idxOfEq {α : Type*} [DecidableEq α] (l : List α) (a : α) : ℕ :=
  l.idxOf a

private def compressSigs {α : Type*} [DecidableEq α] [LinearOrder α] (sigs : List α) : List ℕ :=
  sigs.map fun s => idxOfEq (rankPalette sigs) s

private theorem mem_rankPalette_iff {α : Type*} [DecidableEq α] [LinearOrder α] {sigs : List α}
    {a : α} : a ∈ rankPalette sigs ↔ a ∈ sigs := by
  rw [rankPalette, List.mem_eraseDupsBy_eq,
    (List.mergeSort_perm sigs fun a b => decide (a ≤ b)).mem_iff]

private theorem length_rankPalette_le {α : Type*} [DecidableEq α] [LinearOrder α] (sigs : List α) :
    (rankPalette sigs).length ≤ sigs.length :=
  List.eraseDupsBy_sublist.length_le.trans
    (List.mergeSort_perm sigs fun a b => decide (a ≤ b)).length_eq.le

private theorem idxOfEq_rankPalette_eq_iff {α : Type*} [DecidableEq α] [LinearOrder α]
    {sigs : List α} {s₁ s₂ : α} (h₁ : s₁ ∈ sigs) (h₂ : s₂ ∈ sigs) :
    idxOfEq (rankPalette sigs) s₁ = idxOfEq (rankPalette sigs) s₂ ↔ s₁ = s₂ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  dsimp only [idxOfEq] at h
  have hl₁ := List.idxOf_lt_length_iff.mpr (mem_rankPalette_iff.mpr h₁)
  have hl₂ := List.idxOf_lt_length_iff.mpr (mem_rankPalette_iff.mpr h₂)
  rw [← List.getElem_idxOf hl₁, ← List.getElem_idxOf hl₂]; simp only [h]

private theorem mergeSort_eq_of_perm {α : Type*} [LinearOrder α] {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.mergeSort fun a b => decide (a ≤ b)) = l₂.mergeSort fun a b => decide (a ≤ b) := by
  have htr : ∀ a b c : α, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true :=
    fun _ _ _ h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))
  have htot : ∀ a b : α, (decide (a ≤ b) || decide (b ≤ a)) = true := fun a b =>
    (Bool.or_eq_true _ _).mpr <| (le_total a b).imp decide_eq_true decide_eq_true
  have hp1 := (List.pairwise_mergeSort htr htot l₁).imp fun hab => of_decide_eq_true hab
  have hp2 := (List.pairwise_mergeSort htr htot l₂).imp fun hab => of_decide_eq_true hab
  exact ((List.mergeSort_perm l₁ _).trans (h.trans (List.mergeSort_perm l₂ _).symm)).eq_of_pairwise'
    hp1 hp2

private theorem rankPalette_eq_of_perm {α : Type*} [DecidableEq α] [LinearOrder α] {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : rankPalette l₁ = rankPalette l₂ := by
  simp only [rankPalette, mergeSort_eq_of_perm h]

private theorem lt_length_of_mem_compressSigs {α : Type*} [DecidableEq α] [LinearOrder α]
    {sigs : List α} {r : ℕ} (hr : r ∈ compressSigs sigs) : r < sigs.length := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (List.idxOf_lt_length_iff.mpr (mem_rankPalette_iff.mpr hs)).trans_le
    (length_rankPalette_le sigs)

private theorem computableInPolyTime_leListNat :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => decide (p.1 ≤ p.2))
      (encProd (encList encUnary) (encList encUnary)) encBool :=
  list_lex_le unary_lt

@[fun_prop]
private theorem computableInPolyTime_leListNat_app {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → List ℕ} (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => decide (a x ≤ b x)) encIn encBool :=
  computableInPolyTime_leListNat.comp (ha.prod hb)

private theorem computableInPolyTime_leListListNat :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => decide (p.1 ≤ p.2))
      (encProd (encList (encList encUnary)) (encList (encList encUnary))) encBool := by
  have hcmp : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => decide (p.1 ≤ p.2) && decide (p.1 ≠ p.2))
      (encProd (encList encUnary) (encList encUnary)) encBool := by polytime
  have hlt : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => @decide (p.1 < p.2) (LinearOrder.toDecidableLT p.1 p.2))
      (encProd (encList encUnary) (encList encUnary)) encBool :=
    hcmp.of_enc_eq fun p => congrArg encBool <| by
      rw [Bool.eq_iff_iff, Bool.and_eq_true,
        @decide_eq_true_iff _ (LinearOrder.toDecidableLT p.1 p.2),
        decide_eq_true_eq, decide_eq_true_eq]
      exact lt_iff_le_and_ne
  exact list_lex_le hlt

private theorem computableInPolyTime_mergeSort_le {γ α : Type} [LinearOrder α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {sigs : γ → List α}
    (hsigs : ComputableInPolyTime sigs encIn (encList encA))
    (hle : ComputableInPolyTime (fun p : α × α => decide (p.1 ≤ p.2))
      (encProd encA encA) encBool) :
    ComputableInPolyTime (fun x => (sigs x).mergeSort fun a b => decide (a ≤ b))
      encIn (encList encA) :=
  mergeSortWithInput (r := fun (_ : γ) a b => a ≤ b) hsigs
    (hle.comp (g := fun p : (γ × α) × α => (p.1.2, p.2)) (by fun_prop))
    (fun _ _ _ _ => le_trans) (fun _ => le_total)

private theorem computableInPolyTime_compressSigs {γ α : Type} [DecidableEq α] [LinearOrder α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {sigs : γ → List α}
    (hsigs : ComputableInPolyTime sigs encIn (encList encA))
    (hle : ComputableInPolyTime (fun p : α × α => decide (p.1 ≤ p.2))
      (encProd encA encA) encBool) :
    ComputableInPolyTime (fun x => compressSigs (sigs x)) encIn (encList encUnary) := by
  have hsort := computableInPolyTime_mergeSort_le hsigs hle
  have hpal : ComputableInPolyTime (fun x => rankPalette (sigs x)) encIn (encList encA) := by
    polytime [rankPalette]
  polytime [compressSigs, idxOfEq]

private def wl2InitSig (C : PairColoring) (u v : ℕ) : List ℕ :=
  [if u = v then 1 else 0, C.getColor u v, C.getColor v u, C.getColor u u, C.getColor v v]

private def wl2StepSig (C : PairColoring) (u v : ℕ) : List (List ℕ) :=
  [C.getColor u v, C.getColor v u, C.getColor u u, C.getColor v v] ::
    ((List.range C.numVerts).map fun w => [C.getColor u w, C.getColor w v]).mergeSort
      fun a b => decide (a ≤ b)

/-- Round `0` of canonical concrete `2`-WL: compresses initial pair signatures recording
diagonal equality, pair color, transposed color, and endpoint diagonal colors. -/
def wl2Init (C : PairColoring) : PairColoring :=
  ⟨C.numVerts, compressSigs (tabulatePairs C.numVerts (wl2InitSig C))⟩

/-- One refinement round of canonical concrete `2`-WL: recolors every pair `(u, v)` by its
sorted neighborhood signature of pairs `[color(u, w), color(w, v)]` and compresses colors to
`0, ..., r - 1`. -/
def wl2Step (C : PairColoring) : PairColoring :=
  ⟨C.numVerts, compressSigs (tabulatePairs C.numVerts (wl2StepSig C))⟩

/-- Concrete `2`-WL stabilization running `C.numVerts * C.numVerts` refinement rounds from
`wl2Init C`. -/
def wl2Stabilize (C : PairColoring) : PairColoring :=
  wl2Step^[C.numVerts * C.numVerts] (wl2Init C)

/-- Unfolding equation for `wl2Stabilize`. -/
theorem wl2Stabilize_eq (C : PairColoring) :
    wl2Stabilize C = wl2Step^[C.numVerts * C.numVerts] (wl2Init C) := by rfl

/-- Vertex count of `wl2Init C`. -/
@[simp, scoped grind =]
theorem wl2Init_numVerts (C : PairColoring) : (wl2Init C).numVerts = C.numVerts := by rw [wl2Init]

/-- Vertex count of `wl2Step C`. -/
@[simp, scoped grind =]
theorem wl2Step_numVerts (C : PairColoring) : (wl2Step C).numVerts = C.numVerts := by rw [wl2Step]

/-- Vertex count after `r` rounds of `wl2Step`. -/
@[simp, scoped grind =]
theorem wl2Step_iterate_numVerts (C : PairColoring) (r : ℕ) :
    (wl2Step^[r] C).numVerts = C.numVerts := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', wl2Step_numVerts, ih]

/-- Vertex count of `wl2Stabilize C`. -/
@[simp, scoped grind =]
theorem wl2Stabilize_numVerts (C : PairColoring) : (wl2Stabilize C).numVerts = C.numVerts := by
  rw [wl2Stabilize, wl2Step_iterate_numVerts, wl2Init_numVerts]

/-- `wl2Init C` is always valid. -/
theorem wl2Init_valid (C : PairColoring) : (wl2Init C).Valid where
  colors_length := by rw [wl2Init, compressSigs, List.length_map, length_tabulatePairs]

/-- `wl2Step C` is always valid. -/
theorem wl2Step_valid (C : PairColoring) : (wl2Step C).Valid where
  colors_length := by rw [wl2Step, compressSigs, List.length_map, length_tabulatePairs]

/-- `wl2Stabilize C` is always valid. -/
theorem wl2Stabilize_valid (C : PairColoring) : (wl2Stabilize C).Valid := by
  rw [wl2Stabilize]
  rcases Nat.eq_zero_or_pos (C.numVerts * C.numVerts) with h0 | hpos
  · rw [h0]; exact wl2Init_valid C
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, Function.iterate_succ_apply']; exact wl2Step_valid _

private theorem wl2Init_colors_lt (C : PairColoring) {r : ℕ} (hr : r ∈ (wl2Init C).colors) :
    r < C.numVerts * C.numVerts :=
  length_tabulatePairs _ _ ▸ lt_length_of_mem_compressSigs hr

private theorem wl2Step_colors_lt (C : PairColoring) {r : ℕ} (hr : r ∈ (wl2Step C).colors) :
    r < C.numVerts * C.numVerts :=
  length_tabulatePairs _ _ ▸ lt_length_of_mem_compressSigs hr

/-- `wl2Init` is computable in polynomial time on `encPairColoring`. -/
@[fun_prop]
theorem computableInPolyTime_wl2Init :
    ComputableInPolyTime wl2Init encPairColoring encPairColoring := by
  have hnum : ComputableInPolyTime PairColoring.numVerts encPairColoring encUnary := by fun_prop
  have hsig : ComputableInPolyTime
      (fun p : (PairColoring × ℕ) × ℕ => wl2InitSig p.1.1 p.1.2 p.2)
      (encProd (encProd encPairColoring encUnary) encUnary) (encList encUnary) := by
    polytime [wl2InitSig]
  exact encPairColoring_mk_polyTime hnum (computableInPolyTime_compressSigs
    (flatMapWithInput (range.comp hnum) (mapWithInput (range.comp (hnum.comp (fst _ _))) hsig))
    computableInPolyTime_leListNat)

/-- `wl2Step` is computable in polynomial time on `encPairColoring`. -/
@[fun_prop]
theorem computableInPolyTime_wl2Step :
    ComputableInPolyTime wl2Step encPairColoring encPairColoring := by
  have hnum : ComputableInPolyTime PairColoring.numVerts encPairColoring encUnary := by fun_prop
  have hrow : ComputableInPolyTime
      (fun p : (PairColoring × ℕ) × ℕ =>
        (List.range p.1.1.numVerts).map fun w => [p.1.1.getColor p.1.2 w, p.1.1.getColor w p.2])
      (encProd (encProd encPairColoring encUnary) encUnary) (encList (encList encUnary)) := by
    polytime
  have hhead : ComputableInPolyTime
      (fun p : (PairColoring × ℕ) × ℕ =>
        [p.1.1.getColor p.1.2 p.2, p.1.1.getColor p.2 p.1.2,
          p.1.1.getColor p.1.2 p.1.2, p.1.1.getColor p.2 p.2])
      (encProd (encProd encPairColoring encUnary) encUnary) (encList encUnary) := by
    polytime
  have htab : ComputableInPolyTime (fun C : PairColoring => tabulatePairs C.numVerts (wl2StepSig C))
      encPairColoring (encList (encList (encList encUnary))) :=
    flatMapWithInput (range.comp hnum)
      (mapWithInput (range.comp (hnum.comp (fst _ _)))
        (cons' hhead (computableInPolyTime_mergeSort_le hrow computableInPolyTime_leListNat)))
  exact encPairColoring_mk_polyTime hnum
    (computableInPolyTime_compressSigs htab computableInPolyTime_leListListNat)

/-- `wl2Stabilize` is computable in polynomial time on `MultiTapeTM` via `iterateWith_spec`
(`n ^ 2` rounds with polynomially bounded compressed color tables). -/
@[fun_prop]
theorem computableInPolyTime_wl2Stabilize :
    ComputableInPolyTime wl2Stabilize encPairColoring encPairColoring := by
  have hinv_enc (C st : PairColoring)
      (hnum' : st.numVerts = C.numVerts) (hlen : st.colors.length = C.numVerts * C.numVerts)
      (hmem : ∀ r ∈ st.colors, r ≤ C.numVerts * C.numVerts) :
      (encPairColoring st).length ≤
        let L := (encPairColoring C).length
        2 * L + 1 + L * L * (2 * (L * L) + 1) := by
    set L := (encPairColoring C).length
    have hdegL : C.numVerts ≤ L := by have h := encPairColoring_numVerts_length_le C; enc_len at h
    have hsq : C.numVerts * C.numVerts ≤ L * L := Nat.mul_le_mul hdegL hdegL
    have hcols : (encList encUnary st.colors).length ≤ L * L * (2 * (L * L) + 1) :=
      length_encList_unary_le (hlen.le.trans hsq) fun r hr => (hmem r hr).trans hsq
    enc_len [encPairColoring_apply, encPairColoringFields]
  exact (iterateWith_spec
    (par := PairColoring.numVerts) (count := fun C : PairColoring => C.numVerts * C.numVerts)
    (init := wl2Init) (step := fun _ st => wl2Step st)
    (by fun_prop) (by polytime) computableInPolyTime_wl2Init
    (computableInPolyTime_wl2Step.comp (snd encUnary encPairColoring))
    (fun C _ st => st.numVerts = C.numVerts ∧ st.colors.length = C.numVerts * C.numVerts ∧
      ∀ r ∈ st.colors, r ≤ C.numVerts * C.numVerts)
    (fun C => ⟨wl2Init_numVerts C, (wl2Init_valid C).colors_length,
      fun r hr => (wl2Init_colors_lt C hr).le⟩)
    (fun C _ st _ ⟨hn, _, _⟩ => ⟨(wl2Step_numVerts st).trans hn,
      by rw [(wl2Step_valid st).colors_length, wl2Step_numVerts, hn],
      fun r hr => by rw [← hn]; exact (wl2Step_colors_lt st hr).le⟩)
    (size := fun C =>
      let L := (encPairColoring C).length
      2 * L + 1 + L * L * (2 * (L * L) + 1))
    (by growth_poly)
    (fun C _ st _ ⟨hn, hl, hm⟩ => hinv_enc C st hn hl hm)).1

/-! ### 3. Exact `2`-WL semantics, coherence, canonicity, and `WLBridge` equivalence -/

private theorem getColor_compress_tabulate {α : Type*} [DecidableEq α] [LinearOrder α]
    (n : ℕ) (f : ℕ → ℕ → α) {u v : ℕ} (hu : u < n) (hv : v < n) :
    (PairColoring.mk n (compressSigs (tabulatePairs n f))).getColor u v =
      idxOfEq (rankPalette (tabulatePairs n f)) (f u v) := by
  have hlt : u * n + v < (compressSigs (tabulatePairs n f)).length := by
    rw [compressSigs, List.length_map, length_tabulatePairs]
    exact List.mul_add_lt_sq hu hv
  rw [PairColoring.getColor, List.getD_eq_getElem _ _ hlt]
  have hlt' : u * n + v < (tabulatePairs n f).length := by
    simpa only [compressSigs, List.length_map] using hlt
  exact (List.getElem_map (f := fun s => idxOfEq (rankPalette (tabulatePairs n f)) s)
    (l := tabulatePairs n f) (i := u * n + v)
    (h := by simpa only [List.length_map] using hlt')).trans
    (congrArg _ (getElem_tabulatePairs n f hu hv))

private theorem wl2Init_getColor (C : PairColoring) {u v : ℕ} (hu : u < C.numVerts)
    (hv : v < C.numVerts) :
    (wl2Init C).getColor u v =
      idxOfEq (rankPalette (tabulatePairs C.numVerts (wl2InitSig C))) (wl2InitSig C u v) :=
  getColor_compress_tabulate C.numVerts (wl2InitSig C) hu hv

private theorem wl2Step_getColor (C : PairColoring) {u v : ℕ} (hu : u < C.numVerts)
    (hv : v < C.numVerts) :
    (wl2Step C).getColor u v =
      idxOfEq (rankPalette (tabulatePairs C.numVerts (wl2StepSig C))) (wl2StepSig C u v) :=
  getColor_compress_tabulate C.numVerts (wl2StepSig C) hu hv

/-- Two pairs receive equal `wl2Init` colors iff they agree on diagonal equality, pair color,
transposed color, and both endpoint diagonal colors. -/
theorem wl2Init_eq_iff (C : PairColoring) (u v u' v' : Fin C.numVerts) :
    (wl2Init C).getColor u.val v.val = (wl2Init C).getColor u'.val v'.val ↔
      (u = v ↔ u' = v') ∧ C.toFun u v = C.toFun u' v' ∧ C.toFun v u = C.toFun v' u' ∧
        C.toFun u u = C.toFun u' u' ∧ C.toFun v v = C.toFun v' v' := by
  rw [wl2Init_getColor C u.isLt v.isLt, wl2Init_getColor C u'.isLt v'.isLt,
    idxOfEq_rankPalette_eq_iff
      (mem_tabulatePairs.mpr ⟨u.val, u.isLt, v.val, v.isLt, rfl⟩)
      (mem_tabulatePairs.mpr ⟨u'.val, u'.isLt, v'.val, v'.isLt, rfl⟩)]
  simp only [wl2InitSig, List.cons.injEq, and_true, PairColoring.toFun, Fin.ext_iff]
  constructor
  · rintro ⟨hd, h1, h2, h3, h4⟩; refine ⟨?_, h1, h2, h3, h4⟩; split_ifs at hd <;> simp_all
  · rintro ⟨hd, h1, h2, h3, h4⟩; refine ⟨?_, h1, h2, h3, h4⟩; split_ifs <;> simp_all

private theorem count_map_finRange {n : ℕ} {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (f : Fin n → α) (a : α) :
    ((List.finRange n).map f).count a = (univ.filter fun w : Fin n => f w = a).card := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  exact congrArg card <| Finset.ext fun w => by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_filter,
      mem_univ, Function.comp_apply, beq_iff_eq]

private theorem mergeSort_finRange_eq_iff {n : ℕ} (f₁ g₁ f₂ g₂ : Fin n → ℕ) :
    (((List.finRange n).map fun w => [f₁ w, g₁ w]).mergeSort fun a b => decide (a ≤ b)) =
        (((List.finRange n).map fun w => [f₂ w, g₂ w]).mergeSort fun a b => decide (a ≤ b)) ↔
      ∀ r s : ℕ, (univ.filter fun w : Fin n => f₁ w = r ∧ g₁ w = s).card =
        (univ.filter fun w : Fin n => f₂ w = r ∧ g₂ w = s).card := by
  set L₁ := (List.finRange n).map fun w => [f₁ w, g₁ w]
  set L₂ := (List.finRange n).map fun w => [f₂ w, g₂ w]
  have hperm : (L₁.mergeSort fun a b => decide (a ≤ b)) =
      (L₂.mergeSort fun a b => decide (a ≤ b)) ↔ L₁.Perm L₂ :=
    ⟨fun h => (List.mergeSort_perm L₁ _).symm.trans (h ▸ List.mergeSort_perm L₂ _),
      mergeSort_eq_of_perm⟩
  have hcnt_pair (f g : Fin n → ℕ) (r s : ℕ) :
      ((List.finRange n).map fun w => [f w, g w]).count [r, s] =
        (univ.filter fun w : Fin n => f w = r ∧ g w = s).card := by
    rw [count_map_finRange]
    exact congrArg card <| filter_congr fun _ _ => by simp only [List.cons.injEq, and_true]
  rw [hperm, List.perm_iff_count]
  refine ⟨fun hc r s => by have h1 := hc [r, s]; rwa [hcnt_pair, hcnt_pair] at h1, fun hc p => ?_⟩
  rcases p with _ | ⟨r, _ | ⟨s, _ | ⟨t, ts⟩⟩⟩
  · rw [List.count_eq_zero.mpr (by simp [L₁]), List.count_eq_zero.mpr (by simp [L₂])]
  · rw [List.count_eq_zero.mpr (by simp [L₁]), List.count_eq_zero.mpr (by simp [L₂])]
  · rw [hcnt_pair f₁ g₁ r s, hcnt_pair f₂ g₂ r s]; exact hc r s
  · rw [List.count_eq_zero.mpr (by simp [L₁]), List.count_eq_zero.mpr (by simp [L₂])]

/-- Two pairs receive equal `wl2Step` colors iff they agree on current pair/transpose/diagonal
colors and every triangle color-pair multiplicity `(r, s)`. -/
theorem wl2Step_eq_iff (C : PairColoring) (u v u' v' : Fin C.numVerts) :
    (wl2Step C).getColor u.val v.val = (wl2Step C).getColor u'.val v'.val ↔
      C.toFun u v = C.toFun u' v' ∧ C.toFun v u = C.toFun v' u' ∧
        C.toFun u u = C.toFun u' u' ∧ C.toFun v v = C.toFun v' v' ∧
        ∀ r s : ℕ, (univ.filter fun w : Fin C.numVerts => C.toFun u w = r ∧ C.toFun w v = s).card =
          (univ.filter fun w : Fin C.numVerts => C.toFun u' w = r ∧ C.toFun w v' = s).card := by
  rw [wl2Step_getColor C u.isLt v.isLt, wl2Step_getColor C u'.isLt v'.isLt,
    idxOfEq_rankPalette_eq_iff
      (mem_tabulatePairs.mpr ⟨u.val, u.isLt, v.val, v.isLt, rfl⟩)
      (mem_tabulatePairs.mpr ⟨u'.val, u'.isLt, v'.val, v'.isLt, rfl⟩)]
  have hmap (a b : Fin C.numVerts) :
      ((List.range C.numVerts).map fun w => [C.getColor a.val w, C.getColor w b.val]) =
        (List.finRange C.numVerts).map fun w => [C.toFun a w, C.toFun w b] :=
    (map_finRange_eq_range C.numVerts fun w => [C.getColor a.val w, C.getColor w b.val]).symm
  simp only [wl2StepSig, List.cons.injEq, and_true, hmap, mergeSort_finRange_eq_iff,
    PairColoring.toFun, and_assoc]
  exact Iff.rfl

private def pairAt (C : PairColoring) (r : ℕ) (p : Fin C.numVerts × Fin C.numVerts) : ℕ :=
  (wl2Step^[r] (wl2Init C)).getColor p.1.val p.2.val

private theorem pairAt_eq_of_succ (C : PairColoring) (r : ℕ) {p q : Fin C.numVerts × Fin C.numVerts}
    (h : pairAt C (r + 1) p = pairAt C (r + 1) q) : pairAt C r p = pairAt C r q := by
  let st := wl2Step^[r] (wl2Init C)
  have hn : st.numVerts = C.numVerts := (wl2Step_iterate_numVerts _ r).trans (wl2Init_numVerts C)
  let e : Fin C.numVerts ≃ Fin st.numVerts := finCongr hn.symm
  have hst : (wl2Step st).getColor (e p.1).val (e p.2).val =
      (wl2Step st).getColor (e q.1).val (e q.2).val := by
    rw [pairAt, pairAt, Function.iterate_succ_apply'] at h
    exact h
  exact ((wl2Step_eq_iff st (e p.1) (e p.2) (e q.1) (e q.2)).mp hst).1

private theorem pairAt_zero_of_eq (C : PairColoring) :
    ∀ r {p q : Fin C.numVerts × Fin C.numVerts},
      pairAt C r p = pairAt C r q → pairAt C 0 p = pairAt C 0 q
  | 0, _, _, h => h
  | r + 1, _, _, h => pairAt_zero_of_eq C r (pairAt_eq_of_succ C r h)

private theorem ker_pairAt_mono {n : ℕ} {C₁ C₂ : PairColoring}
    (hn₁ : C₁.numVerts = n) (hn₂ : C₂.numVerts = n)
    (hle : ∀ p q : Fin n × Fin n,
      C₁.getColor p.1.val p.2.val = C₁.getColor q.1.val q.2.val →
        C₂.getColor p.1.val p.2.val = C₂.getColor q.1.val q.2.val)
    {p q : Fin n × Fin n}
    (h : (wl2Step C₁).getColor p.1.val p.2.val = (wl2Step C₁).getColor q.1.val q.2.val) :
    (wl2Step C₂).getColor p.1.val p.2.val = (wl2Step C₂).getColor q.1.val q.2.val := by
  subst hn₁
  let e : Fin C₁.numVerts ≃ Fin C₂.numVerts := finCongr hn₂.symm
  have h1 := (wl2Step_eq_iff C₁ p.1 p.2 q.1 q.2).mp h
  exact (wl2Step_eq_iff C₂ (e p.1) (e p.2) (e q.1) (e q.2)).mpr
    ⟨hle (p.1, p.2) (q.1, q.2) h1.1, hle (p.2, p.1) (q.2, q.1) h1.2.1,
      hle (p.1, p.1) (q.1, q.1) h1.2.2.1, hle (p.2, p.2) (q.2, q.2) h1.2.2.2.1, fun r s => by
      have hfib : ∀ k : ℕ × ℕ,
          Nat.card {w : Fin C₁.numVerts // (C₁.toFun p.1 w, C₁.toFun w p.2) = k} =
            Nat.card {w : Fin C₁.numVerts // (C₁.toFun q.1 w, C₁.toFun w q.2) = k} :=
        fun ⟨a, b⟩ => by
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Prod.mk.injEq]
          exact h1.2.2.2.2 a b
      obtain ⟨f, hf⟩ := exists_apply_eq_iff_card_fiber_eq.mpr hfib
      refine card_equiv (e.symm.trans (f.trans e)) fun w => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply]
      have hfw := Prod.mk.inj (hf (e.symm w))
      have hL : C₂.toFun (e q.1) (e (f (e.symm w))) = C₂.toFun (e p.1) w :=
        hle (q.1, f (e.symm w)) (p.1, e.symm w) hfw.1
      have hR : C₂.toFun (e (f (e.symm w))) (e q.2) = C₂.toFun w (e p.2) :=
        hle (f (e.symm w), q.2) (e.symm w, p.2) hfw.2
      rw [hL, hR]⟩

private theorem ker_pairAt_stable (C : PairColoring) :
    Setoid.ker (pairAt C (C.numVerts * C.numVerts + 1)) =
      Setoid.ker (pairAt C (C.numVerts * C.numVerts)) := by
  have hle (r : ℕ) : Setoid.ker (pairAt C (r + 1)) ≤ Setoid.ker (pairAt C r) :=
    fun _ _ h => pairAt_eq_of_succ C r h
  have hprop {r s : ℕ} (hr : Setoid.ker (pairAt C (r + 1)) = Setoid.ker (pairAt C r))
      (hrs : r ≤ s) : Setoid.ker (pairAt C s) = Setoid.ker (pairAt C r) := by
    induction s, hrs using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      refine (le_antisymm (hle t) fun p q h => ?_).trans ih
      have hmono := ker_pairAt_mono
        ((wl2Step_iterate_numVerts _ r).trans (wl2Init_numVerts C))
        ((wl2Step_iterate_numVerts _ t).trans (wl2Init_numVerts C))
        (fun _ _ hab => ih.ge hab) (hr.ge (ih.le h))
      change pairAt C (t + 1) p = pairAt C (t + 1) q
      simpa only [pairAt, Function.iterate_succ_apply'] using hmono
  rcases Nat.eq_zero_or_pos C.numVerts with h0 | hpos
  · exact le_antisymm (hle _) fun p _ => absurd p.1.isLt (by omega)
  suffices ∃ i ≤ C.numVerts * C.numVerts - 1,
      Setoid.ker (pairAt C (i + 1)) = Setoid.ker (pairAt C i) by
    obtain ⟨i, hi, hfix⟩ := this
    exact (hprop hfix (by omega)).trans (hprop hfix (by omega)).symm
  by_contra! hne
  have hgrow : ∀ i ≤ C.numVerts * C.numVerts,
      blocks (Setoid.ker (pairAt C 0)) + i ≤ blocks (Setoid.ker (pairAt C i)) :=
    Nat.rec (fun _ => le_rfl) fun i ih hi => (ih (by omega)).trans_lt
      (blocks_lt_of_lt (lt_of_le_of_ne (hle i) (hne i (by omega))))
  have h1 := hgrow (C.numVerts * C.numVerts) le_rfl
  have h2 := blocks_le_card (Setoid.ker (pairAt C (C.numVerts * C.numVerts)))
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at h2
  have : Nonempty (Fin C.numVerts × Fin C.numVerts) := ⟨(⟨0, hpos⟩, ⟨0, hpos⟩)⟩
  have h0 : 0 < blocks (Setoid.ker (pairAt C 0)) := blocks_pos _
  omega

/-- One further `wl2Step` round after `wl2Stabilize` induces the exact same pair partition. -/
theorem wl2Step_wl2Stabilize_eq_iff (C : PairColoring) (u v u' v' : Fin (wl2Stabilize C).numVerts) :
    (wl2Step (wl2Stabilize C)).getColor u.val v.val =
        (wl2Step (wl2Stabilize C)).getColor u'.val v'.val ↔
      (wl2Stabilize C).toFun u v = (wl2Stabilize C).toFun u' v' := by
  let e : Fin (wl2Stabilize C).numVerts ≃ Fin C.numVerts := finCongr (wl2Stabilize_numVerts C)
  exact ⟨fun h => ((wl2Step_eq_iff (wl2Stabilize C) u v u' v').mp h).1,
    fun h => (ker_pairAt_stable C).ge (show pairAt C _ (e u, e v) = pairAt C _ (e u', e v') from h)⟩

/-- Stabilizing concrete `2`-WL always produces a classical coherent configuration
(`IsCoherent2`). -/
theorem isCoherent2_wl2Stabilize (C : PairColoring) :
    IsCoherent2 (wl2Stabilize C).toFun := by
  let e : Fin (wl2Stabilize C).numVerts ≃ Fin C.numVerts := finCongr (wl2Stabilize_numVerts C)
  have h0 (u v u' v' : Fin (wl2Stabilize C).numVerts)
      (h : (wl2Stabilize C).toFun u v = (wl2Stabilize C).toFun u' v') : u = v ↔ u' = v' :=
    e.injective.eq_iff.symm.trans (((wl2Init_eq_iff C (e u) (e v) (e u') (e v')).mp
      (pairAt_zero_of_eq C _ (show pairAt C _ (e u, e v) = pairAt C _ (e u', e v') from h))).1.trans
        e.injective.eq_iff)
  refine IsCoherent2.of_card_filter (fun h => h0 _ _ _ _ h)
    (fun h => ((wl2Step_eq_iff _ _ _ _ _).mp ((wl2Step_wl2Stabilize_eq_iff C _ _ _ _).mpr h)).2.1)
    (fun h =>
      ((wl2Step_eq_iff _ _ _ _ _).mp ((wl2Step_wl2Stabilize_eq_iff C _ _ _ _).mpr h)).2.2.1)
    (fun h =>
      ((wl2Step_eq_iff _ _ _ _ _).mp ((wl2Step_wl2Stabilize_eq_iff C _ _ _ _).mpr h)).2.2.2.1)
    fun h r s =>
      ((wl2Step_eq_iff _ _ _ _ _).mp ((wl2Step_wl2Stabilize_eq_iff C _ _ _ _).mpr h)).2.2.2.2 r s

/-- `wl2Stabilize C` refines the input pair coloring `C`. -/
theorem wl2Stabilize_refines (C : PairColoring) {u v u' v' : Fin C.numVerts}
    (h : (wl2Stabilize C).getColor u.val v.val = (wl2Stabilize C).getColor u'.val v'.val) :
    C.toFun u v = C.toFun u' v' :=
  ((wl2Init_eq_iff C u v u' v').mp
    (pairAt_zero_of_eq C (C.numVerts * C.numVerts) (p := (u, v)) (q := (u', v')) h)).2.1

private theorem perm_tabulatePairs_of_equiv {n : ℕ} {α : Type*} (π : Equiv.Perm (Fin n))
    (f g : ℕ → ℕ → α) (hfg : ∀ u v : Fin n, f (π u).val (π v).val = g u.val v.val) :
    (tabulatePairs n f).Perm (tabulatePairs n g) := by
  have htab (h : ℕ → ℕ → α) :
      tabulatePairs n h =
        ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).map
          fun p => h p.1.val p.2.val := by
    rw [tabulatePairs, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun u _ => by rw [List.map_map, List.map_map]; rfl
  set P := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)
  have hP_nodup : P.Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  let e : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr π π
  have hP_perm : (P.map e).Perm P :=
    (List.perm_ext_iff_of_nodup (hP_nodup.map e.injective) hP_nodup).mpr fun p => by
      simp only [List.mem_map, P, List.mem_flatMap, List.mem_finRange, true_and, Prod.exists]
      exact ⟨fun _ => ⟨p.1, p.2, rfl⟩,
        fun _ => ⟨(e.symm p).1, (e.symm p).2, ⟨(e.symm p).1, (e.symm p).2, rfl⟩,
          e.apply_symm_apply p⟩⟩
  rw [htab f, htab g]
  refine (hP_perm.symm.map fun p => f p.1.val p.2.val).trans ?_
  rw [List.map_map]
  exact List.Perm.of_eq <| List.map_congr_left fun p _ => hfg p.1 p.2

private theorem wl2Init_getColor_equiv {n : ℕ} {C₁ C₂ : PairColoring}
    (hn₁ : C₁.numVerts = n) (hn₂ : C₂.numVerts = n) (π : Equiv.Perm (Fin n))
    (h : ∀ u v : Fin n, C₁.getColor (π u).val (π v).val = C₂.getColor u.val v.val)
    (u v : Fin n) :
    (wl2Init C₁).getColor (π u).val (π v).val = (wl2Init C₂).getColor u.val v.val := by
  subst hn₁
  have hsig (a b : Fin C₁.numVerts) :
      wl2InitSig C₁ (π a).val (π b).val = wl2InitSig C₂ a.val b.val := by
    simp only [wl2InitSig, List.cons.injEq, and_true, h a b, h b a, h a a, h b b, and_true]
    have heq : (π a).val = (π b).val ↔ a.val = b.val := by
      rw [← Fin.ext_iff, ← Fin.ext_iff, π.injective.eq_iff]
    by_cases hab : a.val = b.val
    · rw [ite_eq_left (heq.mpr hab), ite_eq_left hab]
    · rw [ite_eq_right (mt heq.mp hab), ite_eq_right hab]
  rw [wl2Init_getColor C₁ (π u).isLt (π v).isLt,
    wl2Init_getColor C₂ (hn₂.symm ▸ u.isLt) (hn₂.symm ▸ v.isLt), hn₂, hsig u v,
    rankPalette_eq_of_perm (perm_tabulatePairs_of_equiv π (wl2InitSig C₁) (wl2InitSig C₂) hsig)]

private theorem wl2Step_getColor_equiv {n : ℕ} {C₁ C₂ : PairColoring}
    (hn₁ : C₁.numVerts = n) (hn₂ : C₂.numVerts = n) (π : Equiv.Perm (Fin n))
    (h : ∀ u v : Fin n, C₁.getColor (π u).val (π v).val = C₂.getColor u.val v.val)
    (u v : Fin n) :
    (wl2Step C₁).getColor (π u).val (π v).val = (wl2Step C₂).getColor u.val v.val := by
  subst hn₁
  have hsig (a b : Fin C₁.numVerts) :
      wl2StepSig C₁ (π a).val (π b).val = wl2StepSig C₂ a.val b.val := by
    simp only [wl2StepSig, List.cons.injEq, h a b, h b a, h a a, h b b, true_and, hn₂]
    rw [← map_finRange_eq_range, ← map_finRange_eq_range]
    refine mergeSort_eq_of_perm ?_
    have hperm : ((List.finRange C₁.numVerts).map π).Perm (List.finRange C₁.numVerts) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map π.injective)
        (List.nodup_finRange _)).mpr fun w => by
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨π.symm w, π.apply_symm_apply w⟩
    refine (hperm.symm.map fun w =>
      [C₁.getColor (π a).val w.val, C₁.getColor w.val (π b).val]).trans ?_
    rw [List.map_map]
    exact List.Perm.of_eq <| List.map_congr_left fun w _ => by
      simp only [Function.comp_apply, h a w, h w b]
  rw [wl2Step_getColor C₁ (π u).isLt (π v).isLt,
    wl2Step_getColor C₂ (hn₂.symm ▸ u.isLt) (hn₂.symm ▸ v.isLt), hn₂, hsig u v,
    rankPalette_eq_of_perm (perm_tabulatePairs_of_equiv π (wl2StepSig C₁) (wl2StepSig C₂) hsig)]

private theorem wl2Stabilize_getColor_equiv {n : ℕ} {C₁ C₂ : PairColoring}
    (hn₁ : C₁.numVerts = n) (hn₂ : C₂.numVerts = n) (π : Equiv.Perm (Fin n))
    (h : ∀ u v : Fin n, C₁.getColor (π u).val (π v).val = C₂.getColor u.val v.val)
    (u v : Fin n) :
    (wl2Stabilize C₁).getColor (π u).val (π v).val = (wl2Stabilize C₂).getColor u.val v.val := by
  have hiter : ∀ r (a b : Fin n),
      (wl2Step^[r] (wl2Init C₁)).getColor (π a).val (π b).val =
        (wl2Step^[r] (wl2Init C₂)).getColor a.val b.val := by
    intro r
    induction r with
    | zero => exact wl2Init_getColor_equiv hn₁ hn₂ π h
    | succ r ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact wl2Step_getColor_equiv
        ((wl2Step_iterate_numVerts _ r).trans ((wl2Init_numVerts C₁).trans hn₁))
        ((wl2Step_iterate_numVerts _ r).trans ((wl2Init_numVerts C₂).trans hn₂)) π ih a b
  rw [wl2Stabilize, wl2Stabilize, hn₁, hn₂]
  exact hiter (n * n) u v

/-- Exact `Equiv.Perm` relabeling canonicity of `wl2Stabilize`: relabeling the input coloring
relabels the stabilized coloring without changing any numerical color label. -/
theorem wl2Stabilize_relabel (C : PairColoring) (π : Equiv.Perm (Fin C.numVerts))
    (u v : Fin C.numVerts) :
    (wl2Stabilize (C.relabel π)).getColor (π u).val (π v).val =
      (wl2Stabilize C).getColor u.val v.val :=
  wl2Stabilize_getColor_equiv (n := C.numVerts) (C₁ := C.relabel π) (C₂ := C) rfl rfl π
    (fun a b => by
      have h := PairColoring.relabel_toFun C π (π a) (π b)
      rwa [π.symm_apply_apply, π.symm_apply_apply] at h) u v

/-- `wl2Stabilize C` preserves the exact twin relation `IsTwin2` of `C`. -/
theorem isTwin2_wl2Stabilize_iff (C : PairColoring) (u v : Fin C.numVerts) :
    IsTwin2 (fun a b : Fin C.numVerts => (wl2Stabilize C).getColor a.val b.val) u v ↔
      IsTwin2 C.toFun u v := by
  refine ⟨fun h => isTwin2_iff.mpr fun a b => wl2Stabilize_refines C (isTwin2_iff.mp h a b),
    fun h => isTwin2_iff.mpr fun a b =>
      wl2Stabilize_getColor_equiv rfl rfl (Equiv.swap u v) (fun x y => isTwin2_iff.mp h x y) a b⟩

/-- **Exact bridge to `WLBridge.stableWL2`**: for any finite simple graph `G : SimpleGraph (Fin n)`,
concrete `wl2Stabilize (PairColoring.ofGraph G)` induces the exact same pair partition as
`CoherentConfig.stableWL2 G`. -/
theorem wl2Stabilize_ofGraph_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v u' v' : Fin n) :
    (wl2Stabilize (PairColoring.ofGraph G)).getColor u.val v.val =
        (wl2Stabilize (PairColoring.ofGraph G)).getColor u'.val v'.val ↔
      stableWL2 G u v = stableWL2 G u' v' := by
  set C := PairColoring.ofGraph G
  let e : Fin n ≃ Fin (wl2Stabilize C).numVerts := finCongr (wl2Stabilize_numVerts C).symm
  have hco' : IsCoherent2 fun a b : Fin n => (wl2Stabilize C).getColor a.val b.val :=
    (isCoherent2_wl2Stabilize C).comp_equiv e
  constructor
  · intro h
    refine stableWL2_eq_of_isCoherent2 hco' (fun {a b a' b'} hab => ?_) h
    have href := wl2Stabilize_refines C hab
    simp only [C, PairColoring.ofGraph_toFun] at href
    split_ifs at href <;> simp_all
  · intro h
    suffices ∀ r (a b a' b' : Fin n),
        stableWL2 G a b = stableWL2 G a' b' → pairAt C r (a, b) = pairAt C r (a', b') from
      this (n * n) u v u' v' h
    intro r
    induction r with
    | zero =>
      intro a b a' b' hab
      have hsc := isCoherent2_stableWL2 G
      refine (wl2Init_eq_iff C a b a' b').mpr ⟨hsc.diag_iff hab, ?_, ?_, by simp [C], by simp [C]⟩
      · simp only [C, PairColoring.ofGraph_toFun, hsc.diag_iff hab, stableWL2_adj_iff G hab]
      · simp only [C, PairColoring.ofGraph_toFun, hsc.diag_iff (hsc.transpose_eq hab),
          stableWL2_adj_iff G (hsc.transpose_eq hab)]
    | succ r ih =>
      intro a b a' b' hab
      let st := wl2Step^[r] (wl2Init C)
      have hn : st.numVerts = n := (wl2Step_iterate_numVerts _ r).trans (wl2Init_numVerts C)
      let f : Fin n ≃ Fin st.numVerts := finCongr hn.symm
      have hsc := isCoherent2_stableWL2 G
      have hfib : ∀ k : _ × _,
          Nat.card {w : Fin n // (stableWL2 G a w, stableWL2 G w b) = k} =
            Nat.card {w : Fin n // (stableWL2 G a' w, stableWL2 G w b') = k} := fun ⟨c1, c2⟩ => by
        simpa only [Prod.mk.injEq] using hsc.inter_card_eq hab c1 c2
      obtain ⟨g, hg⟩ := exists_apply_eq_iff_card_fiber_eq.mpr hfib
      have hstep := (wl2Step_eq_iff st (f a) (f b) (f a') (f b')).mpr
        ⟨ih a b a' b' hab, ih b a b' a' (hsc.transpose_eq hab),
          ih a a a' a' (hsc.left_diag_eq hab), ih b b b' b' (hsc.right_diag_eq hab), fun c1 c2 => by
            refine card_equiv (f.symm.trans (g.trans f)) fun w => ?_
            simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply]
            have hgw := Prod.mk.inj (hg (f.symm w))
            have hL : st.toFun (f a') (f (g (f.symm w))) = st.toFun (f a) w :=
              ih a' (g (f.symm w)) a (f.symm w) hgw.1
            have hR : st.toFun (f (g (f.symm w))) (f b') = st.toFun w (f b) :=
              ih (g (f.symm w)) b' (f.symm w) b hgw.2
            rw [hL, hR]⟩
      change (wl2Step (wl2Step^[r] (wl2Init C))).getColor a.val b.val =
        (wl2Step (wl2Step^[r] (wl2Init C))).getColor a'.val b'.val
      exact hstep

end Cslib.Algorithms.GraphIsomorphism.Babai.Coherent
