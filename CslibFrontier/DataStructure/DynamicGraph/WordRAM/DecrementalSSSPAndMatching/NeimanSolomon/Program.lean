/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Subroutine
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.LinkedLists
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.Spec
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame

/-!
# Neiman–Solomon Dynamic `(3/2)`-Approximate Matching: Program, Memory Views, and Invariants

This module defines the internal Word-RAM register map, machine code, memory views, representation
invariants, and amortized potential for the deterministic Neiman–Solomon fully dynamic
`(3/2)`-approximate matching data structure [NeimanSolomon2016].

## Main definitions

* `Cslib.DataStructure.DynamicGraph.nsAllocSpan`, `nsInitSetup`, `nsDispatchCode`: internal
  Word-RAM code blocks realizing the Neiman–Solomon operations.
* `Cslib.DataStructure.DynamicGraph.NSBaseRegs`, `NSGraphInv`, `NSMateInv`, `NSInv`,
  `neimanSolomonPotential`: machine-state invariants and epoch-drift potential.

## Implementation notes

* **Arena layout (`5 * n + 12 * mCap` words at `[base, base + 5 * n + 12 * mCap)`):**
  - `base + [0..n)`: `mate[v]` (`0` if unmatched, `u + 1` if matched to `u`);
  - `base + n + [0..n)`: `deg[v]`;
  - `base + 2 * n + [0..n)`: `adjHead[v]` (1-based head of incident half-edge DLL);
  - `base + 3 * n + [0..n)`: `freeHead[v]` (1-based head of free-neighbor half-edge DLL);
  - `base + 4 * n + [0..n)`: `vFree[v]` (`0` if vertex is currently in its neighbors' free lists,
    `1` otherwise);
  - `base + 5 * n + [0..mCap)`: `activeEdges` swap-array;
  - `base + 5 * n + mCap + [0..mCap)`: `edgePos` inverse index array;
  - `base + 5 * n + 2 * mCap + k * (2 * mCap) + [0..2 * mCap)` for `k = 0..4`: half-edge arrays
    `heTo`, `adjPrev`, `adjNext`, `freePrev`, `freeNext`.
* Representation invariants (`NSBaseRegs`, `NSGraphInv`, `NSMateInv`, `NSInv`) are `Prop`-valued
  structures with named fields so downstream proofs access fields directly without tuple
  projections.
* This module is imported privately by `NeimanSolomon.DeleteAndAssemble` so internal register
  aliases and code blocks do not leak into the public umbrella API.

## References

* [J. E. Hopcroft and R. M. Karp, *An `n^{5/2}` Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [O. Neiman and S. Solomon, *Simple Deterministic Algorithms for Fully Dynamic Maximal
  Matching*][NeimanSolomon2016]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Undirected Edge Helpers and Neiman–Solomon WordRAM Register Map -/

theorem UndirectedEdge.mkUnordered_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    UndirectedEdge.mkUnordered u v h = UndirectedEdge.mkUnordered v u h.symm := by
  by_cases h1 : u < v <;> by_cases h2 : v < u
  · exact absurd (lt_trans h1 h2) (lt_irrefl u)
  · simp [UndirectedEdge.mkUnordered, h1, h2]
  · simp [UndirectedEdge.mkUnordered, h1, h2]
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

theorem UndirectedEdge.mkUnordered_eq_minmax {n : ℕ} {u v : Fin n} (h : u ≠ v)
    (hmin : min u v < max u v) : UndirectedEdge.mkUnordered u v h = ⟨min u v, max u v, hmin⟩ := by
  simp only [UndirectedEdge.mkUnordered]
  split_ifs with h1
  · congr 1
    · exact (min_eq_left h1.le).symm
    · exact (max_eq_right h1.le).symm
  · have h2 : v ≤ u := not_lt.mp h1
    congr 1
    · exact (min_eq_right h2).symm
    · exact (max_eq_left h2).symm

/-- Persistent vertex-count register `n` (register `0`). -/
abbrev nsN : Fin rNS := ⟨0, by decide⟩
/-- Persistent edge-handle capacity register `mCap` (register `1`). -/
abbrev nsMCap : Fin rNS := ⟨1, by decide⟩
/-- Persistent arena base-address register (register `2`). -/
abbrev nsBase : Fin rNS := ⟨2, by decide⟩
/-- Allocator frontier register (register `3`). -/
abbrev nsFrontier : Fin rNS := ⟨3, by decide⟩
/-- Persistent constant-`0` register (register `4`). -/
abbrev nsZeroP : Fin rNS := ⟨4, by decide⟩
/-- Persistent constant-`1` register (register `5`). -/
abbrev nsOneP : Fin rNS := ⟨5, by decide⟩
/-- Persistent constant-`2` register (register `6`). -/
abbrev nsTwoP : Fin rNS := ⟨6, by decide⟩
/-- Persistent base address of `mate` array (register `7`). -/
abbrev nsMateBase : Fin rNS := ⟨7, by decide⟩
/-- Persistent base address of `deg` array (register `8`). -/
abbrev nsDegBase : Fin rNS := ⟨8, by decide⟩
/-- Persistent base address of `adjHead` array (register `9`). -/
abbrev nsAdjHeadBase : Fin rNS := ⟨9, by decide⟩
/-- Persistent base address of `freeHead` array (register `10`). -/
abbrev nsFreeHeadBase : Fin rNS := ⟨10, by decide⟩
/-- Persistent base address of `vFree` array (register `11`). -/
abbrev nsVFreeBase : Fin rNS := ⟨11, by decide⟩
/-- Persistent base address of `activeEdges` swap-array (register `12`). -/
abbrev nsActBase : Fin rNS := ⟨12, by decide⟩
/-- Persistent base address of `edgePos` inverse-index array (register `13`). -/
abbrev nsPosBase : Fin rNS := ⟨13, by decide⟩
/-- Persistent base address of `heTo` half-edge target array (register `14`). -/
abbrev nsHeToBase : Fin rNS := ⟨14, by decide⟩
/-- Persistent base address of `adjPrev` half-edge DLL array (register `15`). -/
abbrev nsAdjPrevBase : Fin rNS := ⟨15, by decide⟩
/-- Persistent base address of `adjNext` half-edge DLL array (register `16`). -/
abbrev nsAdjNextBase : Fin rNS := ⟨16, by decide⟩
/-- Persistent base address of `freePrev` half-edge DLL array (register `17`). -/
abbrev nsFreePrevBase : Fin rNS := ⟨17, by decide⟩
/-- Persistent base address of `freeNext` half-edge DLL array (register `18`). -/
abbrev nsFreeNextBase : Fin rNS := ⟨18, by decide⟩
/-- Persistent current active edge count register `mCur` (register `19`). -/
abbrev nsMCur : Fin rNS := ⟨19, by decide⟩
/-- Persistent epoch reference edge count register `mEpoch` (register `20`). -/
abbrev nsMEpoch : Fin rNS := ⟨20, by decide⟩
/-- Persistent epoch degree-threshold register `delta` (register `21`). -/
abbrev nsDelta : Fin rNS := ⟨21, by decide⟩
/-- Persistent current matching cardinality register `matchCnt` (register `22`). -/
abbrev nsMatchCnt : Fin rNS := ⟨22, by decide⟩
/-- Operation dispatch high tag bit register (register `23`). -/
abbrev nsTag1 : Fin rNS := ⟨23, by decide⟩
/-- Operation dispatch low tag bit register (register `24`). -/
abbrev nsTag0 : Fin rNS := ⟨24, by decide⟩
/-- Operation operand 0 register (register `25`). -/
abbrev nsArg0 : Fin rNS := ⟨25, by decide⟩
/-- Operation operand 1 register (register `26`). -/
abbrev nsArg1 : Fin rNS := ⟨26, by decide⟩
/-- Operation operand 2 register (register `27`). -/
abbrev nsArg2 : Fin rNS := ⟨27, by decide⟩
/-- Primary output register (register `28`). -/
abbrev nsOut : Fin rNS := ⟨28, by decide⟩
/-- Zero-initialization loop cursor register (register `29`). -/
abbrev nsCur : Fin rNS := ⟨29, by decide⟩
/-- Zero-initialization loop constant-`0` register (register `30`). -/
abbrev nsZ : Fin rNS := ⟨30, by decide⟩
/-- Zero-initialization loop constant-`1` register (register `31`). -/
abbrev nsO : Fin rNS := ⟨31, by decide⟩
/-- General-purpose scratch register `T0` (register `32`). -/
abbrev nsT0 : Fin rNS := ⟨32, by decide⟩
/-- General-purpose scratch register `T1` (register `33`). -/
abbrev nsT1 : Fin rNS := ⟨33, by decide⟩
/-- General-purpose scratch register `T2` (register `34`). -/
abbrev nsT2 : Fin rNS := ⟨34, by decide⟩
/-- General-purpose scratch register `T3` (register `35`). -/
abbrev nsT3 : Fin rNS := ⟨35, by decide⟩
/-- General-purpose scratch register `T4` (register `36`). -/
abbrev nsT4 : Fin rNS := ⟨36, by decide⟩
/-- General-purpose scratch register `T5` (register `37`). -/
abbrev nsT5 : Fin rNS := ⟨37, by decide⟩
/-- General-purpose scratch register `T6` (register `38`). -/
abbrev nsT6 : Fin rNS := ⟨38, by decide⟩
/-- General-purpose scratch register `T7` (register `39`). -/
abbrev nsT7 : Fin rNS := ⟨39, by decide⟩

theorem nsSet_regs_of_gt {x : Data rNS} {r i : Fin rNS} {v : ℕ}
    (hr : 28 ≤ r.val) (hi : i.val ≤ 27) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (fun h => by
    subst h
    omega) _

/-- Boolean mask identifying input/scratch registers (`≥ 23`) of `neimanSolomonSubroutine`. -/
@[expose] def nsInputReg (i : Fin rNS) : Bool := decide (23 ≤ i.val)

/-- Multiplicative constant (`1600`) for the Neiman-Solomon epoch-drift amortized potential. -/
@[expose] def nsPotConst : ℕ := 1600

/-- Amortized potential tracking epoch-drift `nsPotConst * |mCur - mEpoch|`. -/
@[expose] def neimanSolomonPotential (x : Data rNS) : ℕ :=
  nsPotConst * (if x.regs nsMEpoch ≤ x.regs nsMCur then x.regs nsMCur - x.regs nsMEpoch
    else x.regs nsMEpoch - x.regs nsMCur)

/-- Span-allocation code advancing `nsFrontier` by `5 * n + 12 * mCap`. -/
@[expose] def nsAllocSpan : Code .exact rNS := ram_exact[
    nsBase ← nsFrontier; nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN;
    nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap ]

/-- Post-zeroing initialization code populating persistent base registers and epoch counters. -/
@[expose] def nsInitSetup : Code .exact rNS := ram_exact[ nsZeroP ← #0; nsOneP ← #1; nsTwoP ← #2;
    nsMCur ← #0; nsMEpoch ← #0; nsDelta ← #1; nsMatchCnt ← #0; nsMateBase ← nsBase;
    nsDegBase ← nsMateBase + nsN; nsAdjHeadBase ← nsDegBase + nsN;
    nsFreeHeadBase ← nsAdjHeadBase + nsN; nsVFreeBase ← nsFreeHeadBase + nsN;
    nsActBase ← nsVFreeBase + nsN; nsPosBase ← nsActBase + nsMCap;
    nsHeToBase ← nsPosBase + nsMCap; nsT0 ← nsMCap + nsMCap; nsAdjPrevBase ← nsHeToBase + nsT0;
    nsAdjNextBase ← nsAdjPrevBase + nsT0; nsFreePrevBase ← nsAdjNextBase + nsT0;
    nsFreeNextBase ← nsFreePrevBase + nsT0 ]

/-- Doubly-linked list head insertion for either the adjacency (`false`) or free-neighbor (`true`)
half-edge lists. -/
@[expose] def nsDllPushCode (isFree : Bool) : Code .exact rNS :=
  let headB := if isFree then nsFreeHeadBase else nsAdjHeadBase
  let prevB := if isFree then nsFreePrevBase else nsAdjPrevBase
  let nextB := if isFree then nsFreeNextBase else nsAdjNextBase
  ram_exact[
    nsT6 ← headB + nsT3; nsT7 ← *nsT6; nsT6 ← nextB + nsT4; *nsT6 ← nsT7;
    nsT6 ← prevB + nsT4; *nsT6 ← nsZeroP;
    if nsZeroP < nsT7 then [
      nsT7 ← nsT7 - nsOneP; nsT6 ← prevB + nsT7; nsT7 ← nsT4 + nsOneP; *nsT6 ← nsT7
    ] else [ nsT6 ← nsZeroP ];
    nsT6 ← headB + nsT3; nsT7 ← nsT4 + nsOneP; *nsT6 ← nsT7 ]

/-- Doubly-linked list node removal for either the adjacency (`false`) or free-neighbor (`true`)
half-edge lists. -/
@[expose] def nsDllPopCode (isFree : Bool) : Code .exact rNS :=
  let headB := if isFree then nsFreeHeadBase else nsAdjHeadBase
  let prevB := if isFree then nsFreePrevBase else nsAdjPrevBase
  let nextB := if isFree then nsFreeNextBase else nsAdjNextBase
  ram_exact[
    nsT6 ← prevB + nsT4; nsT5 ← *nsT6; nsT6 ← nextB + nsT4; nsT7 ← *nsT6;
    if nsZeroP < nsT5 then [ nsT6 ← nsT5 - nsOneP; nsT6 ← nextB + nsT6; *nsT6 ← nsT7 ]
    else [ nsT6 ← headB + nsT3; *nsT6 ← nsT7 ];
    if nsZeroP < nsT7 then [ nsT6 ← nsT7 - nsOneP; nsT6 ← prevB + nsT6; *nsT6 ← nsT5 ]
    else [ nsT6 ← nsZeroP ] ]

/-- Computes the twin half-edge index `h ⊕ 1` from `rH` into `rOut`. -/
@[expose] def nsTwinCode (rH rOut : Fin rNS) : Code .exact rNS := ram_exact[ nsT7 ← rH % nsTwoP;
    if nsT7 = nsZeroP then [ rOut ← rH + nsOneP ] else [ rOut ← rH - nsOneP ] ]

/-- Single iteration of `nsMarkFreeCode`: pushes the twin half-edge into the neighbor's free
list. -/
@[expose] def nsMarkFreeBody : Code .exact rNS := ram_exact[ nsT2 ← nsT2 - nsOneP;
    nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6; ⟪nsTwinCode nsT2 nsT4⟫; ⟪nsDllPushCode true⟫;
    nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ]

/-- Marks vertex in register `rU` as free and inserts it into all neighbors' free lists. -/
@[expose] def nsMarkFreeCode (rU : Fin rNS) : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + rU;
    *nsT6 ← nsZeroP; nsT6 ← nsAdjHeadBase + rU; nsT2 ← *nsT6;
    while nsZeroP < nsT2 do [ ⟪nsMarkFreeBody⟫ ] ]

/-- Single iteration of `nsMarkNotFreeCode`: pops the twin half-edge from the neighbor's free
list. -/
@[expose] def nsMarkNotFreeBody : Code .exact rNS := ram_exact[ nsT2 ← nsT2 - nsOneP;
    nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6; ⟪nsTwinCode nsT2 nsT4⟫; ⟪nsDllPopCode true⟫;
    nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ]

/-- Marks vertex in register `rU` as not free and removes it from all neighbors' free lists. -/
@[expose] def nsMarkNotFreeCode (rU : Fin rNS) : Code .exact rNS := ram_exact[
    nsT6 ← nsVFreeBase + rU; *nsT6 ← nsOneP; nsT6 ← nsAdjHeadBase + rU; nsT2 ← *nsT6;
    while nsZeroP < nsT2 do [ ⟪nsMarkNotFreeBody⟫ ] ]

/-- Records a matched edge between vertices in `rA` and `rB` and increments `nsMatchCnt`. -/
@[expose] def nsMatchPairCode (rA rB : Fin rNS) : Code .exact rNS := ram_exact[
    nsT6 ← nsMateBase + rA; nsT7 ← rB + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + rB;
    nsT7 ← rA + nsOneP; *nsT6 ← nsT7; nsMatchCnt ← nsMatchCnt + nsOneP ]

/-- Single scan step of `nsSettleLowCode`: searches for a free neighbor or length-3 augmenting
path. -/
@[expose] def nsSettleLowBody : Code .exact rNS := ram_exact[ nsT5 ← nsT1 - nsOneP;
    nsT6 ← nsHeToBase + nsT5; nsT2 ← *nsT6; nsT6 ← nsMateBase + nsT2; nsT3 ← *nsT6;
    if nsT3 = nsZeroP then [ ⟪nsMatchPairCode nsT0 nsT2⟫;
    nsT1 ← nsZeroP ] else [ nsT3 ← nsT3 - nsOneP; nsT6 ← nsFreeHeadBase + nsT3; nsT4 ← *nsT6;
    if nsZeroP < nsT4 then [ nsT4 ← nsT4 - nsOneP; nsT6 ← nsHeToBase + nsT4; nsT1 ← *nsT6;
    nsT6 ← nsMateBase + nsT0; nsT7 ← nsT2 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT2;
    nsT7 ← nsT0 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT3; nsT7 ← nsT1 + nsOneP;
    *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT1; nsT7 ← nsT3 + nsOneP; *nsT6 ← nsT7;
    nsMatchCnt ← nsMatchCnt + nsOneP; ⟪nsMarkNotFreeCode nsT1⟫;
    nsT1 ← nsZeroP ] else [ nsT6 ← nsAdjNextBase + nsT5; nsT1 ← *nsT6 ] ] ]

/-- Settles a low-degree pending vertex `nsT0` via direct match, length-3 augmentation, or
marking free. -/
@[expose] def nsSettleLowCode : Code .exact rNS := ram_exact[ nsT6 ← nsFreeHeadBase + nsT0;
    nsT1 ← *nsT6; if nsZeroP < nsT1 then [ nsT1 ← nsT1 - nsOneP; nsT6 ← nsHeToBase + nsT1;
    nsT1 ← *nsT6; ⟪nsMarkNotFreeCode nsT1⟫;
    ⟪nsMatchPairCode nsT0 nsT1⟫ ] else [ nsT6 ← nsAdjHeadBase + nsT0; nsT1 ← *nsT6;
    while nsZeroP < nsT1 do [ ⟪nsSettleLowBody⟫ ]; nsT6 ← nsMateBase + nsT0; nsT1 ← *nsT6;
    if nsT1 = nsZeroP then [ ⟪nsMarkFreeCode nsT0⟫ ] else [ nsT6 ← nsZeroP ] ] ]

/-- Single scan step of the surrogate-swap loop for high-degree pending vertices. -/
@[expose] def nsSurrogateBody : Code .exact rNS := ram_exact[ nsT5 ← nsT1 - nsOneP;
    nsT6 ← nsHeToBase + nsT5; nsT2 ← *nsT6; nsT6 ← nsMateBase + nsT2; nsT3 ← *nsT6;
    nsT3 ← nsT3 - nsOneP; nsT6 ← nsDegBase + nsT3; nsT4 ← *nsT6;
    if nsT4 < nsDelta then [ nsT6 ← nsMateBase + nsT0; nsT7 ← nsT2 + nsOneP; *nsT6 ← nsT7;
    nsT6 ← nsMateBase + nsT2; nsT7 ← nsT0 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT3;
    *nsT6 ← nsZeroP; nsT0 ← nsT3; nsT1 ← nsZeroP ] else [ nsT6 ← nsAdjNextBase + nsT5;
    nsT1 ← *nsT6 ] ]

/-- Full vertex-settling routine: matches directly if a free neighbor exists, performs a surrogate
swap when `deg(u) > 2 * delta`, and finishes with `nsSettleLowCode`. -/
@[expose] def nsSettleCode : Code .exact rNS := ram_exact[ nsT6 ← nsFreeHeadBase + nsT0;
    nsT1 ← *nsT6; if nsZeroP < nsT1 then [ ⟪nsSettleLowCode⟫ ] else [ nsT6 ← nsDegBase + nsT0;
    nsT2 ← *nsT6; nsT3 ← nsDelta + nsDelta; if nsT3 < nsT2 then [ nsT6 ← nsAdjHeadBase + nsT0;
    nsT1 ← *nsT6; while nsZeroP < nsT1 do [ ⟪nsSurrogateBody⟫ ];
    ⟪nsSettleLowCode⟫ ] else [ ⟪nsSettleLowCode⟫ ] ] ]

/-- Recomputes `nsMEpoch := nsMCur` and `nsDelta := Nat.sqrt (2 * nsMCur) + 1`. -/
@[expose] def nsRecomputeDeltaCode : Code .exact rNS := ram_exact[ nsMEpoch ← nsMCur;
    nsT0 ← nsMCur + nsMCur; nsT0 ← nsT0 + nsOneP; nsT1 ← nsZeroP; nsT2 ← nsOneP;
    while nsT2 < nsT0 do [ nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1;
    nsT2 ← nsT2 + nsOneP ]; nsDelta ← nsT1 + nsOneP ]

/-- Triggers `nsRecomputeDeltaCode` when `2 * mEpoch < mCur` on edge insertion. -/
@[expose] def nsUpdateEpochGrowCode : Code .exact rNS := ram_exact[ nsT0 ← nsMEpoch + nsMEpoch;
    if nsT0 < nsMCur then [ ⟪nsRecomputeDeltaCode⟫ ] else [ nsT6 ← nsZeroP ] ]

/-- Repairs a free vertex `nsT0` whose degree exceeds `2 * delta` during an epoch shrink rebuild. -/
@[expose] def nsCheckFreeVertCode : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + nsT0;
    nsT1 ← *nsT6; if nsT1 = nsZeroP then [ nsT6 ← nsDegBase + nsT0; nsT1 ← *nsT6;
    nsT2 ← nsDelta + nsDelta; if nsT2 < nsT1 then [ ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] else [ nsT6 ← nsZeroP ] ]

/-- Single iteration of the shrink-rebuild scan over active edges in `activeEdges`. -/
@[expose] def nsShrinkRebuildBody : Code .exact rNS := ram_exact[ nsT6 ← nsActBase + nsArg1;
    nsT1 ← *nsT6; nsT1 ← nsT1 + nsT1; nsT6 ← nsHeToBase + nsT1; nsT0 ← *nsT6;
    nsT1 ← nsT1 + nsOneP; nsT6 ← nsHeToBase + nsT1; nsArg2 ← *nsT6; ⟪nsCheckFreeVertCode⟫;
    nsT0 ← nsArg2; ⟪nsCheckFreeVertCode⟫; nsArg1 ← nsArg1 + nsOneP ]

/-- Triggers epoch shrink rebuild when `2 * mCur < mEpoch`, recomputing `delta` and settling all
over-degree free endpoints of active edges. -/
@[expose] def nsShrinkRebuildCode : Code .exact rNS := ram_exact[ nsT0 ← nsMCur + nsMCur;
    if nsT0 < nsMEpoch then [ ⟪nsRecomputeDeltaCode⟫; nsArg1 ← nsZeroP;
    while nsArg1 < nsMCur do [ ⟪nsShrinkRebuildBody⟫ ] ] else [ nsT6 ← nsZeroP ] ]

/-- Inserts the half-edge `nsT1` into `nsArg2`'s free list if `nsArg1` is free. -/
@[expose] def nsPushFreeLoCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg1; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPushCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]

/-- Inserts the half-edge `nsT0` into `nsArg1`'s free list if `nsArg2` is free. -/
@[expose] def nsPushFreeHiCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg2; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg1; nsT4 ← nsT0; ⟪nsDllPushCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]

/-- Post-insertion matching repair handling newly incident free endpoints `nsArg1`, `nsArg2`. -/
@[expose] def nsInsertPostCode : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + nsArg1;
    nsT2 ← *nsT6; nsT6 ← nsVFreeBase + nsArg2; nsT3 ← *nsT6;
    if nsT2 = nsZeroP then [ if nsT3 = nsZeroP then [ nsT0 ← nsArg1; ⟪nsMarkNotFreeCode nsT0⟫;
    nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsMatchPairCode nsArg1 nsArg2⟫ ] else [ nsT0 ← nsArg1; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] ] else [ if nsT3 = nsZeroP then [ nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] ]

/-- Pre-insertion graph update: writes `heTo`, appends to `activeEdges`, and increments degrees. -/
@[expose] def nsInsertPreCode : Code .exact rNS := ram_exact[ nsT0 ← nsArg0 + nsArg0;
    nsT1 ← nsT0 + nsOneP; nsT6 ← nsHeToBase + nsT0; *nsT6 ← nsArg2; nsT6 ← nsHeToBase + nsT1;
    *nsT6 ← nsArg1; nsT6 ← nsActBase + nsMCur; *nsT6 ← nsArg0; nsT6 ← nsPosBase + nsArg0;
    *nsT6 ← nsMCur; nsMCur ← nsMCur + nsOneP; nsT6 ← nsDegBase + nsArg1; nsT7 ← *nsT6;
    nsT7 ← nsT7 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsDegBase + nsArg2; nsT7 ← *nsT6;
    nsT7 ← nsT7 + nsOneP; *nsT6 ← nsT7; nsT3 ← nsArg1; nsT4 ← nsT0 ]

/-- Complete `insertEdge` machine code. -/
@[expose] def nsInsertEdgeCode : Code .exact rNS := ram_exact[ ⟪nsInsertPreCode⟫;
    ⟪nsDllPushCode false⟫; nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPushCode false⟫; ⟪nsPushFreeLoCode⟫;
    ⟪nsPushFreeHiCode⟫; ⟪nsUpdateEpochGrowCode⟫; ⟪nsInsertPostCode⟫ ]

/-- Removes half-edge `nsT1` from `nsArg2`'s free list if `nsArg1` is free. -/
@[expose] def nsPopFreeLoCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg1; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPopCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]

/-- Removes half-edge `nsT0` from `nsArg1`'s free list if `nsArg2` is free. -/
@[expose] def nsPopFreeHiCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg2; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg1; nsT4 ← nsT0; ⟪nsDllPopCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]

/-- Unmatches a deleted edge `(nsArg1, nsArg2)` if it was in the matching and settles both
endpoints. -/
@[expose] def nsDeleteUnmatchCode : Code .exact rNS := ram_exact[ nsT6 ← nsMateBase + nsArg1;
    nsT2 ← *nsT6; nsT3 ← nsArg2 + nsOneP; if nsT2 = nsT3 then [ nsT6 ← nsMateBase + nsArg1;
    *nsT6 ← nsZeroP; nsT6 ← nsMateBase + nsArg2; *nsT6 ← nsZeroP;
    nsMatchCnt ← nsMatchCnt - nsOneP; nsT0 ← nsArg1; ⟪nsSettleCode⟫; nsT6 ← nsMateBase + nsArg2;
    nsT2 ← *nsT6; if nsT2 = nsZeroP then [ nsT0 ← nsArg2;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] else [ nsT6 ← nsZeroP ] ]

/-- Post-deletion repair: unmatches if needed, then checks for an epoch shrink rebuild. -/
@[expose] def nsDeletePostCode : Code .exact rNS :=
  ram_exact[ ⟪nsDeleteUnmatchCode⟫; ⟪nsShrinkRebuildCode⟫ ]

/-- Pre-deletion graph update: swap-removes from `activeEdges` and decrements degrees. -/
@[expose] def nsDeletePreCode : Code .exact rNS := ram_exact[ nsT0 ← nsArg0 + nsArg0;
    nsT1 ← nsT0 + nsOneP; nsT6 ← nsHeToBase + nsT0; nsArg2 ← *nsT6; nsT6 ← nsHeToBase + nsT1;
    nsArg1 ← *nsT6; nsT6 ← nsPosBase + nsArg0; nsT2 ← *nsT6; nsMCur ← nsMCur - nsOneP;
    nsT6 ← nsActBase + nsMCur; nsT3 ← *nsT6; nsT6 ← nsActBase + nsT2; *nsT6 ← nsT3;
    nsT6 ← nsPosBase + nsT3; *nsT6 ← nsT2; nsT6 ← nsDegBase + nsArg1; nsT7 ← *nsT6;
    nsT7 ← nsT7 - nsOneP; *nsT6 ← nsT7; nsT6 ← nsDegBase + nsArg2; nsT7 ← *nsT6;
    nsT7 ← nsT7 - nsOneP; *nsT6 ← nsT7; nsT3 ← nsArg1; nsT4 ← nsT0 ]

/-- Complete `deleteEdge` machine code. -/
@[expose] def nsDeleteEdgeCode : Code .exact rNS := ram_exact[ ⟪nsDeletePreCode⟫;
    ⟪nsDllPopCode false⟫; nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPopCode false⟫; ⟪nsPopFreeLoCode⟫;
    ⟪nsPopFreeHiCode⟫; ⟪nsDeletePostCode⟫ ]

/-- `O(1)` worst-case `matchedMate` query code. -/
@[expose] def nsMatchedMateCode : Code .exact rNS :=
  ram_exact[ nsT0 ← nsMateBase + nsArg0; nsOut ← *nsT0 ]

/-- `O(1)` worst-case `matchingSize` query code. -/
@[expose] def nsMatchingSizeCode : Code .exact rNS := ram_exact[ nsOut ← nsMatchCnt ]

/-- Unified 2-bit-tag dispatcher for `DynamicMatchingOp`:
`(0,0)` = `matchingSize`, `(0,1)` = `matchedMate`, `(1,0)` = `insertEdge`,
`(1,1)` = `deleteEdge`. -/
@[expose] def nsDispatchCode : Code .exact rNS := ram_exact[ if nsTag1 = nsZeroP then [ if nsTag0 =
    nsZeroP then [ ⟪nsMatchingSizeCode⟫ ] else [ ⟪nsMatchedMateCode⟫ ] ] else [ if nsTag0 =
    nsZeroP then [ ⟪nsInsertEdgeCode⟫ ] else [ ⟪nsDeleteEdgeCode⟫ ] ] ]

/-! ### Neiman-Solomon Memory Views, Half-Edge Indexing, and Representation Invariants -/

/-- Memory view of `mate[v]` (`0` or `u + 1`). -/
@[expose] def nsMateOf {n : ℕ} (base : ℕ) (x : Data rNS) (v : Fin n) : ℕ :=
  x.mem (base + v.val)

/-- Memory view of vertex degree `deg[v]`. -/
@[expose] def nsDegOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ :=
  x.mem (base + n + v.val)

/-- Memory view of 1-based adjacency DLL head `adjHead[v]`. -/
@[expose] def nsAdjHeadOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ :=
  x.mem (base + 2 * n + v.val)

/-- Memory view of 1-based free-neighbor DLL head `freeHead[v]`. -/
@[expose] def nsFreeHeadOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ :=
  x.mem (base + 3 * n + v.val)

/-- Memory view of vertex free-list membership flag `vFree[v]` (`0` = free, `1` = not free). -/
@[expose] def nsVFreeOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ :=
  x.mem (base + 4 * n + v.val)

/-- Memory view of active-edge swap-array entry `activeEdges[i]`. -/
@[expose] def nsActOf (n base : ℕ) (x : Data rNS) (i : ℕ) : ℕ :=
  x.mem (base + 5 * n + i)

/-- Memory view of inverse edge position `edgePos[eid]`. -/
@[expose] def nsPosOf (n mCap base : ℕ) (x : Data rNS) (eid : Fin mCap) : ℕ :=
  x.mem (base + 5 * n + mCap + eid.val)

/-- Memory view of half-edge target vertex `heTo[h]`. -/
@[expose] def nsHeToOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 2 * mCap + h.val)

/-- Memory view of adjacency DLL predecessor pointer `adjPrev[h]`. -/
@[expose] def nsAdjPrevOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 4 * mCap + h.val)

/-- Memory view of adjacency DLL successor pointer `adjNext[h]`. -/
@[expose] def nsAdjNextOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 6 * mCap + h.val)

/-- Memory view of free-neighbor DLL predecessor pointer `freePrev[h]`. -/
@[expose] def nsFreePrevOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 8 * mCap + h.val)

/-- Memory view of free-neighbor DLL successor pointer `freeNext[h]`. -/
@[expose] def nsFreeNextOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 10 * mCap + h.val)

/-- Twin half-edge involution `2k ↔ 2k + 1` in `Fin (2 * mCap)`. -/
@[expose] def nsTwinFin {mCap : ℕ} (h : Fin (2 * mCap)) : Fin (2 * mCap) :=
  if h0 : h.val % 2 = 0 then ⟨h.val + 1, by omega⟩ else ⟨h.val - 1, by omega⟩

theorem nsTwinFin_invol {mCap : ℕ} (h : Fin (2 * mCap)) : nsTwinFin (nsTwinFin h) = h := by
  ext
  by_cases h1 : h.val % 2 = 0
  · have h2 : (h.val + 1) % 2 ≠ 0 := by omega
    simp [nsTwinFin, h1, h2]
  · have h2 : (h.val - 1) % 2 = 0 := by omega
    simp [nsTwinFin, h1, h2]
    omega

theorem nsTwinFin_val {mCap : ℕ} (h : Fin (2 * mCap)) :
    (nsTwinFin h).val = if h.val % 2 = 0 then h.val + 1 else h.val - 1 := by
  simp only [nsTwinFin]
  split_ifs <;> rfl

/-- Persistent base-register invariant for `NeimanSolomon` registers `0..18`. -/
structure NSBaseRegs (n mCap base : ℕ) (x : Data rNS) : Prop where
  regs_n : x.regs nsN = n
  regs_mCap : x.regs nsMCap = mCap
  regs_base : x.regs nsBase = base
  regs_frontier : x.regs nsFrontier = base + neimanSolomonSpace n mCap
  regs_zeroP : x.regs nsZeroP = 0
  regs_oneP : x.regs nsOneP = 1
  regs_twoP : x.regs nsTwoP = 2
  regs_mateBase : x.regs nsMateBase = base
  regs_degBase : x.regs nsDegBase = base + n
  regs_adjHeadBase : x.regs nsAdjHeadBase = base + 2 * n
  regs_freeHeadBase : x.regs nsFreeHeadBase = base + 3 * n
  regs_vFreeBase : x.regs nsVFreeBase = base + 4 * n
  regs_actBase : x.regs nsActBase = base + 5 * n
  regs_posBase : x.regs nsPosBase = base + 5 * n + mCap
  regs_heToBase : x.regs nsHeToBase = base + 5 * n + 2 * mCap
  regs_adjPrevBase : x.regs nsAdjPrevBase = base + 5 * n + 4 * mCap
  regs_adjNextBase : x.regs nsAdjNextBase = base + 5 * n + 6 * mCap
  regs_freePrevBase : x.regs nsFreePrevBase = base + 5 * n + 8 * mCap
  regs_freeNextBase : x.regs nsFreeNextBase = base + 5 * n + 10 * mCap

theorem nsBaseRegs_of_eq {n mCap base : ℕ} {x y : Data rNS} (h : NSBaseRegs n mCap base x)
    (hreg : ∀ i : Fin rNS, i.val ≤ 18 → y.regs i = x.regs i) : NSBaseRegs n mCap base y := by
  struct_frame h

/-- Owning vertex of half-edge `h` in the adjacency DLLs (`e.lo` for even `h`, `e.hi` for odd
`h`). -/
@[expose] def nsAdjOwner {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (h : Fin (2 * mCap)) : Option (Fin n) :=
  match handles ⟨h.val / 2, by omega⟩ with
  | none => none
  | some e => if h.val % 2 = 0 then some e.lo else some e.hi

/-- Owning vertex of half-edge `h` in the free-neighbor DLLs (present iff its target vertex has
`vfree = true`). -/
@[expose] def nsFreeOwner {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vfree : Fin n → Bool) (h : Fin (2 * mCap)) : Option (Fin n) :=
  match handles ⟨h.val / 2, by omega⟩ with
  | none => none
  | some e =>
    if h.val % 2 = 0 then (if vfree e.hi then some e.lo else none)
    else (if vfree e.lo then some e.hi else none)

theorem nsAdjOwner_twin_div {mCap : ℕ} (h : Fin (2 * mCap)) :
    (nsTwinFin h).val / 2 = h.val / 2 := by
  have := h.isLt
  simp only [nsTwinFin]
  split_ifs <;> simp <;> omega

/-- Graph-structure invariant for Neiman-Solomon: active-edge swap-array bijection, half-edge
targets `heTo`, `adj` DLL with exact vertex degrees, and `freeNbrs` DLL for `vfree`. -/
structure NSGraphInv (n mCap base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (vfree : Fin n → Bool)
    (x : Data rNS) : Prop where
  handles_inj : ∀ e₁ e₂ e, handles e₁ = some e → handles e₂ = some e → e₁ = e₂
  mCur_eq : x.regs nsMCur = (Finset.univ.filter fun eid : Fin mCap => (handles eid).isSome).card
  act_lt : ∀ i < x.regs nsMCur, nsActOf n base x i < mCap
  act_mem : ∀ i (hi : i < x.regs nsMCur), (handles ⟨nsActOf n base x i, act_lt i hi⟩).isSome ∧
    nsPosOf n mCap base x ⟨nsActOf n base x i, act_lt i hi⟩ = i
  pos_mem : ∀ eid : Fin mCap, (handles eid).isSome → nsPosOf n mCap base x eid < x.regs nsMCur ∧
    nsActOf n base x (nsPosOf n mCap base x eid) = eid.val
  heTo_eq : ∀ eid e, handles eid = some e →
    nsHeToOf n mCap base x ⟨2 * eid.val, by omega⟩ = e.hi.val ∧
    nsHeToOf n mCap base x ⟨2 * eid.val + 1, by omega⟩ = e.lo.val
  vfree_eq : ∀ u : Fin n, nsVFreeOf n base x u = if vfree u then 0 else 1
  adj_dll : ∃ adjLists, DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists ∧
    ∀ v, nsDegOf n base x v = (adjLists v).length
  free_dll : ∃ freeLists, DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) (nsFreeOwner handles vfree) freeLists

/-- Matching-array invariant decoupled from graph/DLL memory. -/
structure NSMateInv (n mCap base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (mate : Fin n → Option (Fin n))
    (x : Data rNS) : Prop where
  mate_eq : ∀ u : Fin n, nsMateOf base x u = match mate u with | none => 0 | some v => v.val + 1
  matchCnt_eq : 2 * x.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (mate u).isSome).card
  mate_symm : ∀ u v, mate u = some v → mate v = some u
  mate_irrefl : ∀ u, mate u ≠ some u
  mate_mem : ∀ u v (h : u < v), mate u = some v → ∃ eid, handles eid = some ⟨u, v, h⟩

/-- Full quiescent representation invariant for `NeimanSolomon` at `(n, mCap, w, base)`. -/
structure NSInv (n mCap w base : ℕ) (s : DynamicMatchingHandleState n mCap)
    (x : Data rNS) : Prop where
  /-- All registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- Persistent base-address and constant registers `0..18` match the arena layout. -/
  baseRegs : NSBaseRegs n mCap base x
  /-- Epoch degree threshold `delta = Nat.sqrt (2 * mEpoch) + 1`. -/
  delta_eq : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1
  /-- Current active edge count does not exceed `2 * mEpoch`. -/
  mCur_le_two_mEpoch : x.regs nsMCur ≤ 2 * x.regs nsMEpoch
  /-- Epoch reference edge count does not exceed `2 * mCur`. -/
  mEpoch_le_two_mCur : x.regs nsMEpoch ≤ 2 * x.regs nsMCur
  /-- Graph-structure invariant with free-list bitset `(s.mate ·).isNone`. -/
  graphInv : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x
  /-- Matching-array invariant synchronized with `s.mate`. -/
  mateInv : NSMateInv n mCap base s.handles s.mate x
  /-- Every free (unmatched) vertex has degree at most `2 * delta`. -/
  free_deg_le : ∀ u : Fin n, s.mate u = none → nsDegOf n base x u ≤ 2 * x.regs nsDelta

end Cslib.DataStructure.DynamicGraph
