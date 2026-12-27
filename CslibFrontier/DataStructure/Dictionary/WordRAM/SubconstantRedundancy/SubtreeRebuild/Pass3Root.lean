/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Base
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-3 Level-1 Root Kernels for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Provides the three `TreeMemRep`-free,
parameter-free (`¬ReadsWidth`) level-1 root `Memory.Prog` kernels used by Pass 3 under the weak
bounds `U ≤ 2 ^ w` and `V ≤ 2 ^ w`, each certified with `RealizesBounded .exact` (`work = 0`),
`Memory.FramedTriple`, and `ModifiesStore` on `SubtreeSpace.coreView`:

1. `rootPoolPreAllocGenProg` (`16` words): appends `addCnt` zero-valued slots to root `u₁` in the
   shared `2 * fe.numRoots`-bucket `rootPoolEnv fe` over arbitrary `cnts` (preserving sibling roots
   and overflow buckets `[fe.numRoots, 2 * fe.numRoots)`), updating `readRootCount` after each push.
2. `pass3PrepRootExtGenProg` (`18` words): counts level-1 entries `c1Ext` in the external
   strict-ancestor table, reads `insCnt = readRootInsCount fe s₀.mem u₁`, returns `⟨c1Ext, 0⟩`
   without modifying memory when `2 * fe.tableCap1 < insCnt + c1Ext`, and otherwise deletes every
   entry's `oldId1` satisfying `jExt = 1 ∧ hasOld = 1` (skipping `hasOld = 0` and `hasOld ≥ 2`)
   and returns `⟨c1Ext, 1⟩`.
3. `pass3FinalizeRootLvl1GenProg` (`17` words): unconditionally rebuilds root `u₁`'s B+-tree slice
   and sets `count = insCount = newCount` via `rootRebuildSliceGenProg`, pops one trailing slot
   under `RootPoolRep (2 ^ fe.valBits)` when `opMode = 2` (every `opMode ≠ 2`, including `0`, `1`,
   `3`, and `opMode ≥ 4`, performs no pop), narrows the pool invariant back to `RootPoolRep V`,
   and constructs a matching abstract `StorageTable`.

## Main definitions

* `SubtreeRebuild.RootPoolPreAllocArgs`, `SubtreeRebuild.encRootPoolPreAllocArgs`,
  `SubtreeRebuild.rootPoolPreAllocFp`, `SubtreeRebuild.rootPoolPreAllocGenProg`,
  `SubtreeRebuild.RootPoolPreAllocPre`, `SubtreeRebuild.RootPoolPreAllocPost`: root-pool
  pre-allocation argument record, encoding, `CoreRegion` footprint, program, safety domain, and
  postcondition.
* `SubtreeRebuild.Pass3PrepRootExtArgs`, `SubtreeRebuild.encPass3PrepRootExtArgs`,
  `SubtreeRebuild.Pass3PrepRootExtOut`, `SubtreeRebuild.encPass3PrepRootExtOut`,
  `SubtreeRebuild.clearedRootMap`, `SubtreeRebuild.pass3PrepRootExtFp`,
  `SubtreeRebuild.pass3PrepRootExtGenProg`, `SubtreeRebuild.Pass3PrepRootExtPre`,
  `SubtreeRebuild.Pass3PrepRootExtPost`: external-table root B+-tree deletion-prep records,
  encodings, pure cleared map, `CoreRegion` footprint, program, safety domain, and postcondition.
* `SubtreeRebuild.Pass3FinalizeRootArgs`, `SubtreeRebuild.encPass3FinalizeRootArgs`,
  `SubtreeRebuild.pass3FinalizeRootFp`, `SubtreeRebuild.pass3FinalizeRootLvl1GenProg`,
  `SubtreeRebuild.Pass3FinalizeRootPre`, `SubtreeRebuild.Pass3FinalizeRootPost`: level-1 root
  finalization argument record, encoding, `CoreRegion` footprint, program, safety domain, and
  postcondition.

## Main results

* `SubtreeRebuild.realizesBounded_rootPoolPreAlloc`, `SubtreeRebuild.rootPoolPreAlloc_spec`:
  `RealizesBounded .exact` and `Memory.FramedTriple` (`cost ≤ 2 + (46 * slabSize + 50) * k`,
  amortized `+ 2 + 204 * k`) for `rootPoolPreAllocGenProg`.
* `SubtreeRebuild.realizesBounded_pass3PrepRootExt`, `SubtreeRebuild.pass3PrepRootExt_spec`:
  `RealizesBounded .exact` and `Memory.FramedTriple` (`cost ≤ 290 * extLen + 2`) for
  `pass3PrepRootExtGenProg`.
* `SubtreeRebuild.realizesBounded_pass3FinalizeRootLvl1`,
  `SubtreeRebuild.pass3FinalizeRootLvl1_spec`: `RealizesBounded .exact` and `Memory.FramedTriple`
  (`cost ≤ 2362 * c1 + 16 + (if opMode = 2 then 36 * slabSize + 8 else 0)`) for
  `pass3FinalizeRootLvl1GenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Private Root-Forest Frame and Potential Helpers -/

section Helpers

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev p3r_reg (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w base).fe.streamBase
    ((canonicalTreeLayout h w base).fe.streamBase + packedWords (layoutTotalBits h) 1 w)

private theorem p3r_span_cb (h : ValidRegime U V n R p_min q_min p_max q_max)
    {G : StoreFootprint CoreRegion} {o : ℕ}
    (hcb : ∀ (r : CoreRegion) {a b : ℕ},
      coreStreamCut h r.toFin.val ≤ a → b ≤ coreStreamCut h (r.toFin.val + 1) →
      (∀ j, a ≤ coreStreamCut h r.toFin.val + j →
        coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r) →
      o + 1 ≤ a ∨ b ≤ o)
    (p : BitSpan CoreRegion)
    (hfit : coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1))
    (hsub : ∀ j ∈ p.bits, j ∈ G.bits p.port) :
    o + 1 ≤ coreStreamCut h p.port.toFin.val + p.off ∨
      coreStreamCut h p.port.toFin.val + p.off + p.len ≤ o :=
  hcb p.port (Nat.le_add_right _ _) hfit fun j h1 h2 => hsub j ⟨by omega, by omega⟩

private theorem p3r_rootPool_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State} (hmod : Memory.Modifies (p3r_reg h w base) s s')
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hK1 : 1 ≤ (canonicalTreeLayout h w base).fe.slabSize)
    (hdir_in : ∀ j, j ∈ G.bits .rootPoolDir)
    (hval_in : ∀ j ∈ (rootPoolValSpan h).bits, j ∈ G.bits .valStore)
    (hdisj : let pe := rootPoolEnv (canonicalTreeLayout h w base).fe
      ∀ off width,
        (off + width ≤ pe.dirBitOff ∨
          (pe.dirBitOff + poolDirBits pe ≤ off ∧ off + width ≤ pe.valPoolBitOff) ∨
          pe.valPoolBitOff + poolValBits pe ≤ off) →
        readBitsAt pe.streamBase off width w s'.mem =
          readBitsAt pe.streamBase off width w s.mem) :
    ModifiesStore ⟨G.bits, ∅⟩ (coreView h w base s.mem) (coreView h w base s'.mem) := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w base).fe
  let fe0 := canonicalRootForestEnv h 0 0 (forestBitOffOf P)
  have hvp_eq := rootPoolVal_add_eq h
  obtain ⟨_, hpl, hsl⟩ := valStore_subregion_le h
  have hvp_fit : coreStreamCut h (rootPoolValSpan h).port.toFin.val +
      (rootPoolValSpan h).off + (rootPoolValSpan h).len ≤
      coreStreamCut h ((rootPoolValSpan h).port.toFin.val + 1) := by
    change rootPoolValOff fe0 + 0 + P.rootValPoolCap * Nat.clog 2 P.valBound ≤ layoutTotalBits h - 1
    dsimp only [fe0, P] at hvp_eq ⊢
    omega
  have hpo : (rootPoolEnv fe).dirBitOff = rootPoolOff fe0 := rfl
  have hpv : (rootPoolEnv fe).valPoolBitOff = rootPoolValOff fe0 := rfl
  have hpend : (rootPoolEnv fe).valPoolBitOff + poolValBits (rootPoolEnv fe) =
      rootPoolValOff fe0 + P.rootValPoolCap * Nat.clog 2 P.valBound := rfl
  have hdb : (rootPoolEnv fe).dirBitOff + poolDirBits (rootPoolEnv fe) = rootPoolValOff fe0 := by
    change rootPoolOff fe + poolDirFields (rootPoolEnv fe) * fe.ptrBits = rootPoolValOff fe0
    rw [poolDirFields_rootPoolEnv hK1]
    rfl
  refine coreModifies_of_stream_bits h G hmod hfr fun o _ hcb => ?_
  have hd : o + 1 ≤ rootPoolOff fe0 ∨ rootPoolValOff fe0 ≤ o :=
    hcb .rootPoolDir le_rfl le_rfl fun j _ _ => hdir_in j
  have hv : o + 1 ≤ rootPoolValOff fe0 + 0 ∨
      rootPoolValOff fe0 + 0 + P.rootValPoolCap * Nat.clog 2 P.valBound ≤ o :=
    p3r_span_cb h hcb (rootPoolValSpan h) hvp_fit hval_in
  refine hdisj o 1 ?_
  change o + 1 ≤ (rootPoolEnv fe).dirBitOff ∨
    ((rootPoolEnv fe).dirBitOff + poolDirBits (rootPoolEnv fe) ≤ o ∧
      o + 1 ≤ (rootPoolEnv fe).valPoolBitOff) ∨
    (rootPoolEnv fe).valPoolBitOff + poolValBits (rootPoolEnv fe) ≤ o
  rw [hdb, hpend, hpo, hpv]
  omega

private theorem p3r_rootBTree_span_eq {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ) :
    let fe := (canonicalTreeLayout h w base).fe
    let p := rootSpanWith h .seeds u₁ .btree
    coreStreamCut h p.port.toFin.val + p.off = rootSliceOff fe u₁ ∧
      p.len = oneSliceBits fe := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨hs, _, _, _⟩ :=
    rootOff_shift h w (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf P)
  refine ⟨?_, rfl⟩
  change forestBitOffOf P +
      (rootSlicesOff (canonicalRootForestEnv h 0 0 0) + u₁ * oneSliceBits fe) =
    rootSlicesOff fe + u₁ * oneSliceBits fe
  rw [← Nat.add_assoc, ← hs]
  rfl

private theorem p3r_rootPoolPot_cnts {e : RootPoolEnv} {c₁ c₂ : ℕ → ℕ} {m : ℕ → ℕ}
    (hc : ∀ u < e.numRoots, c₁ u = c₂ u) :
    rootPoolPot e c₁ m = rootPoolPot e c₂ m :=
  Finset.sum_congr rfl fun u hu => by rw [hc u (Finset.mem_range.mp hu)]

private theorem p3r_rootCountsOf_update {fe : RootForestEnv} {m₀ m₁ : ℕ → ℕ}
    {cnts : ℕ → ℕ} {u₁ c' : ℕ} (hu : u₁ < fe.numRoots)
    (hcnt0 : ∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe m₀ u)
    (hself : readRootCount fe m₁ u₁ = c')
    (hoth : ∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe m₁ u = readRootCount fe m₀ u) :
    ∀ u < 2 * fe.numRoots, Function.update cnts u₁ c' u = rootCountsOf fe m₁ u := fun u hu2 => by
  rw [rootCountsOf_update hu hself hoth, Function.update_apply, Function.update_apply, hcnt0 u hu2]

private theorem p3r_rootHdr_end_le_slices {fe : RootForestEnv} {u : ℕ} (hu : u < fe.numRoots) :
    fe.forestBitOff + u * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ rootSlicesOff fe := by
  have hm := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 * fe.ptrBits) hu
  have h0 := (rootHdr_mul fe.numRoots fe.ptrBits).1
  dsimp only [rootSlicesOff, rootHdrBits]
  omega

end Helpers

/-! ## Section 2: Shared Root-Pool Pre-Allocation (`rootPoolPreAllocGenProg`) -/

/-- `16`-word argument record `(fe, rootU1, addCnt)` for `rootPoolPreAllocGenProg`. -/
structure RootPoolPreAllocArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Target level-1 root index `u₁ < fe.numRoots`. -/
  rootU1 : ℕ
  /-- Number of zero-valued slots to append to root `u₁`. -/
  addCnt : ℕ
  deriving DecidableEq

/-- Faithful `16`-word register encoding of `RootPoolPreAllocArgs`. -/
word_enc_structure encRootPoolPreAllocArgs : RootPoolPreAllocArgs where
  fe : encRootForestEnv, rootU1 : wordWords, addCnt : wordWords

instance : WordEncoding RootPoolPreAllocArgs := ⟨16, encRootPoolPreAllocArgs⟩

/-- `CoreRegion` write footprint of `rootPoolPreAllocGenProg` on root `u₁`: root `u₁`'s header
slot, `.rootPoolDir`, and `rootPoolValSpan h`. -/
@[expose] def rootPoolPreAllocFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    ((rootSpanWith h .seeds u₁ .hdr).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ .hdr).bits) ∨
    rg = .rootPoolDir ∨
    ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits), ∅⟩

private def rootPushZeroStepProg : (RootForestEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((fe, u₁), c) => do
    let pe ← mkRootPoolEnvGenProg fe
    poolPushBackGenProg (pe, (u₁, (c, 0)))
    writeRootHdrGenProg (fe, (2 * u₁, c + 1))
    pure (c + 1)

private def RootPushZeroStepPre (w : ℕ) : (RootForestEnv × ℕ) × ℕ → Memory.State → Prop
  | ((fe, u₁), c), s =>
    MkRootPoolEnvPre w fe s ∧
    PoolPushBackPre w (rootPoolEnv fe, (u₁, (c, 0))) s ∧
    Fits w (2 * u₁) ∧ Fits w (c + 1) ∧ Fits w 2 ∧
    WriteRootHdrPre w (fe, (2 * u₁, c + 1))
      ((Memory.spec 0).clientState s (poolPushBackGenProg (rootPoolEnv fe, (u₁, (c, 0)))))

private theorem realizesBounded_rootPushZeroStep :
    RealizesBounded .exact rootPushZeroStepProg encode encode
      RootPushZeroStepPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_poolPushBackGen,
    realizesBounded_writeRootHdrGen]
  all_goals
    rcases d with ⟨⟨fe, u₁⟩, c⟩
    obtain ⟨hmk, hpush, _, _, _, hwh⟩ := h
    try rw [clientState_mkRootPoolEnvGenProg]
    try rw [clientResult_mkRootPoolEnvGenProg]
    first | exact hmk | exact hpush | exact hwh | wram_omega

private def rootPushZeroIterProg : ((RootForestEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((ctx, c₀), fuel) => iterate rootPushZeroStepProg ctx fuel c₀

/-- Non-exposed parameter-free (`¬ReadsWidth`) root-pool pre-allocation program: reads
`old = readRootCount a.fe mem a.rootU1` and appends `a.addCnt` zero-valued slots to bucket
`a.rootU1`, writing the incremented `count` header after each push. -/
def rootPoolPreAllocGenProg (a : RootPoolPreAllocArgs) : Memory.Prog Unit := do
  let old ← readRootHdrGenProg (a.fe, 2 * a.rootU1)
  let _ ← rootPushZeroIterProg (((a.fe, a.rootU1), old), a.addCnt)
  pure ()

/-- Safety domain for `rootPoolPreAllocGenProg`, discharged by `rootPoolPreAlloc_spec`. -/
def RootPoolPreAllocPre (w : ℕ) (a : RootPoolPreAllocArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (2 * a.rootU1) ∧
  ReadRootHdrPre w (a.fe, 2 * a.rootU1) s ∧
  iterationSafe rootPushZeroStepProg RootPushZeroStepPre w (a.fe, a.rootU1) a.addCnt
    ((Memory.spec 0).clientResult s (readRootHdrGenProg (a.fe, 2 * a.rootU1)))
    ((Memory.spec 0).clientState s (readRootHdrGenProg (a.fe, 2 * a.rootU1)))

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`rootPoolPreAllocGenProg`. -/
theorem realizesBounded_rootPoolPreAlloc :
    RealizesBounded .exact rootPoolPreAllocGenProg encode encode
      RootPoolPreAllocPre (fun _ _ => 0) := by
  have hIter : RealizesBounded .exact rootPushZeroIterProg encode encode
      (fun w ((ctx, c₀), fuel) s =>
        iterationSafe rootPushZeroStepProg RootPushZeroStepPre w ctx fuel c₀ s)
      (fun _ _ => 0) :=
    RealizesBounded.iterate₀ (encode (α := RootForestEnv × ℕ)) (encode (α := ℕ))
      realizesBounded_rootPushZeroStep fun ⟨⟨_, _⟩, _⟩ _ => by
        simp only [rootPushZeroStepProg, mkRootPoolEnvGenProg_eq, pure_bind, memoryCost_bind',
          memoryCost_writeRootHdrGenProg, memoryCost_pure, Nat.add_zero]
        omega
  realize [realizesBounded_readRootHdrGen, hIter]
  all_goals
    obtain ⟨_, _, hrd, hsafe⟩ := h
    first | exact hrd | exact hsafe | wram_omega

/-- Postcondition of `rootPoolPreAlloc_spec` after appending `k` zero-valued slots to root `u₁`
from `s₀` over arbitrary `2 * fe.numRoots`-bucket counts `cnts`. -/
structure RootPoolPreAllocPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ k : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `rootPoolPreAllocFp h u₁`. -/
  modifies : ModifiesStore (rootPoolPreAllocFp h u₁)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Root `u₁`'s stored count equals `cnts u₁ + k`. -/
  count_eq : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = cnts u₁ + k
  /-- Every other root's stored count is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Every root's stored lazy insertion counter (including `u₁`) is unchanged. -/
  insCount_eq : ∀ u < (canonicalTreeLayout h w base).fe.numRoots,
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Updated shared-pool invariant preserving all other buckets (including overflow buckets
  `[fe.numRoots, 2 * fe.numRoots)`) and prior entries of `u₁`, with `0` in each appended slot. -/
  pool_rep : ∃ vals',
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
      (Function.update cnts u₁ (cnts u₁ + k)) vals' t.mem ∧
    (∀ u, u ≠ u₁ → ∀ i, vals' u i = vals u i) ∧
    (∀ i < cnts u₁, vals' u₁ i = vals u₁ i) ∧
    (∀ i, cnts u₁ ≤ i → i < cnts u₁ + k → vals' u₁ i = 0)
  /-- Amortized `rootPoolPot` bound over arbitrary `cnts`. -/
  pool_amort :
    let fe := (canonicalTreeLayout h w base).fe
    let pe := rootPoolEnv fe
    memoryCost (rootPoolPreAllocGenProg ⟨fe, u₁, k⟩) s₀ +
        100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + k)) t.mem ≤
      100 * rootPoolPot pe cnts s₀.mem + 2 + 204 * k
  /-- Guarded amortized `rootForestPot` bound when `cnts` matches `rootCountsOf fe s₀.mem` on all
  `2 * fe.numRoots` buckets. -/
  forest_amort :
    let fe := (canonicalTreeLayout h w base).fe
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s₀.mem u) →
    memoryCost (rootPoolPreAllocGenProg ⟨fe, u₁, k⟩) s₀ + rootForestPot fe t.mem ≤
      rootForestPot fe s₀.mem + 2 + 204 * k

section PreAlloc

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev p3r_valsExt (u₁ old j : ℕ) (vals vs : ℕ → ℕ → ℕ) : Prop :=
  (∀ u, u ≠ u₁ → ∀ i, vs u i = vals u i) ∧
  (∀ i < old, vs u₁ i = vals u₁ i) ∧
  (∀ i, old ≤ i → i < old + j → vs u₁ i = 0)

private theorem p3r_valsExt_step {u₁ old j c : ℕ} {vals vs : ℕ → ℕ → ℕ}
    (hc : c = old + j) (hv : p3r_valsExt u₁ old j vals vs) :
    p3r_valsExt u₁ old (j + 1) vals (Function.update vs u₁ (Function.update (vs u₁) c 0)) := by
  obtain ⟨hoth, hold, hnew⟩ := hv
  refine ⟨fun u hne i => ?_, fun i hlt => ?_, fun i hlo hlt => ?_⟩
  · rw [Function.update_of_ne hne]
    exact hoth u hne i
  · rw [Function.update_self, Function.update_of_ne (by omega)]
    exact hold i hlt
  · rw [Function.update_self]
    rcases eq_or_ne i c with rfl | hne
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne hne]
      exact hnew i hlo (by omega)

private structure PreAllocInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ : ℕ) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₀ : Memory.State)
    (j c : ℕ) (t : Memory.State) : Prop where
  c_eq : c = cnts u₁ + j
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : ModifiesStore (rootPoolPreAllocFp h u₁) (coreView h w base s₀.mem) (coreView h w base t.mem)
  cnt_u : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = cnts u₁ + j
  cnt_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u
  ins_eq : ∀ u < (canonicalTreeLayout h w base).fe.numRoots,
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  pool : ∃ vals',
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
      (Function.update cnts u₁ (cnts u₁ + j)) vals' t.mem ∧
    p3r_valsExt u₁ (cnts u₁) j vals vals'

private theorem p3r_writeCount_mod {w base u₁ v : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s₁ s₂ : Memory.State}
    (hw : 0 < w) (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hfr : base + totalSpaceWords h w ≤ s₁.frontier)
    (hmod : Memory.Modifies (p3r_reg h w base) s₁ s₂)
    (hst : s₂ =
      { mem := writeBitsAt (canonicalTreeLayout h w base).fe.streamBase
          ((canonicalTreeLayout h w base).fe.forestBitOff +
            (2 * u₁) * (canonicalTreeLayout h w base).fe.ptrBits)
          (canonicalTreeLayout h w base).fe.ptrBits w s₁.mem v,
        frontier := s₁.frontier }) :
    ModifiesStore (rootPoolPreAllocFp h u₁)
      (coreView h w base s₁.mem) (coreView h w base s₂.mem) := by
  let fe := (canonicalTreeLayout h w base).fe
  have hm0 := (rootHdr_mul u₁ fe.ptrBits).1
  refine coreModifies_of_stream_bits h (rootPoolPreAllocFp h u₁) hmod hfr fun o _ hcb => ?_
  have hs : o + 1 ≤ fe.forestBitOff + u₁ * (2 * fe.ptrBits) ∨
      fe.forestBitOff + u₁ * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ o :=
    p3r_span_cb h hcb (rootSpanWith h .seeds u₁ .hdr)
      (rootSpanWith_fit h (.inl rfl) hu .hdr) fun _ hj => .inl ⟨rfl, hj⟩
  rw [hst]
  dsimp only [fe] at hm0 hs
  exact readBitsAt_writeBitsAt_of_disjoint hw (by omega) s₁.mem v

private theorem rootPushZeroStep_spec {w base u₁ k j c : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ t : Memory.State}
    (hv₀ : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s₀)
    (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hcap_r : cnts u₁ + k ≤ (canonicalTreeLayout h w base).fe.tableCap1)
    (hcap_p : (∑ u ∈ Finset.range (2 * (canonicalTreeLayout h w base).fe.numRoots), cnts u) + k ≤
      (canonicalTreeLayout h w base).fe.poolCap)
    (hj : j < k) (hi : PreAllocInv h w base u₁ cnts vals s₀ j c t) :
    let fe := (canonicalTreeLayout h w base).fe
    let pe := rootPoolEnv fe
    RootPushZeroStepPre w ((fe, u₁), c) t ∧
    Memory.FramedTriple w t (rootPushZeroStepProg ((fe, u₁), c)) (46 * fe.slabSize + 50)
      (p3r_reg h w base) fun c' t' =>
        PreAllocInv h w base u₁ cnts vals s₀ (j + 1) c' t' ∧
        memoryCost (rootPushZeroStepProg ((fe, u₁), c)) t +
            100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + (j + 1))) t'.mem ≤
          100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + j)) t.mem + 204 := by
  intro fe pe
  have hv : RootForestEnvValid w (layoutTotalBits h) V fe t := hv₀.of_frontier hi.fr.ge
  have hptr := rootPoolPtrBounds_of_valid hv
  have hu2 : u₁ < 2 * fe.numRoots := lt_rootPoolEnv_numRoots hu
  have h2u : 2 * u₁ < 2 * fe.numRoots := Nat.mul_lt_mul_of_pos_left hu Nat.two_pos
  have htc_p := hv.two_tableCap1_add_two_lt_pow
  obtain ⟨_, h2nr, _, _, _, _, _, _, _, _, htc1_w, _⟩ := rootForest_subterms_lt_pow hv
  have h2nr' : 2 * fe.numRoots < 2 ^ w := h2nr
  have htc1' : fe.tableCap1 + 1 < 2 ^ w := htc1_w
  have hc_eq : c = cnts u₁ + j := hi.c_eq
  have hsum_upd := Finset.sum_apply_update_add_of_mem (Finset.mem_range.mpr hu2)
    (fun _ x => x) cnts (cnts u₁ + j)
  have hcr : c + 1 ≤ fe.tableCap1 := (by omega : c + 1 ≤ cnts u₁ + k).trans hcap_r
  have hcp : (∑ u ∈ Finset.range (2 * fe.numRoots), Function.update cnts u₁ (cnts u₁ + j) u) + 1 ≤
      fe.poolCap := by
    dsimp only [fe] at hsum_upd ⊢
    omega
  have hcnt_u := hc_eq.trans (Function.update_self u₁ (cnts u₁ + j) cnts).symm
  obtain ⟨vs, hrep, hvext⟩ := hi.pool
  obtain ⟨_, s₁, _, hst₁, hp₁, hm₁, hfr₁, hwf₁, hpot₁, hrep₁, hdis₁⟩ :=
    (poolPushBack_framedTriple hv.pool hi.wf hv.frontier_le hptr hrep hu2 hcnt_u hcr hcp
      hv.V_pos).exists_eq
  have hv₁ := hv.of_frontier hfr₁.ge
  obtain ⟨_, s₂, _, hst₂, hw₂, hm₂, hwf₂, hfr₂, hcnt₂, hoth₂, hdis₂⟩ :=
    (writeRootHdr_framedTriple (v := c + 1) hv₁ hwf₁ h2u (by omega)).exists_eq
  have hupd : Function.update (Function.update cnts u₁ (cnts u₁ + j)) u₁ (c + 1) =
      Function.update cnts u₁ (cnts u₁ + (j + 1)) := by
    rw [Function.update_idem, hc_eq, Nat.add_assoc]
  obtain ⟨_, hhdr₁, _, _⟩ := pool_write_frame (fe := fe) rfl fun o wd _ hhi => hdis₁ o wd (.inl hhi)
  obtain ⟨_, _, hpool₂, hpot₂⟩ :=
    hdr_write_frame (V := V) (fe := fe) rfl fun o wd hlo => hdis₂ o wd (.inr hlo)
  have hcm₁ := p3r_rootPool_mod h (rootPoolPreAllocFp h u₁) hm₁ (hfr₀.trans_eq hi.fr.symm)
    hv.slabSize_ge (fun _ => .inr (.inl rfl)) (fun _ hx => .inr (.inr ⟨rfl, hx⟩)) hdis₁
  have hcm₂ := p3r_writeCount_mod h (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge) hu
    (hfr₀.trans_eq (hfr₁.trans hi.fr).symm) hm₂
    (hst₂.symm.trans (clientState_writeRootHdrGenProg fe (2 * u₁) (c + 1) s₁))
  refine ⟨⟨⟨layoutTotalBits h, V, hv⟩,
    ⟨layoutTotalBits h, V, _, vs, hv.pool, hv.frontier_le, hptr, hrep, hu2, hcnt_u, hcr, hcp,
      hv.V_pos⟩,
    h2u.trans h2nr', show c + 1 < 2 ^ w by omega, show 2 < 2 ^ w by omega,
    ⟨layoutTotalBits h, V, hst₁.symm ▸ hv₁, h2u, by omega⟩⟩, ?_⟩
  dsimp only [rootPushZeroStepProg]
  rw [mkRootPoolEnvGenProg_eq, pure_bind, show (50 : ℕ) = 46 + 4 from rfl, ← Nat.add_assoc _ 46 4]
  refine hp₁.call_eq (c₂ := 4) subset_rfl (hw₂.call_eq (c₂ := 0) subset_rfl
    (Memory.FramedTriple.pure ⟨⟨by omega, hfr₂.trans (hfr₁.trans hi.fr), hwf₂,
      (hi.mod.trans hcm₁).trans hcm₂, hcnt₂.trans (by omega),
      fun u (hu' : u < fe.numRoots) hne => (hoth₂ (2 * u) (by omega) (by omega)).trans
        ((hhdr₁ u hu').1.trans (hi.cnt_oth u hu' hne)),
      fun u (hu' : u < fe.numRoots) => (hoth₂ (2 * u + 1) (by omega) (by omega)).trans
        ((hhdr₁ u hu').2.trans (hi.ins_eq u hu')),
      ⟨_, hupd ▸ hpool₂ _ _ hrep₁, p3r_valsExt_step hc_eq hvext⟩⟩, ?_⟩))
  simp only [memoryCost_bind', memoryCost_writeRootHdrGenProg, memoryCost_pure, Nat.add_zero, pe,
    hpot₂]
  rw [hupd] at hpot₁
  omega

/-- Paired safety and `Memory.FramedTriple` specification (`cost ≤ 2 + (46 * slabSize + 50) * k`,
amortized `+ 2 + 204 * k`) for `rootPoolPreAllocGenProg` over arbitrary `2 * fe.numRoots`-bucket
counts `cnts`. -/
theorem rootPoolPreAlloc_spec {w base u₁ k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier) (hwf : Memory.WellFormed w s₀)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem)
    (hcnt : readRootCount (canonicalTreeLayout h w base).fe s₀.mem u₁ = cnts u₁)
    (hcap_r : cnts u₁ + k ≤ (canonicalTreeLayout h w base).fe.tableCap1)
    (hcap_p : (∑ u ∈ Finset.range (2 * (canonicalTreeLayout h w base).fe.numRoots), cnts u) + k ≤
      (canonicalTreeLayout h w base).fe.poolCap) :
    let fe := (canonicalTreeLayout h w base).fe
    let arg : RootPoolPreAllocArgs := ⟨fe, u₁, k⟩
    RootPoolPreAllocPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (rootPoolPreAllocGenProg arg) (2 + (46 * fe.slabSize + 50) * k)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => RootPoolPreAllocPost h w base u₁ k cnts vals s₀ t := by
  intro fe arg
  let pe := rootPoolEnv fe
  have hv₀ := canonical_rootForestEnvValid (base := base) h hU hV hfr
  obtain ⟨_, h2nr, _⟩ := rootForest_subterms_lt_pow hv₀
  have h2nr' : 2 * fe.numRoots < 2 ^ w := h2nr
  have h2u : 2 * u₁ < 2 * fe.numRoots := Nat.mul_lt_mul_of_pos_left hu Nat.two_pos
  have hr_raw := readRootHdr_framedTriple hv₀ h2u
  obtain ⟨_, hmc_r, _, _⟩ := framedTriple_iff_realization.mp hr_raw
  obtain ⟨r₀, s_r, hr_res, hr_st, hr_ft, _, hr_eq, hs_r⟩ := hr_raw.exists_eq
  have hr_cnt : r₀ = cnts u₁ := hr_eq.trans hcnt
  have hupd0 : Function.update cnts u₁ (cnts u₁ + 0) = cnts := Function.update_eq_self u₁ cnts
  obtain ⟨hsafe, hiter_ft⟩ := Memory.FramedTriple.iterate_with_potential (w := w) (s := s₀)
    (body := rootPushZeroStepProg) (safe := RootPushZeroStepPre) (d := (fe, u₁))
    (c := 46 * fe.slabSize + 50) (n := k) (B := 204) (a₀ := cnts u₁) (S := p3r_reg h w base)
    (fun j _ t => 100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + j)) t.mem)
    (PreAllocInv h w base u₁ cnts vals s₀)
    ⟨rfl, rfl, hwf, ModifiesStore.refl _ _, hcnt, fun _ _ _ => rfl, fun _ _ => rfl,
      ⟨vals, hupd0.symm ▸ hrep, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩⟩
    (fun _ hj _ _ hi _ => rootPushZeroStep_spec hv₀ hfr hu hcap_r hcap_p hj hi)
    (fun _ _ hi _ hpot => And.intro hi hpot)
  obtain ⟨_, s_end, _, _, hlp_eq, _, hf, hpot_lp⟩ := hiter_ft.exists_eq
  have hpa : memoryCost (rootPoolPreAllocGenProg arg) s₀ +
      100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + k)) s_end.mem ≤
      100 * rootPoolPot pe cnts s₀.mem + 2 + 204 * k := by
    simp only [arg, fe, pe, rootPoolPreAllocGenProg, rootPushZeroIterProg, memoryCost_bind',
      hr_res, hr_st, hr_cnt, hs_r, memoryCost_pure, Nat.add_zero,
      Function.update_eq_self] at hpot_lp hmc_r ⊢
    omega
  refine ⟨⟨show 2 < 2 ^ w by omega, h2u.trans h2nr', ⟨layoutTotalBits h, V, hv₀, h2u⟩, ?_⟩, ?_⟩
  · dsimp only [arg]
    rwa [hr_res, hr_st, hr_cnt, hs_r]
  · dsimp only [arg, rootPoolPreAllocGenProg, rootPushZeroIterProg]
    refine hr_ft.call_eq (c₂ := (46 * fe.slabSize + 50) * k) (Set.empty_subset _) ?_
    rw [hr_cnt, hs_r]
    refine hlp_eq.call_eq (c₂ := 0) subset_rfl (Memory.FramedTriple.pure
      ⟨hf.fr, hf.wf, hf.mod, hf.cnt_u, hf.cnt_oth, hf.ins_eq, hf.pool, hpa, fun hc0 => ?_⟩)
    have hp0 := p3r_rootPoolPot_cnts (e := pe) (m := s₀.mem) hc0
    have hp1 := p3r_rootPoolPot_cnts (e := pe) (m := s_end.mem)
      (p3r_rootCountsOf_update hu hc0 hf.cnt_u hf.cnt_oth)
    have hins : ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s_end.mem u =
        ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe s₀.mem u :=
      Finset.sum_congr rfl fun u hu' => hf.ins_eq u (Finset.mem_range.mp hu')
    dsimp only [rootForestPot, pe, fe, arg] at hp0 hp1 hins hpa ⊢
    rw [← hp0, ← hp1, hins]
    omega

end PreAlloc

/-! ## Section 3: External-Table Root B+-Tree Deletion Prep (`pass3PrepRootExtGenProg`) -/

/-- `18`-word argument record for `pass3PrepRootExtGenProg`. -/
structure Pass3PrepRootExtArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Starting bit offset of the external strict-ancestor slot table. -/
  extTabBitOff : ℕ
  /-- Uniform bit width `descFieldBits` of each external-table field. -/
  descFieldBits : ℕ
  /-- Target level-1 root index `u₁ < fe.numRoots`. -/
  rootU1 : ℕ
  /-- Number of external-table entries (`extLen ≤ workMaxSubtreeItems P`). -/
  extLen : ℕ
  deriving DecidableEq

/-- Faithful `18`-word register encoding of `Pass3PrepRootExtArgs`. -/
word_enc_structure encPass3PrepRootExtArgs : Pass3PrepRootExtArgs where
  fe : encRootForestEnv, extTabBitOff : wordWords, descFieldBits : wordWords,
  rootU1 : wordWords, extLen : wordWords

instance : WordEncoding Pass3PrepRootExtArgs := ⟨18, encPass3PrepRootExtArgs⟩

/-- `2`-word output `(c1Ext, incMode)` of `pass3PrepRootExtGenProg`. -/
structure Pass3PrepRootExtOut where
  /-- Count of external-table entries in `[0, extLen)` with `jExt = 1` (regardless of `hasOld`). -/
  c1Ext : ℕ
  /-- `0` when `2 * tableCap1 < insCnt + c1Ext` (full rebuild deferred, memory untouched);
  `1` when incremental deletions ran. -/
  incMode : ℕ
  deriving DecidableEq

/-- Faithful `2`-word register encoding of `Pass3PrepRootExtOut`. -/
word_enc_structure encPass3PrepRootExtOut : Pass3PrepRootExtOut where
  c1Ext : wordWords, incMode : wordWords

instance : WordEncoding Pass3PrepRootExtOut := ⟨2, encPass3PrepRootExtOut⟩

/-- Pure root B+-tree map obtained from `mapFn₀` by clearing `e.oldId1` for each external-table
entry `e = readExtEntry dec mem i` (`i < k`) satisfying `e.jExt = 1 ∧ e.hasOld = 1`. Entries with
`e.hasOld = 0` or `e.hasOld ≥ 2` (any `e.hasOld ≠ 1`) are skipped. -/
@[expose] def clearedRootMap (dec : SlotDecodeCfg) (mem : ℕ → ℕ) (mapFn₀ : ℕ → Option ℕ) :
    ℕ → ℕ → Option ℕ
  | 0 => mapFn₀
  | k + 1 =>
    let e := readExtEntry dec mem k
    let prev := clearedRootMap dec mem mapFn₀ k
    if e.jExt = 1 ∧ e.hasOld = 1 then Function.update prev e.oldId1 none else prev

/-- `CoreRegion` write footprint of `pass3PrepRootExtGenProg` on root `u₁`: root `u₁`'s B+-tree
slice alone. -/
@[expose] def pass3PrepRootExtFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    (rootSpanWith h .seeds u₁ .btree).port = rg ∧
      i ∈ (rootSpanWith h .seeds u₁ .btree).bits, ∅⟩

private abbrev p3r_extDec (a : Pass3PrepRootExtArgs) : SlotDecodeCfg :=
  ⟨0, 0, 0, 0, 0, 0, 0, a.descFieldBits, a.extTabBitOff, 0, 0, 0, 0, 0,
    ⟨a.fe.w, a.fe.streamBase, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

private def p3r_readExtProg : Pass3PrepRootExtArgs × ℕ → Memory.Prog ExtEntry
  | (a, i) => readExtEntryGenProg
      (⟨0, 0, 0, 0, 0, 0, 0, a.descFieldBits, a.extTabBitOff, 0, 0, 0, 0, 0,
        ⟨a.fe.w, a.fe.streamBase, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩, i)

private theorem realizesBounded_p3r_readExt :
    RealizesBounded .exact p3r_readExtProg encode encode
      (fun w (a, i) s => ReadExtEntryPre w (p3r_extDec a, i) s) (fun _ _ => 0) := by
  realize [realizesBounded_readExtEntryGen]
  rcases d with ⟨a, i⟩
  exact h

private theorem p3r_readExt_sc (a : Pass3PrepRootExtArgs) (i : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (p3r_readExtProg (a, i)) = s ∧
    memoryCost (p3r_readExtProg (a, i)) s = 8 ∧
    (Memory.spec 0).clientResult s (p3r_readExtProg (a, i)) =
      readExtEntry (p3r_extDec a) s.mem i :=
  readExtEntry_state_and_cost (p3r_extDec a) i s

private def prepExtCountStepProg : (Pass3PrepRootExtArgs × ℕ) × ℕ → Memory.Prog ℕ
  | ((a, i), acc) => do
    let e ← p3r_readExtProg (a, i)
    if e.jExt = 1 then pure (acc + 1) else pure acc

private def PrepExtCountStepPre (w : ℕ) : (Pass3PrepRootExtArgs × ℕ) × ℕ → Memory.State → Prop
  | ((a, i), acc), s =>
    Fits w 1 ∧ Fits w (acc + 1) ∧ ReadExtEntryPre w (p3r_extDec a, i) s

private theorem realizesBounded_prepExtCountStep :
    RealizesBounded .exact prepExtCountStepProg encode encode
      PrepExtCountStepPre (fun _ _ => 0) := by
  realize [realizesBounded_p3r_readExt]
  all_goals
    rcases d with ⟨⟨a, i⟩, acc⟩
    obtain ⟨_, _, _⟩ := h
    assumption

private def prepExtDelStepProg : Pass3PrepRootExtArgs × ℕ → Memory.Prog Unit
  | (a, i) => do
    let e ← p3r_readExtProg (a, i)
    if e.jExt = 1 then
      if e.hasOld = 1 then do
        let se ← mkRootSliceEnvGenProg (a.fe, a.rootU1)
        btreeDeleteGenProg (se, e.oldId1)
      else pure ()
    else pure ()

private def PrepExtDelStepPre (w : ℕ) : Pass3PrepRootExtArgs × ℕ → Memory.State → Prop
  | (a, i), s =>
    let e := readExtEntry (p3r_extDec a) s.mem i
    Fits w 1 ∧ ReadExtEntryPre w (p3r_extDec a, i) s ∧
    MkRootSliceEnvPre w (a.fe, a.rootU1) s ∧
    (e.jExt = 1 → e.hasOld = 1 → BTreeQueryPre w (rootSliceEnv a.fe a.rootU1, e.oldId1) s)

private theorem realizesBounded_prepExtDelStep :
    RealizesBounded .exact prepExtDelStepProg encode encode
      PrepExtDelStepPre (fun _ _ => 0) := by
  realize [realizesBounded_p3r_readExt, realizesBounded_mkRootSliceEnvGen,
    realizesBounded_btreeDeleteGen]
  all_goals
    rcases d with ⟨a, i⟩
    obtain ⟨_, _, _, hdel⟩ := h
    first
    | assumption
    | (obtain ⟨hst, _, hres⟩ := p3r_readExt_sc a i s
       simp only [hst, hres, clientState_mkRootSliceEnvGenProg,
         clientResult_mkRootSliceEnvGenProg] at *
       first | assumption | exact hdel (by omega) (by omega))

/-- Non-exposed parameter-free (`¬ReadsWidth`) external-table root B+-tree deletion-prep program
(`cost ≤ 290 * extLen + 2`). -/
def pass3PrepRootExtGenProg (a : Pass3PrepRootExtArgs) : Memory.Prog Pass3PrepRootExtOut := do
  let c1Ext ← forRangeFoldProg prepExtCountStepProg a a.extLen 0
  let insCnt ← readRootHdrGenProg (a.fe, 2 * a.rootU1 + 1)
  let lim ← pure (2 * a.fe.tableCap1)
  let tot ← pure (insCnt + c1Ext)
  if lim < tot then
    pure ⟨c1Ext, 0⟩
  else do
    forRangeProg prepExtDelStepProg a a.extLen
    pure ⟨c1Ext, 1⟩

/-- Safety domain for `pass3PrepRootExtGenProg`, discharged by `pass3PrepRootExt_spec`. -/
def Pass3PrepRootExtPre (w : ℕ) (a : Pass3PrepRootExtArgs) (s : Memory.State) : Prop :=
  let fp := forRangeFoldProg prepExtCountStepProg a a.extLen 0
  let c1Ext := (Memory.spec 0).clientResult s fp
  let s₁ := (Memory.spec 0).clientState s fp
  let rp := readRootHdrGenProg (a.fe, 2 * a.rootU1 + 1)
  let insCnt := (Memory.spec 0).clientResult s₁ rp
  let s₂ := (Memory.spec 0).clientState s₁ rp
  Fits w 2 ∧ Fits w (2 * a.rootU1 + 1) ∧ Fits w (2 * a.fe.tableCap1) ∧
  forRangeFoldSafe prepExtCountStepProg PrepExtCountStepPre w a a.extLen 0 s ∧
  ReadRootHdrPre w (a.fe, 2 * a.rootU1 + 1) s₁ ∧
  Fits w (insCnt + c1Ext) ∧
  (¬ 2 * a.fe.tableCap1 < insCnt + c1Ext →
    forRangeSafe prepExtDelStepProg PrepExtDelStepPre w a a.extLen s₂)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3PrepRootExtGenProg`. -/
theorem realizesBounded_pass3PrepRootExt :
    RealizesBounded .exact pass3PrepRootExtGenProg encode encode
      Pass3PrepRootExtPre (fun _ _ => 0) := by
  have hCnt := realizesBounded_forRangeFoldProg realizesBounded_prepExtCountStep
    fun ⟨⟨a, i⟩, _⟩ s => by
      obtain ⟨_, hmc, _⟩ := p3r_readExt_sc a i s
      dsimp only [prepExtCountStepProg]
      rw [memoryCost_bind', hmc]
      omega
  have hDel := realizesBounded_forRangeProg realizesBounded_prepExtDelStep
    fun ⟨a, i⟩ s => by
      obtain ⟨_, hmc, _⟩ := p3r_readExt_sc a i s
      dsimp only [prepExtDelStepProg]
      rw [memoryCost_bind', hmc]
      omega
  realize [hCnt, realizesBounded_readRootHdrGen, hDel]
  all_goals
    obtain ⟨_, _, _, hcs, hrd, _, hds⟩ := h
    first | exact hcs | exact hrd | exact hds (by omega) | wram_omega

/-- Postcondition of `pass3PrepRootExt_spec` for root `u₁` and `extLen` external-table entries. -/
structure Pass3PrepRootExtPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ extLen : ℕ)
    (mapFn₀ : ℕ → Option ℕ) (s₀ : Memory.State)
    (out : Pass3PrepRootExtOut) (t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `pass3PrepRootExtFp h u₁`. -/
  modifies : ModifiesStore (pass3PrepRootExtFp h u₁)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- `out.c1Ext` counts all entries in `[0, extLen)` with `jExt = 1`. -/
  c1Ext_eq :
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    out.c1Ext = ((Finset.range extLen).filter fun i => (readExtEntry dec s₀.mem i).jExt = 1).card
  /-- When `2 * tableCap1 < insCnt + out.c1Ext`, `incMode = 0` and `t = s₀`; otherwise
  `incMode = 1` and root `u₁`'s B+-tree slice refines `clearedRootMap` at the same `insCnt`. -/
  mode_spec :
    let fe := (canonicalTreeLayout h w base).fe
    let insCnt := readRootInsCount fe s₀.mem u₁
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    if 2 * fe.tableCap1 < insCnt + out.c1Ext then out.incMode = 0 ∧ t = s₀
    else out.incMode = 1 ∧
      ValidRootSlice (canonicalSchedule h) insCnt
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (clearedRootMap dec s₀.mem mapFn₀ extLen)
  /-- Total level-1 forest potential is unchanged. -/
  forestPot_eq : rootForestPot (canonicalTreeLayout h w base).fe t.mem =
    rootForestPot (canonicalTreeLayout h w base).fe s₀.mem
  /-- Shared root-pool potential is unchanged for every count vector `cnts`. -/
  poolPot_eq : ∀ cnts,
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts s₀.mem

section PrepRootExt

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem p3r_extSlot_end {i extLen : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h)) (hi : i < extLen) :
    let P := canonicalSchedule h
    workRootOverflowSlotsOffOf P + (i + 1) * (4 * descFieldBits P) ≤ forestBitOffOf P :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hi.trans_le hext))) _).trans
    (canonical_extTab_end_le_forest h)

private theorem p3r_readExt_spec {w base u₁ extLen i : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hctx : CanonicalPreForestCtx h w)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h)) (hi : i < extLen) :
    let tl := canonicalTreeLayout h w base
    let arg : Pass3PrepRootExtArgs :=
      ⟨tl.fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, u₁, extLen⟩
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ReadExtEntryPre w (p3r_extDec arg, i) s ∧
    Memory.FramedTriple w s (p3r_readExtProg (arg, i)) 8 ∅ fun r t =>
      r = readExtEntry dec s.mem i ∧ t = s := by
  intro tl arg _
  have hend := p3r_extSlot_end h hext hi
  exact readExtEntry_spec (w := w) (totalBits := forestBitOffOf (canonicalSchedule h))
    (dec := p3r_extDec arg) rfl hctx.fb_pos hctx.fb_le_w hend
    (lt_of_le_of_lt hend hctx.fit_fbo) hfr_f

private theorem prepExtCountLoop_spec {w base u₁ extLen : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hctx : CanonicalPreForestCtx h w)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h)) (hext_fit : extLen < 2 ^ w) :
    let tl := canonicalTreeLayout h w base
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    let arg : Pass3PrepRootExtArgs :=
      ⟨tl.fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, u₁, extLen⟩
    forRangeFoldSafe prepExtCountStepProg PrepExtCountStepPre w arg extLen 0 s₀ ∧
    Memory.FramedTriple w s₀ (forRangeFoldProg prepExtCountStepProg arg extLen 0) (8 * extLen) ∅
      fun c t =>
        c = ((Finset.range extLen).filter fun i => (readExtEntry dec s₀.mem i).jExt = 1).card ∧
        t = s₀ := by
  intro tl dec arg
  refine forRangeFoldProg_framed
    (fun k acc t =>
      acc = ((Finset.range k).filter fun i => (readExtEntry dec s₀.mem i).jExt = 1).card ∧ t = s₀)
    ⟨by simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty], rfl⟩
    (fun i hi acc t ⟨hacc, ht⟩ _ => ?_) fun _ _ hx _ => hx
  rw [ht]
  obtain ⟨hrp, hrft⟩ := p3r_readExt_spec (u₁ := u₁) hctx hfr_f hext hi
  have hacc_le : acc ≤ i := hacc ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range i)
  refine ⟨⟨Nat.one_lt_two_pow hctx.w_pos.ne', show acc + 1 < 2 ^ w by omega, hrp⟩, ?_⟩
  dsimp only [prepExtCountStepProg, dec] at hacc ⊢
  refine hrft.call_eq (c₂ := 0) subset_rfl ?_
  by_cases hj : (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem i).jExt = 1
  · rw [ite_eq_left hj]
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hj,
      Finset.card_insert_of_notMem
        (fun hm => Nat.lt_irrefl i (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)), hacc]
  · rw [ite_eq_right hj]
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hj, hacc]

private abbrev p3r_sliceDisj (fe : RootForestEnv) (w u₁ : ℕ) (m₀ m : ℕ → ℕ) : Prop :=
  ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
    readBitsAt fe.streamBase off width w m = readBitsAt fe.streamBase off width w m₀

private abbrev p3r_delInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ : ℕ) (mapFn₀ : ℕ → Option ℕ) (s₀ : Memory.State)
    (k : ℕ) (t : Memory.State) : Prop :=
  let fe := (canonicalTreeLayout h w base).fe
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s₀.mem u₁)
    (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
    (clearedRootMap (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem mapFn₀ k) ∧
  p3r_sliceDisj fe w u₁ s₀.mem t.mem

private theorem prepExtDelStep_spec {w base u₁ extLen i : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {mapFn₀ : ℕ → Option ℕ} {s₀ t : Memory.State}
    (hctx : CanonicalPreForestCtx h w)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (hv₀ : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s₀)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h)) (hi : i < extLen)
    (hins : readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ ≤
      2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hid : let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem i
      e.jExt = 1 → e.hasOld = 1 → e.oldId1 < 2 ^ (canonicalSchedule h).idBits 1)
    (hinv : p3r_delInv h w base u₁ mapFn₀ s₀ i t) :
    let tl := canonicalTreeLayout h w base
    let arg : Pass3PrepRootExtArgs :=
      ⟨tl.fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, u₁, extLen⟩
    PrepExtDelStepPre w (arg, i) t ∧
    Memory.FramedTriple w t (prepExtDelStepProg (arg, i)) 282 (p3r_reg h w base)
      fun _ t' => p3r_delInv h w base u₁ mapFn₀ s₀ (i + 1) t' := by
  intro tl arg
  obtain ⟨hfr_t, hwf_t, hsl, hdis_t⟩ := hinv
  let fe := tl.fe
  let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem i
  have hv := hv₀.of_frontier hfr_t.ge
  obtain ⟨hrp, hrft⟩ := p3r_readExt_spec (u₁ := u₁) hctx (hfr_f.trans_eq hfr_t.symm) hext hi
  have hfbo_sl : forestBitOffOf (canonicalSchedule h) ≤ rootSliceOff fe u₁ :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have he : readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) t.mem i = e :=
    SubtreePrePass.readExtEntry_congr fun o wd _ hhi =>
      hdis_t o wd (.inl (hhi.trans (le_trans (p3r_extSlot_end h hext hi) hfbo_sl)))
  have hbrep := validRootSlice_toBTreeSliceRep (h := h) (fe := fe) u₁ rfl hins hsl
  refine ⟨⟨Nat.one_lt_two_pow hctx.w_pos.ne', hrp, ⟨layoutTotalBits h, V, hv, hu⟩,
    fun hj ho => ⟨layoutTotalBits h, fe.nSlice, _, hv.slice hu, hbrep,
      lt_of_eq_of_lt (congrArg ExtEntry.oldId1 he)
        (hid ((congrArg ExtEntry.jExt he).symm.trans hj)
          ((congrArg ExtEntry.hasOld he).symm.trans ho))⟩⟩, ?_⟩
  have hskip (hne : ¬ (e.jExt = 1 ∧ e.hasOld = 1)) :
      p3r_delInv h w base u₁ mapFn₀ s₀ (i + 1) t := by
    refine ⟨hfr_t, hwf_t, ?_, hdis_t⟩
    dsimp only [clearedRootMap]
    rwa [ite_eq_right hne]
  dsimp only [prepExtDelStepProg, arg]
  refine hrft.call_eq (c₂ := 274) (Set.empty_subset _) ?_
  rw [he]
  by_cases hj : e.jExt = 1
  · rw [ite_eq_left hj]
    by_cases ho : e.hasOld = 1
    · rw [ite_eq_left ho, mkRootSliceEnvGenProg_eq, pure_bind]
      have hq : e.oldId1 < 2 ^ (rootSliceEnv fe u₁).fpBits := hid hj ho
      refine (btreeDeleteGenProg_framedTriple (hv.slice hu) hwf_t hbrep hq).mono le_rfl
        fun _ t' ⟨hwf', hfr', hsl', _, hdis', _⟩ =>
          ⟨hfr'.trans hfr_t, hwf', ?_, fun o wd hd => (hdis' o wd hd).trans (hdis_t o wd hd)⟩
      dsimp only [clearedRootMap]
      rw [ite_eq_left ⟨hj, ho⟩]
      exact validRootSlice_delete_spec (fe := fe) (u₁ := u₁) rfl hins hsl hq hsl'
    · rw [ite_eq_right ho]
      exact Memory.FramedTriple.pure (hskip fun hx => ho hx.2)
  · rw [ite_eq_right hj]
    exact Memory.FramedTriple.pure (hskip fun hx => hj hx.1)

private theorem p3r_prepExt_sum_fit {w base extLen insCnt : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hctx : CanonicalPreForestCtx h w)
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s₀)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hins : insCnt ≤ 2 * (canonicalTreeLayout h w base).fe.tableCap1) :
    2 * (canonicalTreeLayout h w base).fe.tableCap1 < 2 ^ w ∧ insCnt + extLen < 2 ^ w := by
  let fe := (canonicalTreeLayout h w base).fe
  have hfp2 : 4 < fe.fpBits + 2 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Nat.mul_le_mul_left 2 hv.tMin_ge).trans_lt hv.two_tMin_lt_pow)
  have h2tc : 2 * fe.tableCap1 ≤ fe.numRoots * fe.tableCap1 * fe.fpBits :=
    (Nat.mul_comm 2 _).le.trans
      (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hv.numRoots_pos) (by omega))
  have hwm : workMaxSubtreeItems (canonicalSchedule h) ≤ fe.forestBitOff :=
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 4) hctx.fb_pos)).trans
      (Nat.le_add_left _ _)).trans (canonical_extTab_end_le_forest h)
  have hsub := (rootForest_subterms_lt_pow hv).1
  have hw_eq : fe.w = w := rfl
  dsimp only [fe] at h2tc hwm hw_eq
  rw [hw_eq] at hsub
  exact ⟨by omega, by omega⟩

/-- Paired safety and `Memory.FramedTriple` specification (`cost ≤ 290 * extLen + 2`) for
`pass3PrepRootExtGenProg`, using `insCnt := readRootInsCount fe s₀.mem u₁` and
`dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0`. Entries with `hasOld = 0` or `hasOld ≥ 2` are
skipped during deletion while still counted in `c1Ext` when `jExt = 1`. -/
theorem pass3PrepRootExt_spec {w base u₁ extLen : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {mapFn₀ : ℕ → Option ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier) (hwf : Memory.WellFormed w s₀)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hext : extLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hins : readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ ≤
      2 * (canonicalTreeLayout h w base).fe.tableCap1)
    (hsl : ValidRootSlice (canonicalSchedule h)
      (readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁)
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice s₀.mem) mapFn₀)
    (hid : ∀ i < extLen,
      let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem i
      e.jExt = 1 → e.hasOld = 1 → e.oldId1 < 2 ^ (canonicalSchedule h).idBits 1) :
    let tl := canonicalTreeLayout h w base
    let fe := tl.fe
    let arg : Pass3PrepRootExtArgs :=
      ⟨fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, u₁, extLen⟩
    Pass3PrepRootExtPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3PrepRootExtGenProg arg) (290 * extLen + 2)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun out t => Pass3PrepRootExtPost h w base u₁ extLen mapFn₀ s₀ out t := by
  intro tl fe arg
  let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
  let insCnt := readRootInsCount fe s₀.mem u₁
  let c1 := ((Finset.range extLen).filter fun i => (readExtEntry dec s₀.mem i).jExt = 1).card
  have hctx := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr
  have hv₀ := canonical_rootForestEnvValid (base := base) h hU hV hfr
  obtain ⟨_, h2nr, _⟩ := rootForest_subterms_lt_pow hv₀
  have h2nr' : 2 * (canonicalTreeLayout h w base).fe.numRoots < 2 ^ w := h2nr
  have h2u1 : 2 * u₁ + 1 < 2 * (canonicalTreeLayout h w base).fe.numRoots := by omega
  obtain ⟨h2tc_w, hsum_w⟩ := p3r_prepExt_sum_fit hctx hv₀ hext hins
  have hc1_le : c1 ≤ extLen := (Finset.card_filter_le _ _).trans_eq (Finset.card_range extLen)
  obtain ⟨hc_s, hc_raw⟩ :=
    prepExtCountLoop_spec (u₁ := u₁) hctx hfr_f hext ((Nat.le_add_left _ _).trans_lt hsum_w)
  obtain ⟨rc, s₁, hc_res, hc_st, hc_ft, _, hrc_eq, hs₁⟩ := hc_raw.exists_eq
  obtain ⟨ri, s₂, hr_res, hr_st, hr_ft, _, hri_eq, hs₂⟩ :=
    (readRootHdr_framedTriple hv₀ h2u1).exists_eq
  have hrc' : rc = c1 := hrc_eq
  have hri : ri = insCnt := hri_eq
  obtain ⟨hd_s, hd_raw⟩ := forRangeProg_framed
    (body := prepExtDelStepProg) (bodySafe := PrepExtDelStepPre) (env := arg) (n := extLen)
    (p3r_delInv h w base u₁ mapFn₀ s₀) ⟨rfl, hwf, hsl, fun _ _ _ => rfl⟩
    (fun i hi t hinv _ => prepExtDelStep_spec hctx hfr_f hv₀ hu hext hi hins (hid i hi) hinv)
    fun _ hx _ => hx
  refine ⟨?_, ?_⟩
  · dsimp only [Pass3PrepRootExtPre, arg, fe, tl]
    rw [hc_st, hs₁, hc_res, hrc', hr_st, hs₂, hr_res, hri]
    exact ⟨show 2 < 2 ^ w by omega, h2u1.trans h2nr', h2tc_w, hc_s,
      ⟨layoutTotalBits h, V, hv₀, h2u1⟩,
      (Nat.add_le_add_left hc1_le _).trans_lt hsum_w, fun _ => hd_s⟩
  · dsimp only [pass3PrepRootExtGenProg, arg]
    refine (hc_ft.call_eq (c₂ := 2 + 282 * extLen) (Set.empty_subset _) ?_).mono
      (by omega) fun _ _ hx => hx
    rw [hrc', hs₁]
    refine hr_ft.call_eq (c₂ := 282 * extLen) (Set.empty_subset _) ?_
    rw [hri, hs₂, pure_bind, pure_bind]
    by_cases hgt : 2 * fe.tableCap1 < insCnt + c1
    · rw [ite_eq_left hgt]
      refine Memory.FramedTriple.pure ⟨rfl, hwf, ModifiesStore.refl _ _, rfl, ?_, rfl, fun _ => rfl⟩
      dsimp only
      exact Eq.mpr (ite_eq_left hgt) ⟨rfl, rfl⟩
    · rw [ite_eq_right hgt]
      refine hd_raw.call (c₂ := 0) subset_rfl fun _ t ⟨hfr_t, hwf_t, hsl_t, hdis_t⟩ hmod => ?_
      obtain ⟨_, _, h23, h34, _⟩ := rootOff_le fe
      have hge o wd (hlo : rootPoolOff fe ≤ o) :=
        hdis_t o wd (.inr (((rootSlice_end_le_key hu).trans (h23.trans h34)).trans hlo))
      obtain ⟨hbo, hbl⟩ := p3r_rootBTree_span_eq (w := w) (base := base) h u₁
      refine Memory.FramedTriple.pure ⟨hfr_t, hwf_t,
        coreModifies_of_stream_bits h (pass3PrepRootExtFp h u₁) hmod hfr fun o _ hcb => ?_,
        rfl, ?_, rootForestPot_eq_of_hdr_dir
          (fun o _ hhi => hdis_t o fe.ptrBits (.inl (hhi.trans (Nat.le_add_right _ _))))
          (fun o hlo _ => hge o fe.ptrBits hlo),
        (rootPool_frame_of_ge (V := 0) (fe := fe) hge).2⟩
      · have hs := p3r_span_cb h hcb (rootSpanWith h .seeds u₁ .btree)
          (rootSpanWith_fit h (.inl rfl) hu .btree) fun _ hx => ⟨rfl, hx⟩
        rw [hbo, hbl] at hs
        exact hdis_t o 1 hs
      · dsimp only
        exact Eq.mpr (ite_eq_right hgt) ⟨rfl, hsl_t⟩

end PrepRootExt

/-! ## Section 4: Level-1 Root Finalization (`pass3FinalizeRootLvl1GenProg`) -/

private theorem rootPoolRep_rebound {V V' : ℕ} {e : RootPoolEnv} {cnts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e cnts vals mem)
    (hbd : ∀ u < e.numRoots, ∀ i < cnts u, vals u i < V') :
    RootPoolRep V' e cnts vals mem :=
  { hrep with root_bounds := fun u hu =>
      let ⟨h1, h2, h3, _⟩ := hrep.root_bounds u hu
      ⟨h1, h2, h3, hbd u hu⟩ }

/-- `17`-word argument record `(fe, rootU1, newCount, opMode)` for
`pass3FinalizeRootLvl1GenProg`. -/
structure Pass3FinalizeRootArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Target level-1 root index `u₁ < fe.numRoots`. -/
  rootU1 : ℕ
  /-- Final active dense-slot count `c1`. -/
  newCount : ℕ
  /-- Operation mode: `2` pops one trailing pool slot; every `opMode ≠ 2` (including `0`, `1`, `3`,
  and `opMode ≥ 4`) performs no pop. -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `Pass3FinalizeRootArgs`. -/
word_enc_structure encPass3FinalizeRootArgs : Pass3FinalizeRootArgs where
  fe : encRootForestEnv, rootU1 : wordWords, newCount : wordWords, opMode : wordWords

instance : WordEncoding Pass3FinalizeRootArgs := ⟨17, encPass3FinalizeRootArgs⟩

/-- `CoreRegion` write footprint of `pass3FinalizeRootLvl1GenProg` on root `u₁`: root `u₁`'s
header and B+-tree slice, plus `.rootPoolDir` and `rootPoolValSpan h` when `opMode = 2`. -/
@[expose] def pass3FinalizeRootFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ opMode : ℕ) :
    StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    ((rootSpanWith h .seeds u₁ .hdr).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ .hdr).bits) ∨
    ((rootSpanWith h .seeds u₁ .btree).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ .btree).bits) ∨
    (opMode = 2 ∧ (rg = .rootPoolDir ∨
      ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits))), ∅⟩

/-- Non-exposed parameter-free (`¬ReadsWidth`) level-1 root finalization program: rebuilds root
`a.rootU1`'s B+-tree slice and sets `count = insCount = a.newCount`, then pops one trailing slot
from `rootPoolEnv a.fe` when `a.opMode = 2` (every `a.opMode ≠ 2`, including `a.opMode ≥ 4`, is a
no-pop). -/
def pass3FinalizeRootLvl1GenProg (a : Pass3FinalizeRootArgs) : Memory.Prog Unit := do
  rootRebuildSliceGenProg ⟨a.fe, a.rootU1, a.newCount⟩
  if a.opMode = 2 then do
    let pe ← mkRootPoolEnvGenProg a.fe
    let _ ← poolPopBackGenProg (pe, (a.rootU1, a.newCount + 1))
    pure ()
  else pure ()

/-- Safety domain for `pass3FinalizeRootLvl1GenProg`, discharged by
`pass3FinalizeRootLvl1_spec`. -/
def Pass3FinalizeRootPre (w : ℕ) (a : Pass3FinalizeRootArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (rootRebuildSliceGenProg ⟨a.fe, a.rootU1, a.newCount⟩)
  Fits w 2 ∧ RootRebuildSlicePre w ⟨a.fe, a.rootU1, a.newCount⟩ s ∧
  (a.opMode = 2 →
    Fits w (a.newCount + 1) ∧ MkRootPoolEnvPre w a.fe s₁ ∧
    PoolPopBackPre w (rootPoolEnv a.fe, (a.rootU1, a.newCount + 1)) s₁)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3FinalizeRootLvl1GenProg`. -/
theorem realizesBounded_pass3FinalizeRootLvl1 :
    RealizesBounded .exact pass3FinalizeRootLvl1GenProg encode encode
      Pass3FinalizeRootPre (fun _ _ => 0) := by
  realize [realizesBounded_rootRebuildSliceGen, realizesBounded_mkRootPoolEnvGen,
    realizesBounded_poolPopBackGen]
  all_goals
    obtain ⟨_, hrb, hpop⟩ := h
    first
    | exact hrb
    | wram_omega
    | (obtain ⟨_, hmk, hpp⟩ := hpop (by omega)
       try rw [clientState_mkRootPoolEnvGenProg]
       try rw [clientResult_mkRootPoolEnvGenProg]
       first | exact hmk | exact hpp)

/-- Postcondition of `pass3FinalizeRootLvl1_spec` for root `u₁` with final count `c1`. -/
structure Pass3FinalizeRootPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ c1 opMode : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `pass3FinalizeRootFp h u₁ opMode`. -/
  modifies : ModifiesStore (pass3FinalizeRootFp h u₁ opMode)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Final count fits inside `tableCap 1`. -/
  count_le : c1 ≤ (canonicalSchedule h).tableCap 1
  /-- Root `u₁`'s stored count equals `c1`. -/
  count_eq : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = c1
  /-- Root `u₁`'s stored lazy insertion counter equals `c1`. -/
  insCount_eq : readRootInsCount (canonicalTreeLayout h w base).fe t.mem u₁ = c1
  /-- Every other root's stored count is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Every other root's stored lazy insertion counter is unchanged. -/
  insCount_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  /-- Active dense keys and quotients on `[0, c1)` are unchanged from `s₀.mem`. -/
  key_quot_eq : ∀ i < c1,
    readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ i ∧
    readRootQuot (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootQuot (canonicalTreeLayout h w base).fe s₀.mem u₁ i
  /-- Narrowed `RootPoolRep V` over `Function.update cnts u₁ c1` preserving `vals` (including all
  sibling roots and overflow buckets `[fe.numRoots, 2 * fe.numRoots)`). -/
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
    (Function.update cnts u₁ c1) vals t.mem
  /-- Root `u₁`'s rebuilt B+-tree slice refines `rootMapPrefix` at `insCount = c1`. -/
  slice_valid :
    let fe := (canonicalTreeLayout h w base).fe
    ValidRootSlice (canonicalSchedule h) c1
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem) (rootMapPrefix fe t.mem u₁ c1)
  /-- Existence of an abstract `StorageTable` matching `rootNodeRep_core_iff`'s query equation. -/
  exists_tbl :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    ∃ tbl : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound,
      ∀ k : Fin (2 ^ P.idBits 1),
        (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
          (rootMapPrefix fe t.mem u₁ c1 k.val).map fun idx =>
            (readRootQuot fe t.mem u₁ idx, vals u₁ idx)
  /-- Amortized `rootPoolPot` bound over arbitrary `cnts`. -/
  pool_amort :
    let fe := (canonicalTreeLayout h w base).fe
    let pe := rootPoolEnv fe
    memoryCost (pass3FinalizeRootLvl1GenProg ⟨fe, u₁, c1, opMode⟩) s₀ +
        100 * rootPoolPot pe (Function.update cnts u₁ c1) t.mem ≤
      100 * rootPoolPot pe cnts s₀.mem + 2362 * c1 + (if opMode = 2 then 216 else 16)
  /-- Guarded amortized `rootForestPot` bound retaining `+ 2500 * readRootInsCount fe s₀.mem u₁`
  on the left-hand side when `cnts` matches `rootCountsOf fe s₀.mem` on all `2 * fe.numRoots`
  buckets. -/
  forest_amort :
    let fe := (canonicalTreeLayout h w base).fe
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s₀.mem u) →
    memoryCost (pass3FinalizeRootLvl1GenProg ⟨fe, u₁, c1, opMode⟩) s₀ +
        rootForestPot fe t.mem + 2500 * readRootInsCount fe s₀.mem u₁ ≤
      rootForestPot fe s₀.mem + 4862 * c1 + (if opMode = 2 then 216 else 16)

section Finalize

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem p3r_exists_root_tbl {w base u₁ c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hc_tc : c1 ≤ (canonicalSchedule h).tableCap 1)
    (hq : ∀ i < c1,
      readRootQuot (canonicalTreeLayout h w base).fe mem u₁ i < (canonicalSchedule h).quotUniv 1)
    (hinj : ∀ i < c1, ∀ j < c1,
      readRootKey (canonicalTreeLayout h w base).fe mem u₁ i =
        readRootKey (canonicalTreeLayout h w base).fe mem u₁ j → i = j)
    (hv_u : ∀ i < c1, vals u₁ i < V) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    ∃ tbl : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound,
      ∀ k : Fin (2 ^ P.idBits 1),
        (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
          (rootMapPrefix fe mem u₁ c1 k.val).map fun idx =>
            (readRootQuot fe mem u₁ idx, vals u₁ idx) := by
  intro P fe
  let slFn (i : Fin (P.tableCap 1)) : Option (Fin (2 ^ P.idBits 1)) :=
    if i.val < c1 then some ⟨readRootKey fe mem u₁ i.val, readBitsAt_lt _ _ _ _ _⟩ else none
  have hsl_some : ∀ {i k}, slFn i = some k → i.val < c1 ∧ readRootKey fe mem u₁ i.val = k.val := by
    intro i k hs
    dsimp only [slFn] at hs
    by_cases hi : i.val < c1
    · rw [ite_eq_left hi] at hs
      exact ⟨hi, congrArg Fin.val (Option.some.inj hs)⟩
    · rw [ite_eq_right hi] at hs
      cases hs
  let tm : StorageTableMeta (P.idBits 1) (P.tableCap 1) :=
    ⟨slFn, fun _ _ _ hi hj =>
      let ⟨h1, e1⟩ := hsl_some hi
      let ⟨h2, e2⟩ := hsl_some hj
      Fin.ext (hinj _ h1 _ h2 (e1.trans e2.symm))⟩
  let pay : Fin (P.tableCap 1) → Fin (P.quotUniv 1) × Fin P.valBound := fun i =>
    if hi : i.val < c1 then
      (⟨readRootQuot fe mem u₁ i.val, hq i.val hi⟩,
        ⟨vals u₁ i.val, (hv_u i.val hi).trans_eq (canonicalSchedule_valBound h).symm⟩)
    else (⟨0, P.quotUniv_pos 1⟩, ⟨0, P.val_pos⟩)
  refine ⟨⟨tm, pay⟩, fun k => ?_⟩
  rw [StorageTable.query_eq_map_payload]
  rcases hloc : tm.locateSlot k with _ | i
  · rcases hm : rootMapPrefix fe mem u₁ c1 k.val with _ | idx
    · rfl
    · obtain ⟨hidx, hkeq⟩ := of_rootMapPrefix_eq_some hm
      have hs := (tm.locateSlot_eq_some_iff k ⟨idx, hidx.trans_le hc_tc⟩).mpr (by
        dsimp only [tm, slFn]
        rw [ite_eq_left hidx]
        exact congrArg some (Fin.ext hkeq))
      rw [hloc] at hs
      cases hs
  · obtain ⟨hi, hkeq⟩ := hsl_some ((tm.locateSlot_eq_some_iff k i).mp hloc)
    rw [(rootMapPrefix_eq_some_iff hinj).mpr ⟨hi, hkeq⟩]
    simp only [Option.map_some, pay, dite_eq_left hi]

private structure FinMidState (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u₁ c1 opMode : ℕ) (cnts' : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (s₀ t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : ModifiesStore (pass3FinalizeRootFp h u₁ opMode)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  cnt_u : readRootCount (canonicalTreeLayout h w base).fe t.mem u₁ = c1
  ins_u : readRootInsCount (canonicalTreeLayout h w base).fe t.mem u₁ = c1
  hdr_oth : ∀ u < (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootCount (canonicalTreeLayout h w base).fe s₀.mem u ∧
    readRootInsCount (canonicalTreeLayout h w base).fe t.mem u =
      readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u
  kq : ∀ i < c1,
    readRootKey (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ i ∧
    readRootQuot (canonicalTreeLayout h w base).fe t.mem u₁ i =
      readRootQuot (canonicalTreeLayout h w base).fe s₀.mem u₁ i
  pool : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' vals t.mem
  sl : ValidRootSlice (canonicalSchedule h) c1
    (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
      (canonicalTreeLayout h w base).fe.nSlice t.mem)
    (rootMapPrefix (canonicalTreeLayout h w base).fe t.mem u₁ c1)

private theorem p3r_rebuild_mid {w base u₁ c1 opMode : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ s₁ : Memory.State}
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem)
    (hm₁ : Memory.Modifies (p3r_reg h w base) s₀ s₁)
    (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hcnt₁ : readRootCount (canonicalTreeLayout h w base).fe s₁.mem u₁ = c1)
    (hins₁ : readRootInsCount (canonicalTreeLayout h w base).fe s₁.mem u₁ = c1)
    (hsl₁ : ValidRootSlice (canonicalSchedule h) c1
      (extractBTreeSlice (rootSliceEnv (canonicalTreeLayout h w base).fe u₁)
        (canonicalTreeLayout h w base).fe.nSlice s₁.mem)
      (rootMapPrefix (canonicalTreeLayout h w base).fe s₁.mem u₁ c1))
    (hdis₁ : let fe := (canonicalTreeLayout h w base).fe
      ∀ off width,
        (off + width ≤ fe.forestBitOff + u₁ * (2 * fe.ptrBits) ∨
          fe.forestBitOff + u₁ * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ off) →
        (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
        readBitsAt fe.streamBase off width w s₁.mem =
          readBitsAt fe.streamBase off width w s₀.mem) :
    FinMidState h w base u₁ c1 opMode cnts vals s₀ s₁ ∧
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts s₁.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts s₀.mem := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨_, h12, h23, h34, _⟩ := rootOff_le fe
  have hge_key : ∀ o wd, rootKeyArrOff fe ≤ o →
      readBitsAt fe.streamBase o wd w s₁.mem = readBitsAt fe.streamBase o wd w s₀.mem :=
    fun o wd ho => hdis₁ o wd (.inr (((p3r_rootHdr_end_le_slices hu).trans h12).trans ho))
      (.inr ((rootSlice_end_le_key hu).trans ho))
  obtain ⟨hpf_rep, hpf_pot⟩ := rootPool_frame_of_ge (V := 2 ^ fe.valBits) (fe := fe)
    fun o wd ho => hge_key o wd ((h23.trans h34).trans ho)
  obtain ⟨hbo, hbl⟩ := p3r_rootBTree_span_eq (w := w) (base := base) h u₁
  have hcm₁ : ModifiesStore (pass3FinalizeRootFp h u₁ opMode)
      (coreView h w base s₀.mem) (coreView h w base s₁.mem) :=
    coreModifies_of_stream_bits h (pass3FinalizeRootFp h u₁ opMode) hm₁ hfr fun o _ hcb => by
      have hh := p3r_span_cb h hcb (rootSpanWith h .seeds u₁ .hdr)
        (rootSpanWith_fit h (.inl rfl) hu .hdr) fun _ hx => .inl ⟨rfl, hx⟩
      have hb := p3r_span_cb h hcb (rootSpanWith h .seeds u₁ .btree)
        (rootSpanWith_fit h (.inl rfl) hu .btree) fun _ hx => .inr (.inl ⟨rfl, hx⟩)
      rw [hbo, hbl] at hb
      exact hdis₁ o 1 hh hb
  refine ⟨⟨hfr₁, hwf₁, hcm₁, hcnt₁, hins₁, fun u hu' hne => ?_,
    fun _ _ => ⟨hge_key _ _ (Nat.le_add_right _ _), hge_key _ _ (h23.trans (Nat.le_add_right _ _))⟩,
    hpf_rep cnts vals hrep, hsl₁⟩, hpf_pot cnts⟩
  obtain ⟨hm0, hm1⟩ := rootHdr_mul u fe.ptrBits
  have htr := Cslib.Tactic.StrideOmega.mul_trichotomy u u₁ (2 * fe.ptrBits)
  have hsl_le : fe.forestBitOff + u * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ rootSliceOff fe u₁ :=
    (p3r_rootHdr_end_le_slices hu').trans (Nat.le_add_right _ _)
  have hdis' (o wd : ℕ)
      (h1 : o + wd ≤ fe.forestBitOff + u₁ * (2 * fe.ptrBits) ∨
        fe.forestBitOff + u₁ * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤ o)
      (h2 : o + wd ≤ rootSliceOff fe u₁) := hdis₁ o wd h1 (.inl h2)
  exact ⟨hdis' (fe.forestBitOff + (2 * u) * fe.ptrBits) fe.ptrBits (by omega) (by omega),
    hdis' (fe.forestBitOff + (2 * u + 1) * fe.ptrBits) fe.ptrBits (by omega) (by omega)⟩

private theorem p3r_finalize_post {w base u₁ c1 opMode : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ t : Memory.State}
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hc_tc : c1 ≤ (canonicalSchedule h).tableCap 1)
    (hq₀ : ∀ i < c1,
      readRootQuot (canonicalTreeLayout h w base).fe s₀.mem u₁ i < (canonicalSchedule h).quotUniv 1)
    (hinj₀ : ∀ i < c1, ∀ j < c1,
      readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ i =
        readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ j → i = j)
    (hv_u : ∀ i < c1, vals u₁ i < V)
    (hv_oth : ∀ u < 2 * (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
      ∀ i < cnts u, vals u i < V)
    (m : FinMidState h w base u₁ c1 opMode (Function.update cnts u₁ c1) vals s₀ t)
    (hpa : let fe := (canonicalTreeLayout h w base).fe
      let pe := rootPoolEnv fe
      memoryCost (pass3FinalizeRootLvl1GenProg ⟨fe, u₁, c1, opMode⟩) s₀ +
          100 * rootPoolPot pe (Function.update cnts u₁ c1) t.mem ≤
        100 * rootPoolPot pe cnts s₀.mem + 2362 * c1 + (if opMode = 2 then 216 else 16)) :
    Pass3FinalizeRootPost h w base u₁ c1 opMode cnts vals s₀ t := by
  let fe := (canonicalTreeLayout h w base).fe
  let pe := rootPoolEnv fe
  refine ⟨m.fr, m.wf, m.mod, hc_tc, m.cnt_u, m.ins_u,
    fun u hu' hne => (m.hdr_oth u hu' hne).1, fun u hu' hne => (m.hdr_oth u hu' hne).2, m.kq,
    rootPoolRep_rebound m.pool (fun u hu2 i hi => ?_), m.sl,
    p3r_exists_root_tbl hc_tc (fun i hi => (m.kq i hi).2.symm ▸ hq₀ i hi)
      (fun i hi j hj heq => hinj₀ i hi j hj ((m.kq i hi).1.symm.trans (heq.trans (m.kq j hj).1)))
      hv_u,
    hpa, fun hc0 => ?_⟩
  · rcases eq_or_ne u u₁ with rfl | hne
    · rw [Function.update_self] at hi
      exact hv_u i hi
    · rw [Function.update_of_ne hne] at hi
      exact hv_oth u hu2 hne i hi
  · have hp0 := p3r_rootPoolPot_cnts (e := pe) (m := s₀.mem) hc0
    have hp1 := p3r_rootPoolPot_cnts (e := pe) (m := t.mem)
      (p3r_rootCountsOf_update hu hc0 m.cnt_u fun u hu' hne => (m.hdr_oth u hu' hne).1)
    have hsum := sum_insCount_update hu fun u hu' hne => (m.hdr_oth u hu' hne).2
    rw [m.ins_u] at hsum
    dsimp only [rootForestPot, fe, pe] at hp0 hp1 hsum hpa ⊢
    rw [← hp0, ← hp1]
    omega

private theorem p3r_pop_mid {w base u₁ c1 opMode : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ s₁ : Memory.State}
    (hv₁ : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s₁)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hc_tc : c1 ≤ (canonicalTreeLayout h w base).fe.tableCap1)
    (hop : opMode = 2) (hcnt : c1 + 1 = cnts u₁)
    (m₁ : FinMidState h w base u₁ c1 opMode cnts vals s₀ s₁) :
    let fe := (canonicalTreeLayout h w base).fe
    let pe := rootPoolEnv fe
    Memory.FramedTriple w s₁ (poolPopBackGenProg (pe, (u₁, c1 + 1)) >>= fun _ => pure ())
      (36 * fe.slabSize + 8) (p3r_reg h w base) fun _ s₂ =>
        FinMidState h w base u₁ c1 opMode (Function.update cnts u₁ c1) vals s₀ s₂ ∧
        memoryCost (poolPopBackGenProg (pe, (u₁, c1 + 1))) s₁ +
            46 * rootPoolPot pe (Function.update cnts u₁ c1) s₂.mem ≤
          46 * rootPoolPot pe cnts s₁.mem + 92 := by
  intro fe pe
  let hpv₁ : RootPoolEnvValid w (layoutTotalBits h) (2 ^ fe.valBits) pe :=
    { hv₁.pool with hV_vb := le_rfl }
  obtain ⟨_, s₂, _, _, hpop_ft, hm₂, _, hfr₂, hwf₂, hpot₂, hpool₂, hdis₂⟩ :=
    (poolPopBack_framedTriple hpv₁ m₁.wf hv₁.frontier_le (rootPoolPtrBounds_of_valid hv₁)
      m₁.pool (lt_rootPoolEnv_numRoots hu) hcnt (Nat.succ_pos c1)).exists_eq
  rw [Nat.add_sub_cancel] at hpot₂ hpool₂
  obtain ⟨_, hhdr₂, hsl₂, hkq₂⟩ :=
    pool_write_frame (fe := fe) rfl fun o wd _ hhi => hdis₂ o wd (.inl hhi)
  have hcm₂ := p3r_rootPool_mod h (pass3FinalizeRootFp h u₁ opMode) hm₂
    (hfr.trans_eq m₁.fr.symm) hv₁.slabSize_ge
    (fun _ => .inr (.inr ⟨hop, .inl rfl⟩)) (fun _ hx => .inr (.inr ⟨hop, .inr ⟨rfl, hx⟩⟩)) hdis₂
  refine hpop_ft.call_eq (c₂ := 0) subset_rfl (Memory.FramedTriple.pure
    ⟨⟨hfr₂.trans m₁.fr, hwf₂, m₁.mod.trans hcm₂,
      (hhdr₂ u₁ hu).1.trans m₁.cnt_u, (hhdr₂ u₁ hu).2.trans m₁.ins_u,
      fun u hu' hne => ⟨(hhdr₂ u hu').1.trans (m₁.hdr_oth u hu' hne).1,
        (hhdr₂ u hu').2.trans (m₁.hdr_oth u hu' hne).2⟩,
      fun i hi => ⟨(hkq₂ u₁ hu i (hi.trans_le hc_tc)).1.trans (m₁.kq i hi).1,
        (hkq₂ u₁ hu i (hi.trans_le hc_tc)).2.trans (m₁.kq i hi).2⟩,
      hpool₂, ?_⟩, hpot₂⟩)
  rw [hsl₂ u₁ hu, rootMapPrefix_congr fun i hi => (hkq₂ u₁ hu i (hi.trans_le hc_tc)).1]
  exact m₁.sl

/-- Paired safety and `Memory.FramedTriple` specification for `pass3FinalizeRootLvl1GenProg`
(`cost ≤ 2362 * c1 + 16 + (if opMode = 2 then 36 * slabSize + 8 else 0)`). Pops one trailing slot
when `opMode = 2`; every `opMode ≠ 2` (including `0`, `1`, `3`, and `opMode ≥ 4`) is a no-pop. -/
theorem pass3FinalizeRootLvl1_spec {w base u₁ c1 opMode : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier) (hwf : Memory.WellFormed w s₀)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s₀.mem)
    (hcnt_eq : cnts u₁ = c1 + if opMode = 2 then 1 else 0)
    (hq : ∀ i < c1,
      readRootQuot (canonicalTreeLayout h w base).fe s₀.mem u₁ i < (canonicalSchedule h).quotUniv 1)
    (hinj : ∀ i < c1, ∀ j < c1,
      readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ i =
        readRootKey (canonicalTreeLayout h w base).fe s₀.mem u₁ j → i = j)
    (hv_u : ∀ i < c1, vals u₁ i < V)
    (hv_oth : ∀ u < 2 * (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
      ∀ i < cnts u, vals u i < V) :
    let fe := (canonicalTreeLayout h w base).fe
    let arg : Pass3FinalizeRootArgs := ⟨fe, u₁, c1, opMode⟩
    Pass3FinalizeRootPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3FinalizeRootLvl1GenProg arg)
      (2362 * c1 + 16 + if opMode = 2 then 36 * fe.slabSize + 8 else 0)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => Pass3FinalizeRootPost h w base u₁ c1 opMode cnts vals s₀ t := by
  intro fe arg
  have hv₀ := canonical_rootForestEnvValid (base := base) h hU hV hfr
  have hu2 : u₁ < 2 * fe.numRoots := lt_rootPoolEnv_numRoots hu
  have hcnt_tc : cnts u₁ ≤ fe.tableCap1 := (hrep.root_bounds u₁ hu2).1
  have hc_tc : c1 ≤ fe.tableCap1 := by omega
  obtain ⟨_, h2nr, _, _, _, _, _, _, _, _, htc1_w, _⟩ := rootForest_subterms_lt_pow hv₀
  have h2nr' : 2 * fe.numRoots < 2 ^ w := h2nr
  have htc1' : fe.tableCap1 + 1 < 2 ^ w := htc1_w
  obtain ⟨hrb_p, hrb_raw⟩ := rootRebuildSlice_spec hv₀ hwf rfl hu hc_tc hinj
  obtain ⟨_, hmc_rb, _, _⟩ := framedTriple_iff_realization.mp hrb_raw
  obtain ⟨_, s₁, _, hst₁, hrb_ft, hm₁, hfr₁, hwf₁, hcnt₁, hins₁, hsl₁, hdis₁⟩ := hrb_raw.exists_eq
  have hv₁ := hv₀.of_frontier hfr₁.ge
  obtain ⟨m₁, hpot₁⟩ :=
    p3r_rebuild_mid (opMode := opMode) hfr hu hrep hm₁ hfr₁ hwf₁ hcnt₁ hins₁ hsl₁ hdis₁
  refine ⟨⟨show 2 < 2 ^ w by omega, hrb_p, fun hop => ?_⟩, ?_⟩
  · dsimp only [arg] at hop ⊢
    rw [hst₁]
    rw [ite_eq_left hop] at hcnt_eq
    exact ⟨show c1 + 1 < 2 ^ w by omega, ⟨layoutTotalBits h, V, hv₁⟩,
      ⟨layoutTotalBits h, 2 ^ fe.valBits, cnts, vals, { hv₁.pool with hV_vb := le_rfl },
        hv₁.frontier_le, rootPoolPtrBounds_of_valid hv₁, m₁.pool, hu2, by omega, Nat.succ_pos c1⟩⟩
  · by_cases hop : opMode = 2
    · rw [ite_eq_left hop] at hcnt_eq
      dsimp only [arg, pass3FinalizeRootLvl1GenProg]
      refine hrb_ft.call_eq subset_rfl ?_
      simp only [ite_eq_left hop, mkRootPoolEnvGenProg_eq, pure_bind]
      refine (p3r_pop_mid hv₁ hfr hu hc_tc hop (by omega) m₁).mono le_rfl
        fun _ s₂ ⟨m₂, hpot₂⟩ => p3r_finalize_post hu hc_tc hq hinj hv_u hv_oth m₂ ?_
      simp only [pass3FinalizeRootLvl1GenProg, memoryCost_bind', hst₁, ite_eq_left hop,
        mkRootPoolEnvGenProg_eq, pure_bind, memoryCost_pure, Nat.add_zero]
      omega
    · rw [ite_eq_right hop, Nat.add_zero] at hcnt_eq
      have hupd : Function.update cnts u₁ c1 = cnts := by
        rw [← hcnt_eq, Function.update_eq_self]
      dsimp only [arg, pass3FinalizeRootLvl1GenProg]
      refine hrb_ft.call_eq subset_rfl ?_
      simp only [ite_eq_right hop]
      refine Memory.FramedTriple.pure
        (p3r_finalize_post hu hc_tc hq hinj hv_u hv_oth (hupd.symm ▸ m₁) ?_)
      simp only [pass3FinalizeRootLvl1GenProg, memoryCost_bind', ite_eq_right hop,
        memoryCost_pure, Nat.add_zero, hupd]
      omega

end Finalize

/-! ## Section 5: Closed Unconditional Non-Vacuity Witnesses (`U = V = 2 ^ w`) -/

section Witness

private theorem p3r_mk_ext_witness {U V n R p_min q_min p_max q_max w flag : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₁ : Memory.State}
    {vals : ℕ → ℕ → ℕ} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : 0 + totalSpaceWords h w ≤ s₁.frontier) (hwf : Memory.WellFormed w s₁)
    (hcore : RootForestCoreRep h (canonicalTreeLayout h w 0).fe vals s₁.mem) (hflag : flag < 2) :
    let tl := canonicalTreeLayout h w 0
    let fe := tl.fe
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 0 0
    let arg : Pass3PrepRootExtArgs :=
      ⟨fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, 0, 1⟩
    ∃ s', (readExtEntry dec s'.mem 0).jExt = 1 ∧ (readExtEntry dec s'.mem 0).hasOld = flag ∧
      Pass3PrepRootExtPre w arg s' ∧
      Memory.FramedTriple w s' (pass3PrepRootExtGenProg arg) (290 * 1 + 2) (p3r_reg h w 0)
        fun out t => Pass3PrepRootExtPost h w 0 0 1 (rootMapOf fe s₁.mem 0) s' out t := by
  intro tl fe dec arg
  have hctx := canonical_preForest_ctx h hU
  have h2_fb : 2 ≤ 2 ^ descFieldBits (canonicalSchedule h) :=
    (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos hctx.fb_pos)
  obtain ⟨_, hwe_raw⟩ := SubtreePrePass.writeExtEntry_canonical_spec (w := w) (base := 0)
    (ℓ₀ := 0) (rootU1 := 0) (subRoot := 0) (idx := 0) hU (canonical_forest_frontier hfr) hwf
    hctx.wm_pos ⟨1, 0, flag, 0⟩ (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hctx.fb_pos))
    (Nat.two_pow_pos _) (hflag.trans_le h2_fb) (Nat.two_pow_pos _)
  obtain ⟨_, s', _, _, _, _, hw⟩ := hwe_raw.exists_eq
  obtain ⟨_, hhdr, hsl, _⟩ := pool_write_frame (w := w) (fe := fe) (mem := s₁.mem)
    (mem' := s'.mem) rfl fun o wd hlo _ =>
      hw.outside_eq o wd (.inr (le_trans (p3r_extSlot_end h hctx.wm_pos Nat.zero_lt_one) hlo))
  have hu0 : 0 < fe.numRoots := (canonicalSchedule h).numNodes_pos 1
  obtain ⟨hp, hft⟩ := pass3PrepRootExt_spec (base := 0) (s₀ := s') hU hV
    (hfr.trans_eq hw.frontier_eq.symm) hw.wf hu0 hctx.wm_pos
    ((hhdr 0 hu0).2.symm ▸ hcore.insCount_le 0 hu0)
    ((hhdr 0 hu0).2.symm ▸ (hsl 0 hu0).symm ▸ hcore.slice_valid 0 hu0)
    fun i hi _ _ => by
      obtain rfl := Nat.lt_one_iff.mp hi
      exact lt_of_eq_of_lt (congrArg ExtEntry.oldId1 hw.read_eq) (Nat.two_pow_pos _)
  exact ⟨s', congrArg ExtEntry.jExt hw.read_eq, congrArg ExtEntry.hasOld hw.read_eq, hp, hft⟩

private theorem p3r_empty_root_counts {U V n R p_min q_min p_max q_max w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hv₀ : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    let fe := (canonicalTreeLayout h w 0).fe
    ∃ s₁ vals₁, s₁.frontier = s₀.frontier ∧ Memory.WellFormed w s₁ ∧
      RootForestCoreRep h fe vals₁ s₁.mem ∧
      readRootCount fe s₁.mem 0 = 0 ∧ (∀ u, rootCountsOf fe s₁.mem u = 0) := by
  intro fe
  obtain ⟨_, s₁, _, _, _, _, hwf₁, hfr₁, _, hrep₁, _⟩ :=
    (rootInitAllGenProg_framedTriple hv₀ hwf₀ rfl).exists_eq
  have ⟨vals₁, hcore, _⟩ := hrep₁
  have hcnt0 : ∀ u < fe.numRoots, readRootCount fe s₁.mem u = 0 := fun u hu => by
    dsimp only [fe]
    rw [hrep₁.count_eq_card_dom ⟨u, hu⟩, StorageTable.dom_empty, Finset.card_empty]
  refine ⟨s₁, vals₁, hfr₁, hwf₁, hcore, hcnt0 0 ((canonicalSchedule h).numNodes_pos 1), fun u => ?_⟩
  by_cases hu : u < fe.numRoots
  · rw [rootCountsOf, ite_eq_left hu, hcnt0 u hu]
  · rw [rootCountsOf, ite_eq_right hu]

/-- Closed, unconditional witness at `U = V = 2 ^ w` exercising `rootPoolPreAlloc_spec` (`k = 1`),
`pass3FinalizeRootLvl1_spec` (`opMode = 2, c1 = 0` and `opMode = 0, c1 = 1`), and
`pass3PrepRootExt_spec` (`extLen = 0`, and `extLen = 1` with `hasOld = 0` and `hasOld = 1`). -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s₁ s₂ s₂q : Memory.State)
      (vals₁ vals₂ : ℕ → ℕ → ℕ),
      let tl := canonicalTreeLayout h w 0
      let fe := tl.fe
      let Rt := p3r_reg h w 0
      let cnts₁ := rootCountsOf fe s₁.mem
      let cnts₂ := Function.update cnts₁ 0 (cnts₁ 0 + 1)
      let dec := mkCanonicalSlotDecodeCfg h w 0 0 0 0
      let ea (m : ℕ) : Pass3PrepRootExtArgs :=
        ⟨fe, tl.wl.workRootOverflowSlotsOff, tl.dfs.descFieldBits, 0, m⟩
      U = 2 ^ w ∧
      (RootPoolPreAllocPre w ⟨fe, 0, 1⟩ s₁ ∧ Memory.FramedTriple w s₁
        (rootPoolPreAllocGenProg ⟨fe, 0, 1⟩) (2 + (46 * fe.slabSize + 50) * 1) Rt
        (fun _ t => RootPoolPreAllocPost h w 0 0 1 cnts₁ vals₁ s₁ t)) ∧
      (Pass3FinalizeRootPre w ⟨fe, 0, 0, 2⟩ s₂ ∧ Memory.FramedTriple w s₂
        (pass3FinalizeRootLvl1GenProg ⟨fe, 0, 0, 2⟩)
        (2362 * 0 + 16 + if (2 : ℕ) = 2 then 36 * fe.slabSize + 8 else 0) Rt
        (fun _ t => Pass3FinalizeRootPost h w 0 0 0 2 cnts₂ vals₂ s₂ t)) ∧
      (Pass3FinalizeRootPre w ⟨fe, 0, 1, 0⟩ s₂q ∧ Memory.FramedTriple w s₂q
        (pass3FinalizeRootLvl1GenProg ⟨fe, 0, 1, 0⟩)
        (2362 * 1 + 16 + if (0 : ℕ) = 2 then 36 * fe.slabSize + 8 else 0) Rt
        (fun _ t => Pass3FinalizeRootPost h w 0 0 1 0 cnts₂ vals₂ s₂q t)) ∧
      (Pass3PrepRootExtPre w (ea 0) s₁ ∧ Memory.FramedTriple w s₁
        (pass3PrepRootExtGenProg (ea 0)) (290 * 0 + 2) Rt
        (fun out t => Pass3PrepRootExtPost h w 0 0 0 (rootMapOf fe s₁.mem 0) s₁ out t)) ∧
      (∃ s', (readExtEntry dec s'.mem 0).jExt = 1 ∧ (readExtEntry dec s'.mem 0).hasOld = 0 ∧
        Pass3PrepRootExtPre w (ea 1) s' ∧ Memory.FramedTriple w s'
          (pass3PrepRootExtGenProg (ea 1)) (290 * 1 + 2) Rt
          (fun out t => Pass3PrepRootExtPost h w 0 0 1 (rootMapOf fe s₁.mem 0) s' out t)) ∧
      (∃ s', (readExtEntry dec s'.mem 0).jExt = 1 ∧ (readExtEntry dec s'.mem 0).hasOld = 1 ∧
        Pass3PrepRootExtPre w (ea 1) s' ∧ Memory.FramedTriple w s'
          (pass3PrepRootExtGenProg (ea 1)) (290 * 1 + 2) Rt
          (fun out t => Pass3PrepRootExtPost h w 0 0 1 (rootMapOf fe s₁.mem 0) s' out t)) := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, _, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  have hU : (2 : ℕ) ^ w ≤ 2 ^ w := le_rfl
  have hu0 : 0 < fe.numRoots := P.numNodes_pos 1
  obtain ⟨htc1, hpc1⟩ := canonical_root_caps_pos h
  have hv₀ := canonical_rootForestEnvValid (base := 0) h hU hU hfr₀
  obtain ⟨s₁, vals₁, hfr₁, hwf₁, hcore, hcnt0, hrc0⟩ := p3r_empty_root_counts hv₀ hwf₀
  have hfr₁' : 0 + totalSpaceWords h w ≤ s₁.frontier := hfr₀.trans_eq hfr₁.symm
  have hsum0 : ∑ u ∈ Finset.range (2 * fe.numRoots), rootCountsOf fe s₁.mem u = 0 :=
    Finset.sum_eq_zero fun u _ => hrc0 u
  have hpre := rootPoolPreAlloc_spec (base := 0) (k := 1) hU hU hfr₁' hwf₁ hu0 hcore.pool
    (hcnt0.trans (hrc0 0).symm)
    ((congrArg (· + 1) (hrc0 0)).le.trans htc1)
    ((congrArg (· + 1) hsum0).le.trans hpc1)
  obtain ⟨_, s₂, _, _, _, _, hp₂⟩ := hpre.2.exists_eq
  obtain ⟨vals₂, hpool₂, _, _, _⟩ := hp₂.pool_rep
  have hfr₂' : 0 + totalSpaceWords h w ≤ s₂.frontier := hfr₁'.trans_eq hp₂.frontier_eq.symm
  have hv2_lt : ∀ u < 2 * fe.numRoots,
      ∀ i < Function.update (rootCountsOf fe s₁.mem) 0 (rootCountsOf fe s₁.mem 0 + 1) u,
      vals₂ u i < 2 ^ w := fun u hu =>
    let ⟨_, _, _, hbd⟩ := hpool₂.root_bounds u hu
    hbd
  have hpool₂_raw := rootPoolRep_rebound hpool₂ fun u hu i hi =>
    (hv2_lt u hu i hi).trans_le hv₀.pool.hV_vb
  have hc2_0 : Function.update (rootCountsOf fe s₁.mem) 0 (rootCountsOf fe s₁.mem 0 + 1) 0 = 1 := by
    rw [Function.update_self, hrc0]
  let s₂q : Memory.State :=
    { mem := writeBitsAt fe.streamBase (rootQuotSlotOff fe 0 0) fe.quot1Bits w s₂.mem 0,
      frontier := s₂.frontier }
  have hq_end : rootQuotSlotOff fe 0 0 + fe.quot1Bits ≤ rootPoolOff fe := by
    dsimp only [rootQuotSlotOff, rootPoolOff]
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos hu0 htc1)) _
  have hpool₂q := rootPool_mem_congr hpool₂_raw fun o wd ho =>
    readBitsAt_writeBitsAt_of_disjoint (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv₀.w_ge)
      (.inl (hq_end.trans ho)) s₂.mem 0
  have hq0 : ∀ i < 1, readRootQuot fe s₂q.mem 0 i < P.quotUniv 1 := fun i hi => by
    obtain rfl := Nat.lt_one_iff.mp hi
    change readBitsAt fe.streamBase (rootQuotSlotOff fe 0 0) fe.quot1Bits w
      (writeBitsAt fe.streamBase (rootQuotSlotOff fe 0 0) fe.quot1Bits w s₂.mem 0) < _
    rw [readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)]
    exact P.quotUniv_pos 1
  exact ⟨2 ^ w, 2 ^ L, w, h, s₁, s₂, s₂q, vals₁, vals₂, rfl, hpre,
    pass3FinalizeRootLvl1_spec hU hU hfr₂' hp₂.wf hu0 hpool₂_raw hc2_0
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun u hu _ => hv2_lt u hu),
    pass3FinalizeRootLvl1_spec (s₀ := s₂q) hU hU hfr₂' (hp₂.wf.writeBitsAt hv₀.quot1Bits_le 0)
      hu0 hpool₂q hc2_0 hq0 (fun _ _ _ _ _ => by omega)
      (fun i hi => hv2_lt 0 (lt_rootPoolEnv_numRoots hu0) i (hc2_0.symm ▸ hi))
      (fun u hu _ => hv2_lt u hu),
    pass3PrepRootExt_spec hU hU hfr₁' hwf₁ hu0 (Nat.zero_le _) (hcore.insCount_le 0 hu0)
      (hcore.slice_valid 0 hu0) (fun _ hi => (Nat.not_lt_zero _ hi).elim),
    p3r_mk_ext_witness hU hU hfr₁' hwf₁ hcore (by decide),
    p3r_mk_ext_witness hU hU hfr₁' hwf₁ hcore (by decide)⟩

end Witness

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
