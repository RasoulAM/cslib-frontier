/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Global Rehash: Unified Filtered Histogram Scanner

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Re-exports
`GlobalRehash.ScanCommon` and provides the unified filtered histogram scanner `scanFilteredProg`
shared by Stage 1 (`s₀'`) root-seed and Stage 2 (`θ`) bridge-seed sampling.

## Main definitions

* `GlobalScanEnv`, `encGlobalScanEnv`, `canonicalGlobalScanEnv`, `ScanFilteredArgs`,
  `encScanFilteredArgs`, `scanFilteredProg`, `ScanFilteredPre`, `ScanFilteredPost`: `75`-word scan
  environment and `77`-word unified filtered histogram scanner.

## Main results

* `memoryCost_scanFiltered_pos`, `realizesBounded_scanFiltered`, `scanFiltered_spec`: positive-cost
  lemma, `RealizesBounded .exact` (`work = 0`) certificate, and canonical specification on
  `CoreRegion.bucketCnt` and `CoreRegion.rootPref`.

## Implementation notes

* `scanFilteredProg` runs with `t1 = 0` to count all keys (skipping `evalTrinomialGenProg`) and
  with `1 ≤ t1 ≤ 2 ^ bridgeStepBits P` to count keys with `bridgeRound P θ p < t1` while checking
  `PrefixBalanced` on `Ao u₁` inline in registers. New destinations are computed as
  `(u₁ ^^^ h₀) ^^^ h₁` without ever forming `x` or `U + n`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open BitPackedArray Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc Layout Ops RouterEvalProg
open SeedSampleBase StepCoordProg SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample
open SubtreeSpace TrinomialEvalProg
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

/-! ## Section 1: Unified Filtered Histogram Scanner (`scanFilteredProg`) -/

/-- `75`-word runtime environment for `scanFilteredProg` (`HarvestSubtreeEnv` [59] +
`BridgeTriScalars` [5] + 11 scalars; `br.seedBitOff` sits at word `59`, `altSeedOff` at word `64`).
-/
structure GlobalScanEnv where
  /-- Read-only level-`1` subtree-harvest environment. -/
  hv : HarvestSubtreeEnv
  /-- Bridge-router trinomial scalars (`CoreRegion.bridgeSeed`). -/
  br : BridgeTriScalars
  /-- Alternate level-`0` seed bit offset (`altSeedRegionOffOf P = altSeedBaseOffOf P 0`). -/
  altSeedOff : ℕ
  /-- `CoreRegion.bucketCnt` bit offset (`workBucketCntOffOf P`). -/
  bucketCntOff : ℕ
  /-- `CoreRegion.rootPref` bit offset (`workRootPrefOffOf P`). -/
  rootPrefOff : ℕ
  /-- Dictionary capacity `P.cap = n`. -/
  cap : ℕ
  /-- Level-`1` lower load threshold `P.nLow 1`. -/
  nLow1 : ℕ
  /-- Level-`1` upper load threshold `P.nHigh 1`. -/
  nHigh1 : ℕ
  /-- Prefix-balance slack `P.delta 1 / 4`. -/
  q : ℕ
  /-- Total bridge-round count `2 ^ bridgeStepBits P`. -/
  tBr : ℕ
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  opMode : ℕ
  /-- Low split of triggering key (`x.val % 2 ^ P.branchBits 0`). -/
  xL : ℕ
  /-- High split of triggering key (`x.val / 2 ^ P.branchBits 0`). -/
  xR : ℕ
  deriving DecidableEq

/-- Faithful `75`-word register encoding of `GlobalScanEnv`. -/
word_enc_structure encGlobalScanEnv : GlobalScanEnv where
  hv : encHarvestSubtreeEnv, br : encBridgeTriScalars, altSeedOff : wordWords,
  bucketCntOff : wordWords, rootPrefOff : wordWords, cap : wordWords,
  nLow1 : wordWords, nHigh1 : wordWords, q : wordWords, tBr : wordWords,
  opMode : wordWords, xL : wordWords, xR : wordWords

instance : WordEncoding GlobalScanEnv := ⟨75, encGlobalScanEnv⟩

/-- Canonical `GlobalScanEnv` instantiated from `c : GlobalSampleCtx h` at allocation `base`. -/
@[expose] def canonicalGlobalScanEnv {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (base : ℕ) : GlobalScanEnv :=
  let P := canonicalSchedule h
  { hv := canonicalHarvestSubtreeEnv h c.w base, br := canonicalBridgeTriScalars P,
    altSeedOff := altSeedRegionOffOf P, bucketCntOff := workBucketCntOffOf P,
    rootPrefOff := workRootPrefOffOf P, cap := P.cap, nLow1 := P.nLow 1, nHigh1 := P.nHigh 1,
    q := P.delta 1 / 4, tBr := 2 ^ bridgeStepBits P, opMode := c.opMode,
    xL := c.x.val % 2 ^ P.branchBits 0, xR := c.x.val / 2 ^ P.branchBits 0 }

private def gsEvalKeepProg : (TrinomialEvalParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((tp, z), t1) =>
    if t1 = 0 then pure 1
    else do
      let r ← evalTrinomialGenProg (tp, z)
      if r < t1 then pure 1 else pure 0

private def GsEvalKeepPre (w : ℕ) : (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop
  | ((tp, z), t1), s => 1 ≤ w ∧ (t1 ≠ 0 → EvalTrinomialPre w (tp, z) s)

private theorem realizesBounded_gsEvalKeep :
    RealizesBounded .exact gsEvalKeepProg encode encode GsEvalKeepPre (fun _ _ => 0) := by
  realize [realizesBounded_evalTrinomialGen]
  all_goals
    rcases d with ⟨⟨tp, z⟩, t1⟩
    obtain ⟨hw1, hev⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hev (by assumption) | wram_omega [h2]

private def gsAdjustCntProg : (BitAccess × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((a, (cur, ok)), (adj, opMode)) =>
    if adj = 1 then
      if opMode = 1 then do
        writeBitsAtGenProg (a, cur + 1)
        pure ok
      else do
        writeBitsAtGenProg (a, cur - 1)
        pure ok
    else pure ok

private def GsAdjustCntPre (w : ℕ) :
    (BitAccess × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((a, (cur, _)), (adj, opMode)), s =>
    1 ≤ w ∧ BitAccessPre w a s ∧
    (adj = 1 → (opMode = 1 → Fits w (cur + 1)) ∧ (opMode ≠ 1 → 1 ≤ cur))

private theorem realizesBounded_gsAdjustCnt :
    RealizesBounded .exact gsAdjustCntProg encode encode GsAdjustCntPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨a, ⟨cur, ok⟩⟩, ⟨adj, opMode⟩⟩
    obtain ⟨hw1, hba, hadj⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hba | exact (hadj (by assumption)).1 (by assumption)
          | exact (hadj (by assumption)).2 (by assumption) | wram_omega [h2]

private structure ScanItemEnv where
  buf : ItemBufEnv
  tp : TrinomialEvalParams
  rp0 : RouterEvalParams
  (altSeedOff cntBitOff ptrBits idBits1 u1 t1 : ℕ)
  deriving DecidableEq
private word_enc_structure encScanItemEnv : ScanItemEnv where
  buf : encItemBufEnv, tp : encTrinomialEvalParams, rp0 : encRouterEvalParams,
  altSeedOff : wordWords, cntBitOff : wordWords, ptrBits : wordWords,
  idBits1 : wordWords, u1 : wordWords, t1 : wordWords
private instance : WordEncoding ScanItemEnv := ⟨39, encScanItemEnv⟩

private abbrev gsItemKeepProg (e : ScanItemEnv) (z pfOld : ℕ) : Memory.Prog ℕ := do
  let h0 ← routerRoundGenProg (e.rp0, z)
  let h1 ← routerRoundGenProg (setRouterBitOff e.rp0 e.altSeedOff, z)
  let vNew := (e.u1 ^^^ h0) ^^^ h1
  let cOff := e.cntBitOff + vNew * e.ptrBits
  let cur ← readBitsAtGenProg ⟨e.buf.streamBase, cOff, e.ptrBits, e.buf.w⟩
  writeBitsAtGenProg (⟨e.buf.streamBase, cOff, e.ptrBits, e.buf.w⟩, cur + 1)
  pure (pfOld + 1)

private def gsScanItemStepProg : (ScanItemEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), pfOld) => do
    let b := e.buf.itemsBitOff + i * e.buf.stride
    let f0 ← readBitsAtGenProg ⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩
    let f1 ← readBitsAtGenProg ⟨e.buf.streamBase, b + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let z := f0 + (f1 <<< e.idBits1)
    let keep ← gsEvalKeepProg ((e.tp, z), e.t1)
    if keep = 1 then gsItemKeepProg e z pfOld else pure pfOld

private def GsScanItemKeepPre (w : ℕ) (e : ScanItemEnv) (z pfOld : ℕ) (s : Memory.State) : Prop :=
  let p0 := routerRoundGenProg (e.rp0, z)
  let s1 := (Memory.spec 0).clientState s p0
  let p1 := routerRoundGenProg (setRouterBitOff e.rp0 e.altSeedOff, z)
  let s2 := (Memory.spec 0).clientState s1 p1
  let x0 := e.u1 ^^^ (Memory.spec 0).clientResult s p0
  let vNew := x0 ^^^ (Memory.spec 0).clientResult s1 p1
  let cOff := e.cntBitOff + vNew * e.ptrBits
  let acc : BitAccess := ⟨e.buf.streamBase, cOff, e.ptrBits, e.buf.w⟩
  let pR := readBitsAtGenProg acc
  RouterRoundPre w (e.rp0, z) s ∧
  RouterRoundPre w (setRouterBitOff e.rp0 e.altSeedOff, z) s1 ∧
  Fits w x0 ∧ Fits w vNew ∧ Fits w cOff ∧
  BitAccessPre w acc s2 ∧ BitAccessPre w acc ((Memory.spec 0).clientState s2 pR) ∧
  Fits w ((Memory.spec 0).clientResult s2 pR + 1) ∧ Fits w (pfOld + 1)

private def GsScanItemStepPre (w : ℕ) : (ScanItemEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, i), pfOld), s =>
    let b := e.buf.itemsBitOff + i * e.buf.stride
    let a0 : BitAccess := ⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩
    let a1 : BitAccess := ⟨e.buf.streamBase, b + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let s1 := (Memory.spec 0).clientState s (readBitsAtGenProg a0)
    let s2 := (Memory.spec 0).clientState s1 (readBitsAtGenProg a1)
    let z := (Memory.spec 0).clientResult s (readBitsAtGenProg a0) +
      ((Memory.spec 0).clientResult s1 (readBitsAtGenProg a1) <<< e.idBits1)
    let pK := gsEvalKeepProg ((e.tp, z), e.t1)
    1 ≤ w ∧ Fits w (b + e.buf.fieldBits) ∧ BitAccessPre w a0 s ∧
    BitAccessPre w a1 s1 ∧
    Fits w z ∧ GsEvalKeepPre w ((e.tp, z), e.t1) s2 ∧
    ((Memory.spec 0).clientResult s2 pK = 1 →
      GsScanItemKeepPre w e z pfOld ((Memory.spec 0).clientState s2 pK))

private theorem realizesBounded_gsScanItemStep :
    RealizesBounded .exact gsScanItemStepProg encode encode GsScanItemStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen,
    realizesBounded_gsEvalKeep, realizesBounded_routerRoundGen]
  all_goals
    rcases d with ⟨⟨e, i⟩, pfOld⟩
    obtain ⟨hw1, hfb, ha0, ha1, hfz, hkp, hrest⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first
    | exact ha0 | exact ha1 | exact hfz | exact hkp
    | (obtain ⟨hr0, hr1, hfx0, hfv, hfc, hbr, hbw, hfcur, hfpf⟩ := hrest (by assumption)
       first | exact hr0 | exact hr1 | exact hfx0 | exact hfv | exact hfc
             | exact hbr | exact hbw | exact hfcur | exact hfpf)
    | wram_omega [h2, hfb]

private structure ScanRootEnv where
  hv : HarvestSubtreeEnv
  br : BridgeTriScalars
  rp0 : RouterEvalParams
  (altSeedOff q tBr cntBitOff t1 : ℕ)
  deriving DecidableEq
private word_enc_structure encScanRootEnv : ScanRootEnv where
  hv : encHarvestSubtreeEnv, br : encBridgeTriScalars, rp0 : encRouterEvalParams,
  altSeedOff : wordWords, q : wordWords, tBr : wordWords,
  cntBitOff : wordWords, t1 : wordWords
private instance : WordEncoding ScanRootEnv := ⟨87, encScanRootEnv⟩

private abbrev gsMkItemEnv (e : ScanRootEnv) (u1 : ℕ) : ScanItemEnv :=
  ⟨e.hv.buf, e.br.toParams e.hv.de.sc, e.rp0, e.altSeedOff, e.cntBitOff,
    e.hv.fe.ptrBits, e.hv.fe.fpBits, u1, e.t1⟩

private def gsScanRootStepProg : (ScanRootEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, u1), okOld) => do
    let len ← harvestRootSubtreeGenProg (e.hv, u1)
    let pfOld ← forRangeFoldProg gsScanItemStepProg (gsMkItemEnv e u1) len 0
    checkPrefBalProg ⟨len, pfOld, e.q, e.tBr, e.t1, okOld⟩

private def GsScanRootStepPre (w : ℕ) : (ScanRootEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, u1), okOld), s =>
    let pH := harvestRootSubtreeGenProg (e.hv, u1)
    let len := (Memory.spec 0).clientResult s pH
    let sH := (Memory.spec 0).clientState s pH
    let pL := forRangeFoldProg gsScanItemStepProg (gsMkItemEnv e u1) len 0
    HarvestSubtreePre w (e.hv, u1) s ∧
    forRangeFoldSafe gsScanItemStepProg GsScanItemStepPre w (gsMkItemEnv e u1) len 0 sH ∧
    PrefBalPre w ⟨len, (Memory.spec 0).clientResult sH pL, e.q, e.tBr, e.t1, okOld⟩
      ((Memory.spec 0).clientState sH pL)

private theorem realizesBounded_gsScanRootStep :
    RealizesBounded .exact gsScanRootStepProg encode encode GsScanRootStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_gsScanItemStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readBitsAtGenProg]
      omega)
  realize [realizesBounded_harvestRootSubtree, hLoop, realizesBounded_checkPrefBal]
  all_goals
    rcases d with ⟨⟨e, u1⟩, okOld⟩
    obtain ⟨hhv, hsafe, hpb⟩ := h
    first | exact hhv | exact hsafe | exact hpb

/-- `77`-word argument record for `scanFilteredProg` (`GlobalScanEnv` [75] + 2 scalars). -/
structure ScanFilteredArgs where
  /-- Shared global-rehash scan environment. -/
  env : GlobalScanEnv
  /-- Target counter-array bit offset (`workBucketCntOffOf P` or `workRootPrefOffOf P`). -/
  cntBitOff : ℕ
  /-- Prefix-round cutoff (`0` counts all keys; `1 ≤ t1 ≤ 2 ^ bridgeStepBits P` filters). -/
  t1 : ℕ
  deriving DecidableEq

/-- Faithful `77`-word register encoding of `ScanFilteredArgs`. -/
word_enc_structure encScanFilteredArgs : ScanFilteredArgs where
  env : encGlobalScanEnv, cntBitOff : wordWords, t1 : wordWords

instance : WordEncoding ScanFilteredArgs := ⟨77, encScanFilteredArgs⟩

private abbrev gsMkCntEnv (a : ScanFilteredArgs) : BucketCntEnv :=
  { w := a.env.hv.fe.w, streamBase := a.env.hv.fe.streamBase, cntBitOff := a.cntBitOff,
    cntBits := a.env.hv.fe.ptrBits, numBuckets := a.env.hv.fe.numRoots }

private abbrev gsMkRootEnv (a : ScanFilteredArgs) (rp0 : RouterEvalParams) : ScanRootEnv :=
  ⟨a.env.hv, a.env.br, rp0, a.env.altSeedOff, a.env.q, a.env.tBr, a.cntBitOff, a.t1⟩

private abbrev gsTriggerProg (a : ScanFilteredArgs) (rp0 : RouterEvalParams) (okOld : ℕ) :
    Memory.Prog ℕ := do
  let adj ← gsEvalKeepProg ((a.env.br.toParams a.env.hv.de.sc, a.env.xR), a.t1)
  let hx ← routerRoundGenProg (setRouterBitOff rp0 a.env.altSeedOff, a.env.xR)
  let vx := a.env.xL ^^^ hx
  let cOff := a.cntBitOff + vx * a.env.hv.fe.ptrBits
  let acc : BitAccess := ⟨a.env.hv.fe.streamBase, cOff, a.env.hv.fe.ptrBits, a.env.hv.fe.w⟩
  let cur ← readBitsAtGenProg acc
  gsAdjustCntProg ((acc, (cur, okOld)), (adj, a.env.opMode))

private def GsTriggerPre (w : ℕ) (a : ScanFilteredArgs) (rp0 : RouterEvalParams)
    (okOld : ℕ) (s : Memory.State) : Prop :=
  let pA := gsEvalKeepProg ((a.env.br.toParams a.env.hv.de.sc, a.env.xR), a.t1)
  let s1 := (Memory.spec 0).clientState s pA
  let pH := routerRoundGenProg (setRouterBitOff rp0 a.env.altSeedOff, a.env.xR)
  let s2 := (Memory.spec 0).clientState s1 pH
  let vx := a.env.xL ^^^ (Memory.spec 0).clientResult s1 pH
  let cOff := a.cntBitOff + vx * a.env.hv.fe.ptrBits
  let acc : BitAccess := ⟨a.env.hv.fe.streamBase, cOff, a.env.hv.fe.ptrBits, a.env.hv.fe.w⟩
  let pR := readBitsAtGenProg acc
  GsEvalKeepPre w ((a.env.br.toParams a.env.hv.de.sc, a.env.xR), a.t1) s ∧
  RouterRoundPre w (setRouterBitOff rp0 a.env.altSeedOff, a.env.xR) s1 ∧
  Fits w vx ∧ Fits w cOff ∧ BitAccessPre w acc s2 ∧
  GsAdjustCntPre w ((acc, ((Memory.spec 0).clientResult s2 pR, okOld)),
    ((Memory.spec 0).clientResult s pA, a.env.opMode)) ((Memory.spec 0).clientState s2 pR)

/-- Non-exposed unified filtered histogram scanner: zeroes `a.cntBitOff[0..N₁)`, harvests every
level-`1` subtree, reroutes each kept key under `altSeedOff`, checks `Ao` prefix balance inline
when `a.t1 ≠ 0`, and adjusts the triggering key `(xL, xR)` according to `opMode`. -/
def scanFilteredProg (a : ScanFilteredArgs) : Memory.Prog ℕ := do
  let p0 ← buildPrimZeroOneGenProg a.env.hv.de
  let _ ← zeroBucketLoopProg ((gsMkCntEnv a, 0), a.env.hv.fe.numRoots)
  let okOld ← forRangeFoldProg gsScanRootStepProg (gsMkRootEnv a p0.topRouter)
    a.env.hv.fe.numRoots 1
  gsTriggerProg a p0.topRouter okOld

/-- Non-exposed safety domain for `scanFilteredProg`, discharged by `scanFiltered_spec`. -/
def ScanFilteredPre (w : ℕ) (a : ScanFilteredArgs) (s : Memory.State) : Prop :=
  let pB := buildPrimZeroOneGenProg a.env.hv.de
  let rp0 := ((Memory.spec 0).clientResult s pB).topRouter
  let s1 := (Memory.spec 0).clientState s pB
  let pZ := zeroBucketLoopProg ((gsMkCntEnv a, 0), a.env.hv.fe.numRoots)
  let s2 := (Memory.spec 0).clientState s1 pZ
  let pL := forRangeFoldProg gsScanRootStepProg (gsMkRootEnv a rp0) a.env.hv.fe.numRoots 1
  1 ≤ w ∧ BuildZeroOneStepPre w a.env.hv.de s ∧
  ZeroBucketLoopPre w ((gsMkCntEnv a, 0), a.env.hv.fe.numRoots) s1 ∧
  forRangeFoldSafe gsScanRootStepProg GsScanRootStepPre w
    (gsMkRootEnv a rp0) a.env.hv.fe.numRoots 1 s2 ∧
  GsTriggerPre w a rp0 ((Memory.spec 0).clientResult s2 pL) ((Memory.spec 0).clientState s2 pL)

/-- `scanFilteredProg` always issues at least one memory operation (from its unconditional
trigger-bucket `readBitsAtGenProg` call, even when `numRoots = 0`). -/
theorem memoryCost_scanFiltered_pos (a : ScanFilteredArgs) (s : Memory.State) :
    1 ≤ memoryCost (scanFilteredProg a) s :=
  one_le_memoryCost_bind_right fun _ _ => one_le_memoryCost_bind_right fun _ _ =>
    one_le_memoryCost_bind_right fun _ _ => one_le_memoryCost_bind_right fun _ _ =>
      one_le_memoryCost_bind_right fun _ _ => one_le_memoryCost_bind_left (by
        rw [memoryCost_readBitsAtGenProg]
        omega)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `scanFilteredProg`. -/
theorem realizesBounded_scanFiltered :
    RealizesBounded .exact scanFilteredProg encode encode ScanFilteredPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_gsScanRootStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (memoryCost_harvestRootSubtree_pos _ _)
  realize [realizesBounded_buildPrimZeroOneGen, realizesBounded_zeroBucketLoop, hLoop,
    realizesBounded_gsEvalKeep, realizesBounded_routerRoundGen, realizesBounded_readBitsAtGen,
    realizesBounded_gsAdjustCnt]
  all_goals
    obtain ⟨hw1, hbp, hzp, hsafe, hkp, hrp, hfvx, hfc, hba, hadj⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hbp | exact hzp | exact hsafe | exact hkp | exact hrp
          | exact hfvx | exact hfc | exact hba | exact hadj | wram_omega [h2]

/-! ## Section 2: Canonical Specification of `scanFilteredProg` -/

private def gsScratchFp : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun _ => rg = .scratch
  resize := ∅

private def gsItemFp (cntReg : CoreRegion) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun _ => rg = .scratch ∨ rg = cntReg
  resize := ∅

private theorem gsCardFilterInsert {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∉ S) (p : α → Prop) [DecidablePred p] :
    ((insert x S).filter p).card = if p x then (S.filter p).card + 1 else (S.filter p).card := by
  rw [Finset.filter_insert, apply_ite Finset.card,
    Finset.card_insert_of_notMem fun hm => hx (Finset.mem_filter.mp hm).1]

private theorem gsCardFilterErase {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) (p : α → Prop) [DecidablePred p] :
    ((S.erase x).filter p).card = if p x then (S.filter p).card - 1 else (S.filter p).card := by
  simp only [Finset.filter_erase, Finset.card_erase_eq_ite, Finset.mem_filter, hx, true_and]

private theorem gsNodeStoreSem {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {sl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d sl) {j : ℕ} (h1j : 1 ≤ j) (hjd : j ≤ P.depth)
    (v : Fin (P.numNodes j)) {dom : Finset (Fin (2 ^ P.idBits j))}
    {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}
    (hdom : st.nodeDom j h1j hjd v = dom)
    (hqry : ∀ k, st.nodeQuery scheme j h1j hjd v k = qry k) :
    NodeStoreSem st.seeds (P.paddedDom d) sl (fun x => (d x).getD ⟨0, P.val_pos⟩)
      h1j hjd v dom qry :=
  ⟨hdom.symm.trans (hwf.dom_eq j h1j hjd v), fun x hx hsl => by
    obtain ⟨hxd, hnx⟩ := mem_activeAt_iff.mp hx
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d x).mp hxd)
    rw [← hqry, hwf.query_eq_of_storeLvl j h1j hjd v x val hval hnx hsl]
    simp only [hval, Option.getD_some]⟩

section ScanSpec

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private abbrev gsSb (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : ℕ :=
  (canonicalTreeLayout h w base).mm.streamBase

private abbrev gsCntVal (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (cntReg : CoreRegion) (mem : ℕ → ℕ) (v : Fin ((canonicalSchedule h).numNodes 1)) : ℕ :=
  readBitsAt (gsSb h w base)
    (coreStreamCut h cntReg.toFin.val + v.val * ptrBitsOf (canonicalSchedule h))
    (ptrBitsOf (canonicalSchedule h)) w mem

private abbrev gsAltTop (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).NodeSeed 0 :=
  let P := canonicalSchedule h
  extractNodeSeed P 0 (gsSb h w base) (altSeedBaseOffOf P 0) P.cap w mem

private abbrev gsTheta (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed (canonicalSchedule h) :=
  let P := canonicalSchedule h
  extractBridgeSeed P (gsSb h w base) (workBridgeSeedOffOf P) P.cap w mem

private abbrev gsRp (h : ValidRegime U V n R p_min q_min p_max q_max) (w base off : ℕ) :
    RouterEvalParams :=
  mkRouterEvalParams (canonicalSchedule h) 0 w (gsSb h w base) off
    (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap

private abbrev gsOldBal (c : GlobalSampleCtx h) (θ : BridgeSeed (canonicalSchedule h))
    (t1 : ℕ) (u : Fin ((canonicalSchedule h).numNodes 1)) : Prop :=
  let P := canonicalSchedule h
  let Ao := c.st.seeds.primSetAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u
  t1 = 0 ∨ prefBalIneq Ao.card (prefixRoundLoad P θ Ao t1)
    (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1

private abbrev gsCntMatch (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion)
    (gAlt : (canonicalSchedule h).SeedAssignment) (θ : BridgeSeed (canonicalSchedule h))
    (t1 : ℕ) (S : Finset (Fin (canonicalSchedule h).paddedUniv)) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∀ v : Fin (P.numNodes 1), gsCntVal h c.w base cntReg mem v =
    (S.filter fun y => gAlt.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) y = v ∧
      keepKey P θ t1 y).card

/-- Postcondition of `scanFilteredProg` on `c : GlobalSampleCtx h` and counter region `cntReg`. -/
structure ScanFilteredPost (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion) (t1 : ℕ)
    (s₀ : Memory.State) (okOld : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `c.w`-bit word well-formed. -/
  wf : Memory.WellFormed c.w s'
  /-- Writes are confined to `scanFootprint cntReg` on `coreView`. -/
  mod_store : ModifiesStore (scanFootprint cntReg)
    (coreView h c.w base s₀.mem) (coreView h c.w base s'.mem)
  /-- Full-tree `TreeMemRep` is preserved. -/
  tree_rep : TreeMemRep h c.w base c.scheme c.st c.padCard s'.mem
  /-- Alternate level-`0` node seed is unchanged. -/
  alt_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w base).mm.streamBase
    extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s'.mem =
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₀.mem
  /-- Bridge seed in `CoreRegion.bridgeSeed` is unchanged. -/
  bridge_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w base).mm.streamBase
    extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w s'.mem =
      extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w s₀.mem
  /-- Each counter slot `v < N₁` stores the kept `S'` count routed to `v` under `s₀'`. -/
  cnt_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w base).mm.streamBase
    let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₀.mem
    let θ := extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w s₀.mem
    ∀ v : Fin (P.numNodes 1),
      readBitsAt sb (coreStreamCut h cntReg.toFin.val + v.val * ptrBitsOf P)
        (ptrBitsOf P) c.w s'.mem =
        (c.S'.filter fun y => gAlt.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) y = v ∧
          keepKey P θ t1 y).card
  /-- Returned flag is `0` or `1`. -/
  ok_bool : okOld = 0 ∨ okOld = 1
  /-- Returned flag is `1` iff `t1 = 0` or every `Ao u` satisfies `prefBalIneq` at `t1`. -/
  ok_iff :
    let P := canonicalSchedule h
    let θ := extractBridgeSeed P (canonicalTreeLayout h c.w base).mm.streamBase
      (workBridgeSeedOffOf P) P.cap c.w s₀.mem
    okOld = 1 ↔ ∀ u : Fin (P.numNodes 1),
      let Ao := c.st.seeds.primSetAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u
      t1 = 0 ∨ prefBalIneq Ao.card (prefixRoundLoad P θ Ao t1)
        (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1

private abbrev gsGAlt (c : GlobalSampleCtx h) (base : ℕ) (mem : ℕ → ℕ) :
    (canonicalSchedule h).SeedAssignment :=
  replaceSeedRow c.st.seeds 0 fun _ => gsAltTop h c.w base mem

private noncomputable abbrev gsPrefix (c : GlobalSampleCtx h) (k : ℕ) :
    Finset (Fin (canonicalSchedule h).paddedUniv) :=
  ((canonicalSchedule h).paddedDom c.d).filter fun y =>
    (c.st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) y).val < k

private abbrev GsStateOk (c : GlobalSampleCtx h) (base : ℕ) (s₀ : Memory.State)
    (F : StoreFootprint CoreRegion) (mRef : ℕ → ℕ) (t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed c.w t ∧
    ModifiesStore F (coreView h c.w base mRef) (coreView h c.w base t.mem)

private structure GsBase (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion)
    (s₀ : Memory.State) : Prop where
  reg : cntReg = .bucketCnt ∨ cntReg = .rootPref
  fr0 : base + totalSpaceWords h c.w ≤ s₀.frontier
  rep0 : TreeMemRep h c.w base c.scheme c.st c.padCard s₀.mem

private theorem gsHarvestOfCtx (c : GlobalSampleCtx h) {base : ℕ} {s : Memory.State}
    (hfr : base + totalSpaceWords h c.w ≤ s.frontier) (hwf : Memory.WellFormed c.w s)
    (hrep : TreeMemRep h c.w base c.scheme c.st c.padCard s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let hv := canonicalHarvestSubtreeEnv h c.w base
    HarvestSubtreePre c.w (hv, u₁.val) s ∧
    Memory.FramedTriple c.w s (harvestRootSubtreeGenProg (hv, u₁.val))
      (harvestRootSubtreeCost P (P.tableCap 1)) (queryModSet h c.w base)
      (fun len s' => HarvestStagePost h c.w base 1 h1d u₁.val (P.tableCap 1) 1 (P.depth + 1) False
        c.st.seeds u₁ (c.st.seeds.activeAt (P.paddedDom c.d) 1 h1d u₁)
        (fun x => (c.d x).getD ⟨0, P.val_pos⟩) [] s len s' ∧
        ItemWindowFrame h c.w base 0 len s.mem s'.mem) := by
  intro P h1d hv
  have hsr := (treeMemRep_iff_treeStoreRep h c.u_fit.le le_rfl c.scheme c.st s.mem).mp hrep
  obtain ⟨cnts, vals, hpool, _, hsubs⟩ := hsr.forest
  have htc : cnts u₁.val ≤ P.tableCap 1 := (hsubs u₁).rootNode.count_le
  have hload := (c.st.seeds.load_bounds_of_allGoodSeeds c.wf_pad.goodSeeds h1d u₁).2
  obtain ⟨hpre, hft⟩ := harvestRootSubtree_spec (ctx :=
    { u_le := c.u_fit.le, v_lt := c.v_fit, frontier_le := hfr, wf := hwf,
      ready := SeedsAndDescReady.of_treeMemRep hrep, mm_rep := hrep.mmTabRep,
      choose_rep := hrep.chooseRep, subtree_rep := hsubs u₁, pool_rep := hpool,
      tc_le_cnt := le_rfl, row_eq := fun _ _ => rfl,
      root_sem := gsNodeStoreSem c.wf_pad le_rfl h1d u₁ (c.st.nodeDom_one le_rfl h1d u₁)
        (c.st.nodeQuery_one c.scheme le_rfl h1d u₁),
      inner_sem := fun _ h2j hlt v _ => gsNodeStoreSem c.wf_pad (Nat.one_le_of_lt h2j) hlt.le v
        (c.st.nodeDom_inner (Nat.one_le_of_lt h2j) h2j hlt hlt.le v)
        (c.st.nodeQuery_inner c.scheme (Nat.one_le_of_lt h2j) h2j hlt hlt.le v),
      leaf_sem := fun v _ => gsNodeStoreSem c.wf_pad h1d le_rfl v
        (c.st.nodeDom_depth h1d le_rfl v) (c.st.nodeQuery_depth c.scheme h1d le_rfl v),
      sl_bounds := fun x hx => c.wf_pad.storeLvl_bounds x (mem_activeAt_iff.mp hx).1,
      emit_cap := hload.trans (Nat.le_add_right _ _) })
  refine ⟨hpre, hft.mono ?_ fun len s' ⟨hp, hw⟩ => ?_⟩
  · have hm := Nat.mul_le_mul_left (130 + idCompressorCostBound P 1 P.cap) htc
    dsimp only [harvestRootSubtreeCost, harvestRootCost, P] at hm ⊢
    omega
  · obtain ⟨recs, hl, hnk, hnc, htf, hpx, hok⟩ := hp.emitted
    exact ⟨⟨hp.frontier_eq, hp.wf, hp.ready, recs, hl, hnk, hnc, htf, hpx, fun r hr =>
      let ho := hok r hr
      ⟨ho.val_eq, ho.mono_active htc 0, ho.lvl_range, ho.low_eq⟩⟩, hw⟩

private theorem gsScratchToItem {cntReg : CoreRegion} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore gsScratchFp r r') : ModifiesStore (gsItemFp cntReg) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mp hi))) subset_rfl

private theorem gsItemToScan {cntReg : CoreRegion} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore (gsItemFp cntReg) r r') : ModifiesStore (scanFootprint cntReg) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hi).imp id Or.inr)) subset_rfl

private theorem gsScanFp_rep {c : GlobalSampleCtx h} {base : ℕ} {cntReg : CoreRegion}
    {m₀ m : ℕ → ℕ} (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hrep : TreeMemRep h c.w base c.scheme c.st c.padCard m₀)
    (hmod : ModifiesStore (scanFootprint cntReg) (coreView h c.w base m₀) (coreView h c.w base m)) :
    TreeMemRep h c.w base c.scheme c.st c.padCard m ∧
    gsAltTop h c.w base m = gsAltTop h c.w base m₀ ∧
    gsTheta h c.w base m = gsTheta h c.w base m₀ := by
  have hne (rg : CoreRegion) (h1 : rg ≠ .scratch) (h2 : rg ≠ .items)
      (h3 : rg ≠ .bucketCnt) (h4 : rg ≠ .rootPref) : ∀ i, i ∉ (scanFootprint cntReg).bits rg :=
    fun _ hi => (Set.mem_ofPred_eq.mp hi).elim h1 fun ho =>
      ho.elim h2 fun he => hreg.elim (fun hr => h3 (he.trans hr)) (fun hr => h4 (he.trans hr))
  refine ⟨(treeMemRep_of_coreModifies c.u_fit.le hrep hmod (fun _ => Set.notMem_empty _)
      (hne .clmul (by decide) (by decide) (by decide) (by decide)) fun rg _ hi => ?_).1,
    extractAltTop_eq_of_coreModifies h c.u_fit.le hmod
      (hne .altSeeds (by decide) (by decide) (by decide) (by decide)),
    extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hmod
      (hne .bridgeSeed (by decide) (by decide) (by decide) (by decide))⟩
  rcases Set.mem_ofPred_eq.mp hi with rfl | rfl | rfl
  · exact Set.mem_ofPred_eq.mpr (by decide)
  · exact Set.mem_ofPred_eq.mpr (by decide)
  · rcases hreg with rfl | rfl <;> exact Set.mem_ofPred_eq.mpr (by decide)

private theorem gsCnt_eq_of_mod {w base : ℕ} {cntReg : CoreRegion} {F : StoreFootprint CoreRegion}
    {m m' : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hout : ∀ i, i ∉ F.bits cntReg) (v : Fin ((canonicalSchedule h).numNodes 1)) :
    gsCntVal h w base cntReg m' v = gsCntVal h w base cntReg m v := by
  obtain ⟨hhi, _⟩ := canonical_cntRegion_valid (s := ⟨m, base + totalSpaceWords h w⟩)
    h hU le_rfl hreg
  have hpbw := (canonical_ptrBits_bounds h hU).2
  have hslot := mul_add_le_of_lt (s := ptrBitsOf (canonicalSchedule h)) v.isLt
  exact readBitsAt_eq_of_coreView h cntReg hmod hpbw (Nat.le_add_right _ _) (by omega)
    (fun _ _ => hout _)

private theorem gsCnt_of_scratch {w base : ℕ} {cntReg : CoreRegion} {m m' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hmod : ModifiesStore gsScratchFp (coreView h w base m) (coreView h w base m'))
    (v : Fin ((canonicalSchedule h).numNodes 1)) :
    gsCntVal h w base cntReg m' v = gsCntVal h w base cntReg m v :=
  gsCnt_eq_of_mod hU hreg hmod (fun _ hi => by
    have he := Set.mem_ofPred_eq.mp hi
    rcases hreg with rfl | rfl <;> exact absurd he (by decide)) v

private theorem gsFitsOfLeN (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w val : ℕ} (hU : U ≤ 2 ^ w) (hval : val ≤ n) : Fits w val := by
  have ⟨h2n, hn⟩ := And.intro h.two_mul_n_le_univ h.two_le_n
  exact show val < 2 ^ w by omega

private theorem gsFitsNodeOne {w : ℕ} (hU : U ≤ 2 ^ w)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Fits w u.val :=
  gsFitsOfLeN h hU (u.isLt.le.trans
    (canonical_numNodes_le_n h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)))

private theorem gsCntSlot_spec {w base val : ℕ} {cntReg : CoreRegion} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (v : Fin ((canonicalSchedule h).numNodes 1)) (hval : val ≤ n) :
    let P := canonicalSchedule h
    let cOff := coreStreamCut h cntReg.toFin.val + v.val * ptrBitsOf P
    let acc : BitAccess := ⟨gsSb h w base, cOff, ptrBitsOf P, w⟩
    Fits w cOff ∧ Fits w val ∧ BitAccessPre w acc s ∧
    Memory.FramedTriple w s (readBitsAtGenProg acc) 2 ∅
      (fun r t => r = gsCntVal h w base cntReg s.mem v ∧ t = s) ∧
    Memory.FramedTriple w s (writeBitsAtGenProg (acc, val)) 4 (queryModSet h w base)
      (fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        ModifiesStore (gsItemFp cntReg) (coreView h w base s.mem) (coreView h w base t.mem) ∧
        ∀ u : Fin (P.numNodes 1), gsCntVal h w base cntReg t.mem u =
          if u = v then val else gsCntVal h w base cntReg s.mem u) := by
  intro P cOff acc
  obtain ⟨hhi0, hcv⟩ := canonical_cntRegion_valid h hU hfr hreg
  have hhi : coreStreamCut h cntReg.toFin.val + P.numNodes 1 * ptrBitsOf P ≤
      coreStreamCut h (cntReg.toFin.val + 1) := hhi0
  obtain ⟨_, hw, hpbw, hpos, hfr_fbo, hfc, _⟩ := hcv.step_bounds v.isLt
  have hval_lt : val < 2 ^ ptrBitsOf P := by
    have ⟨hcap, hpow⟩ : P.cap = n ∧ P.cap + 2 ≤ 2 ^ ptrBitsOf P :=
      ⟨canonicalSchedule_cap h, Nat.le_pow_clog Nat.one_lt_two _⟩
    omega
  have hslot : v.val * ptrBitsOf P + ptrBitsOf P ≤ P.numNodes 1 * ptrBitsOf P :=
    mul_add_le_of_lt (s := ptrBitsOf P) v.isLt
  have hwr := writeBitsAtGenProg_framedTriple (w := w) (a := acc) (val := val) rfl hpbw hpos hwf
    hfr_fbo
  refine ⟨hfc, gsFitsOfLeN h hU hval, ⟨forestBitOffOf P, rfl, hw, hpbw, hpos, hfr_fbo⟩,
    readBitsAtGenProg_framedTriple (w := w) rfl hw hpos hfr_fbo,
    (hwr.frame_mono Set.subset_union_right).mono le_rfl fun _ t ht => ?_⟩
  subst ht
  refine ⟨rfl, hwf.writeBitsAt hpbw val,
    coreModifies_of_region_slice (a := cOff) (b := cOff + ptrBitsOf P) h (gsItemFp cntReg) cntReg
      (fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl))
      ⟨le_rfl, fun _ _ ha => writeBitsAt_outside hw hpos s.mem val fun hs => ha (Or.inr hs)⟩
      hfr (Nat.le_add_right _ _) (by omega) (fun _ _ _ => Set.mem_ofPred_eq.mpr (Or.inr rfl))
      (fun _ ho => readBitsAt_writeBitsAt_of_disjoint hw ho.symm s.mem val), fun u => ?_⟩
  by_cases huv : u = v
  · rw [huv, ite_eq_left rfl]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval_lt
  · rw [ite_eq_right huv]
    refine readBitsAt_writeBitsAt_of_disjoint hw ?_ s.mem val
    dsimp only [acc, cOff, P]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · have := mul_add_le_of_lt (s := ptrBitsOf (canonicalSchedule h)) hlt
      exact Or.inr (by omega)
    · have := mul_add_le_of_lt (s := ptrBitsOf (canonicalSchedule h)) hgt
      exact Or.inl (by omega)

private theorem gsEvalKeep_spec {w base t1 : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (htab : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tp := canonicalBridgeTriParams h w base
    let z := (prim1ToRouterRight P (prim1OfPaddedKey P x)).val
    GsEvalKeepPre w ((tp, z), t1) s ∧
    Memory.FramedTriple w s (gsEvalKeepProg ((tp, z), t1)) (bridgeEvalCost P)
      (Set.Ico base (base + scratchWords P w)) fun k t =>
        k = (if keepKey P (gsTheta h w base s.mem) t1 x then 1 else 0) ∧
        t.frontier = s.frontier ∧ Memory.WellFormed w t := by
  intro P tp z
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  let zf := prim1ToRouterRight P (prim1OfPaddedKey P x)
  have hfr_fbo := canonical_forest_frontier hfr
  have hvp := canonical_bridgeTriParamsValid h hU hfr_fbo (hfr_fbo.trans_lt hwf.frontier_fits)
  obtain ⟨hdegU, hsub⟩ := canonical_bridgeTri_deg_and_scratch h w base
  have hR0 : 2 * P.routerRightUniv 0 < U := two_mul_routerRightUniv_zero_lt_univ h
  have hz_lt := zf.isLt
  have hz_fit : Fits w zf.val := show zf.val < 2 ^ w by omega
  have hz_deg : zf.val < 2 ^ (2 * 3 ^ t) := hz_lt.trans_le (le_two_pow_trinomialDeg _ _)
  have hfit_deg : Fits w (2 * 3 ^ t) := hdegU.trans_le hU
  refine ⟨⟨hvp.w_pos, fun _ => ⟨forestBitOffOf P, t, hvp, htab, hz_fit, hz_deg, hfit_deg⟩⟩, ?_⟩
  dsimp only [gsEvalKeepProg]
  by_cases ht : t1 = 0
  · rw [ite_eq_left ht]
    exact Memory.FramedTriple.pure ⟨by rw [ite_eq_left (Or.inl ht)], rfl, hwf⟩
  · rw [ite_eq_right ht]
    refine ((evalTrinomialGenProg_framedTriple hvp hwf htab hz_fit hz_deg hfit_deg).call
      (c₂ := 0) hsub fun r s' ⟨hr, hfr', hwf'⟩ _ => ?_).mono (Nat.add_zero _).le fun _ _ hx => hx
    have hbr : r = (bridgeRound P (gsTheta h w base s.mem) (prim1OfPaddedKey P x)).val := hr
    by_cases hlt : r < t1
    · rw [ite_eq_left hlt]
      exact Memory.FramedTriple.pure ⟨by rw [ite_eq_left (Or.inr (hbr.symm.trans_lt hlt))],
        hfr', hwf'⟩
    · rw [ite_eq_right hlt]
      exact Memory.FramedTriple.pure
        ⟨by rw [ite_eq_right fun hk => Or.elim hk ht fun hl => hlt (hbr.trans_lt hl)], hfr', hwf'⟩

private theorem gsRouterZero_spec {w base off : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (htab : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hbd : off + (canonicalSchedule h).routerSeedBits 0 ≤ forestBitOffOf (canonicalSchedule h))
    (z : Fin ((canonicalSchedule h).routerRightUniv 0)) :
    let P := canonicalSchedule h
    let rp := gsRp h w base off
    RouterRoundPre w (rp, z.val) s ∧
    Memory.FramedTriple w s (routerRoundGenProg (rp, z.val)) (routerRoundCostBound P 0 P.cap)
      (Set.Ico base (base + scratchWords P w)) fun r t =>
        r = (P.routerRound 0 (extractRouterSeed P 0 (gsSb h w base) off P.cap w s.mem) z).val ∧
        Fits w r ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t := by
  intro P rp
  have ⟨hR0, hz_lt⟩ : 2 * P.routerRightUniv 0 < U ∧ z.val < P.routerRightUniv 0 :=
    ⟨two_mul_routerRightUniv_zero_lt_univ h, z.isLt⟩
  have hB : 2 ^ P.branchBits 0 = P.numNodes 1 :=
    (Nat.one_mul (P.branchFactor 0)).symm.trans (P.numNodes_succ 0).symm
  have hrdy := canonical_seedEvalReady_forest h hU hfr htab
  have h0d : 0 < P.depth := Nat.zero_lt_two.trans_le P.two_le_depth
  obtain ⟨hp, hft⟩ := routerRoundProg_spec hrdy hwf h0d hbd z (show z.val < 2 ^ w by omega)
  exact ⟨hp, (hft.frame_mono (routerScratch_sub_Ico (off := off) hrdy h0d)).mono le_rfl
    fun r _ ⟨hr, hfr', hwf', _⟩ =>
      ⟨hr, gsFitsNodeOne hU ⟨r, (hr.trans_lt (Fin.isLt _)).trans_eq hB⟩, hfr', hwf'⟩⟩

private theorem gsSeedZeroBounds (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    seedBaseOffOf P 0 + P.routerSeedBits 0 ≤ forestBitOffOf P ∧
    altSeedBaseOffOf P 0 + P.routerSeedBits 0 ≤ forestBitOffOf P := by
  intro P
  obtain ⟨hs0, ha0⟩ := seedBaseOffOf_add_nodeHashSeedBits_le P (Nat.zero_le _) (P.numNodes_pos 0)
  simp only [Nat.zero_mul, Nat.add_zero] at hs0 ha0
  exact ⟨hs0.trans (coreStreamCut_mono h (by decide : 5 ≤ 23)),
    ha0.trans (coreStreamCut_mono h (by decide : 6 ≤ 23))⟩

private theorem gsSetAltRp (w base : ℕ) :
    setRouterBitOff (gsRp h w base (seedBaseOffOf (canonicalSchedule h) 0))
      (altSeedRegionOffOf (canonicalSchedule h)) =
      gsRp h w base (altSeedBaseOffOf (canonicalSchedule h) 0) := by
  simp only [altSeedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  rfl

private theorem gsScratchMod {w base : ℕ} {s s' : Memory.State}
    (hm : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w)) s s')
    (hfr : base + totalSpaceWords h w ≤ s.frontier) :
    ModifiesStore gsScratchFp (coreView h w base s.mem) (coreView h w base s'.mem) :=
  coreModifies_of_scratch h gsScratchFp (fun _ => Set.mem_ofPred_eq.mpr rfl) hm hfr

variable {c : GlobalSampleCtx h} {base t1 : ℕ} {cntReg : CoreRegion} {s₀ : Memory.State}

private abbrev gsCanItemEnv (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion)
    (u1 t1 : ℕ) : ScanItemEnv :=
  let P := canonicalSchedule h
  ⟨canonicalItemBuf h c.w base, canonicalBridgeTriParams h c.w base,
    gsRp h c.w base (seedBaseOffOf P 0), altSeedRegionOffOf P,
    coreStreamCut h cntReg.toFin.val, ptrBitsOf P, P.idBits 1, u1, t1⟩

private abbrev gsCnt0 (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion)
    (s₀ : Memory.State) (t1 : ℕ) (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (mem : ℕ → ℕ) : Prop :=
  gsCntMatch c base cntReg (gsGAlt c base s₀.mem) (gsTheta h c.w base s₀.mem) t1 S mem

private theorem gsItemKeep_spec {sH t : Memory.State} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {seen : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {x : Fin (canonicalSchedule h).paddedUniv} {pfOld : ℕ}
    (hb : GsBase c base cntReg s₀)
    (hmodH : ModifiesStore (scanFootprint cntReg) (coreView h c.w base s₀.mem)
      (coreView h c.w base sH.mem))
    (hst : GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t)
    (hcnt : gsCnt0 c base cntReg s₀ t1 seen t.mem)
    (hxu : c.st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) x = u₁)
    (hxs : x ∉ seen) (hcard : (insert x seen).card ≤ n) (hpf : pfOld + 1 ≤ n)
    (hkeep : keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1 x) :
    let P := canonicalSchedule h
    let e := gsCanItemEnv c base cntReg u₁.val t1
    let z := (prim1ToRouterRight P (prim1OfPaddedKey P x)).val
    GsScanItemKeepPre c.w e z pfOld t ∧
    Memory.FramedTriple c.w t (gsItemKeepProg e z pfOld)
      (2 * routerRoundCostBound P 0 P.cap + 6) (queryModSet h c.w base) fun r t' =>
        r = pfOld + 1 ∧ GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t' ∧
        gsCnt0 c base cntReg s₀ t1 (insert x seen) t'.mem := by
  intro P e z
  obtain ⟨hfrt, hwft, hmodt⟩ := hst
  let h1d := Nat.one_le_of_lt P.two_le_depth
  let zf := prim1ToRouterRight P (prim1OfPaddedKey P x)
  obtain ⟨hs0_bd, ha0_bd⟩ := gsSeedZeroBounds h
  obtain ⟨hrept, _, _⟩ := gsScanFp_rep hb.reg hb.rep0 (hmodH.trans (gsItemToScan hmodt))
  have hfr_t := hb.fr0.trans_eq hfrt.symm
  obtain ⟨hr0_p, hr0_ft⟩ := gsRouterZero_spec c.u_fit.le hfr_t hwft hrept.clmulRep hs0_bd zf
  obtain ⟨h0, t1s, hr_0, hs_0, h0_eq, hm0, hh0, h0_fit, hfr1, hwf1⟩ := hr0_ft.exists_eq
  have hsc0 := gsScratchMod hm0 hfr_t
  have hmod1 := hmodt.trans (gsScratchToItem hsc0)
  obtain ⟨hrep1, halt1, _⟩ := gsScanFp_rep hb.reg hb.rep0 (hmodH.trans (gsItemToScan hmod1))
  have hfr_1 := hfr_t.trans_eq hfr1.symm
  obtain ⟨hr1_p, hr1_ft⟩ := gsRouterZero_spec c.u_fit.le hfr_1 hwf1 hrep1.clmulRep ha0_bd zf
  obtain ⟨h1, t2s, hr_1, hs_1, h1_eq, hm1, hh1, _, hfr2, hwf2⟩ := hr1_ft.exists_eq
  have hsc1 := gsScratchMod hm1 hfr_1
  have hmod2 := hmod1.trans (gsScratchToItem hsc1)
  have hcnt2 : ∀ u, gsCntVal h c.w base cntReg t2s.mem u = gsCntVal h c.w base cntReg t.mem u :=
    fun u => (gsCnt_of_scratch c.u_fit.le hb.reg hsc1 u).trans
      (gsCnt_of_scratch c.u_fit.le hb.reg hsc0 u)
  let v := (gsGAlt c base s₀.mem).nodeAt 1 h1d x
  have hv_eq : (u₁.val ^^^ h0) ^^^ h1 = v.val := by
    have hrr := reroute_nodeAt_one_eq P c.st.seeds (gsGAlt c base s₀.mem) h1d x
    dsimp only [v, gsGAlt] at hrr ⊢
    rw [hxu, hrept.topSeedRep, replaceSeedRow_seed_self, ← halt1] at hrr
    rw [hh0, hh1, ← halt1]
    exact hrr
  let cur := gsCntVal h c.w base cntReg t2s.mem v
  have hcur_eq : cur + 1 = ((insert x seen).filter fun y =>
      (gsGAlt c base s₀.mem).nodeAt 1 h1d y = v ∧
        keepKey P (gsTheta h c.w base s₀.mem) t1 y).card := by
    rw [gsCardFilterInsert hxs, ite_eq_left ⟨rfl, hkeep⟩, ← hcnt v, ← hcnt2 v]
  obtain ⟨hfc, hfcur, hba, hrd_ft, hwr_ft⟩ := gsCntSlot_spec c.u_fit.le (hfr_1.trans_eq hfr2.symm)
    hwf2 hb.reg v (hcur_eq.trans_le ((Finset.card_filter_le _ _).trans hcard))
  have hset := gsSetAltRp (h := h) c.w base
  refine ⟨?_, ?_⟩
  · dsimp only [zf, P] at hr_0 hs_0 hr_1 hs_1
    dsimp only [GsScanItemKeepPre, e, gsCanItemEnv, z, P]
    rw [hset, hr_0, hs_0, hr_1, hs_1, hv_eq, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg]
    exact ⟨hr0_p, hr1_p, Nat.xor_lt_two_pow (gsFitsNodeOne c.u_fit.le u₁) h0_fit,
      gsFitsNodeOne c.u_fit.le v, hfc, hba, hba, hfcur, gsFitsOfLeN h c.u_fit.le hpf⟩
  · dsimp only [gsItemKeepProg, e, gsCanItemEnv]
    rw [hset]
    refine (h0_eq.call_eq Set.subset_union_left
      (h1_eq.call_eq (c₂ := 6) Set.subset_union_left ?_)).mono (by
        dsimp only [P]
        omega) fun _ _ hx => hx
    rw [hv_eq]
    refine hrd_ft.call_eq (c₂ := 4) (Set.empty_subset _) ?_
    refine hwr_ft.call (c₂ := 0) subset_rfl fun _ t' ⟨hfr3, hwf3, hm3, hcu⟩ _ =>
      Memory.FramedTriple.pure
        ⟨rfl, ⟨hfr3.trans (hfr2.trans (hfr1.trans hfrt)), hwf3, hmod2.trans hm3⟩, fun u => ?_⟩
    rw [hcu u, gsCardFilterInsert hxs]
    by_cases huv : u = v
    · rw [huv, ite_eq_left rfl, ite_eq_left ⟨rfl, hkeep⟩, ← hcnt v, ← hcnt2 v]
    · rw [ite_eq_right huv, ite_eq_right fun hc => huv hc.1.symm, hcnt2 u, hcnt u]

private theorem gsReadItemPair {sH t : Memory.State} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))} {k : ℕ} (hk : k < recs.length)
    (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hpx : EmitPrefixOk h c.w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      c.st.seeds u₁ sH.mem recs)
    (hlen_cap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hmodt : ModifiesStore (gsItemFp cntReg) (coreView h c.w base sH.mem)
      (coreView h c.w base t.mem)) :
    let P := canonicalSchedule h
    let b := workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1)
    let p := prim1OfPaddedKey P (recs[k]'hk).key
    b + 2 * descFieldBits P ≤ forestBitOffOf P ∧
    readBitsAt (gsSb h c.w base) b (descFieldBits P) c.w t.mem = primXL p ∧
    readBitsAt (gsSb h c.w base) (b + descFieldBits P) (descFieldBits P) c.w t.mem = primXR p := by
  intro P b p
  have hpf := canonical_preForest_ctx h c.u_fit.le
  have hib := canonical_harvestItemBounds h c.w base
  have hlen' : recs.length ≤ workMaxSubtreeItems P := hlen_cap
  have hbd_it : b + 2 * descFieldBits P ≤ workBucketCntOffOf P := by
    have h1 := hib.done_le_succ k
    have h2 := hib.slot_le_bucket (show k + 1 ≤ workMaxSubtreeItems P by omega)
    dsimp only [itemDoneBitOff, itemSlotBitOff, canonicalItemBuf, b, P] at h1 h2 ⊢
    omega
  have hno_it : ∀ j, j ∉ (gsItemFp cntReg).bits .items := fun _ hi =>
    (Set.mem_ofPred_eq.mp hi).elim (by decide) fun he => by
      rcases hreg with rfl | rfl <;> exact absurd he (by decide)
  have hpc := primCoordAt_one_snd_eq c.st.seeds (Nat.one_le_of_lt P.two_le_depth) (recs[k]'hk).key
  exact ⟨hbd_it.trans hib.bucket_le_forest,
    (readBitsAt_eq_of_coreView h .items hmodt hpf.fb_le_w (Nat.le_add_right _ _)
      (show b + descFieldBits P ≤ workBucketCntOffOf P by omega) (fun _ _ => hno_it _)).trans
      ((congrArg ItemTuple.f0 (hpx k hk).tuple_eq).trans (congrArg primXL hpc)),
    (readBitsAt_eq_of_coreView h .items hmodt hpf.fb_le_w
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show b + descFieldBits P + descFieldBits P ≤ workBucketCntOffOf P by omega)
      (fun _ _ => hno_it _)).trans
      ((congrArg ItemTuple.f1 (hpx k hk).tuple_eq).trans (congrArg primXR hpc))⟩

private theorem gsItemBranch_spec {sH tk : Memory.State}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {seen : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {x : Fin (canonicalSchedule h).paddedUniv} {kp pf : ℕ}
    (hb : GsBase c base cntReg s₀)
    (hmodH : ModifiesStore (scanFootprint cntReg) (coreView h c.w base s₀.mem)
      (coreView h c.w base sH.mem))
    (hstk : GsStateOk c base s₀ (gsItemFp cntReg) sH.mem tk)
    (hcntk : gsCnt0 c base cntReg s₀ t1 seen tk.mem)
    (hxu : c.st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) x = u₁)
    (hxs : x ∉ seen) (hcard : (insert x seen).card ≤ n) (hpf_le : pf ≤ seen.card)
    (hkp_v : kp = if keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1 x
      then 1 else 0) :
    let P := canonicalSchedule h
    let e := gsCanItemEnv c base cntReg u₁.val t1
    let z := (prim1ToRouterRight P (prim1OfPaddedKey P x)).val
    (kp = 1 → GsScanItemKeepPre c.w e z pf tk) ∧
    Memory.FramedTriple c.w tk (if kp = 1 then gsItemKeepProg e z pf else pure pf)
      (2 * routerRoundCostBound P 0 P.cap + 6) (queryModSet h c.w base) fun pf' t' =>
        GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t' ∧
        pf' = (if keepKey P (gsTheta h c.w base s₀.mem) t1 x then pf + 1 else pf) ∧
        gsCnt0 c base cntReg s₀ t1 (insert x seen) t'.mem := by
  intro P e z
  by_cases hkeep : keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1 x
  · rw [ite_eq_left hkeep] at hkp_v
    rw [hkp_v, ite_eq_left rfl]
    have hpf1 : pf + 1 ≤ n :=
      ((Nat.add_le_add_right hpf_le 1).trans_eq (Finset.card_insert_of_notMem hxs).symm).trans hcard
    obtain ⟨hkp', hft'⟩ := gsItemKeep_spec hb hmodH hstk hcntk hxu hxs hcard hpf1 hkeep
    exact ⟨fun _ => hkp', hft'.mono le_rfl fun _ _ ⟨hr, hs', hc⟩ =>
      ⟨hs', hr.trans (ite_eq_left hkeep).symm, hc⟩⟩
  · rw [ite_eq_right hkeep] at hkp_v
    rw [hkp_v, ite_eq_right Nat.zero_ne_one]
    refine ⟨fun h01 => absurd h01 Nat.zero_ne_one, Memory.FramedTriple.pure
      ⟨hstk, (ite_eq_right hkeep).symm, fun u => ?_⟩⟩
    rw [gsCardFilterInsert hxs, ite_eq_right fun hc => hkeep hc.2]
    exact hcntk u

private theorem gsScanItemStep_spec {sH t : Memory.State}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))}
    {seen : Finset (Fin (canonicalSchedule h).paddedUniv)} {k pf : ℕ} (hk : k < recs.length)
    (hb : GsBase c base cntReg s₀)
    (hmodH : ModifiesStore (scanFootprint cntReg) (coreView h c.w base s₀.mem)
      (coreView h c.w base sH.mem))
    (hpx : EmitPrefixOk h c.w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      c.st.seeds u₁ sH.mem recs)
    (hlen_cap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hst : GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t)
    (hcnt : gsCnt0 c base cntReg s₀ t1 seen t.mem)
    (hxs : (recs[k]'hk).key ∉ seen) (hcard : (insert (recs[k]'hk).key seen).card ≤ n)
    (hpf_le : pf ≤ seen.card) :
    let P := canonicalSchedule h
    let x := (recs[k]'hk).key
    let e := gsCanItemEnv c base cntReg u₁.val t1
    GsScanItemStepPre c.w ((e, k), pf) t ∧
    Memory.FramedTriple c.w t (gsScanItemStepProg ((e, k), pf)) (scanItemCost P)
      (queryModSet h c.w base) fun pf' t' =>
        GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t' ∧
        pf' = (if keepKey P (gsTheta h c.w base s₀.mem) t1 x then pf + 1 else pf) ∧
        gsCnt0 c base cntReg s₀ t1 (insert x seen) t'.mem := by
  intro P x e
  obtain ⟨hfrt, hwft, hmodt⟩ := hst
  have hpf := canonical_preForest_ctx h c.u_fit.le
  have ⟨hfb_pos, hfbo_lt⟩ : 1 ≤ descFieldBits P ∧ forestBitOffOf P < 2 ^ c.w :=
    ⟨hpf.fb_pos, hpf.fit_fbo⟩
  have hfr_t := hb.fr0.trans_eq hfrt.symm
  have hfr_fbo := canonical_forest_frontier hfr_t
  obtain ⟨hbd0, hf0, hf1⟩ := gsReadItemPair hk hb.reg hpx hlen_cap hmodt
  let b := workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1)
  have hbd : b + 2 * descFieldBits P ≤ forestBitOffOf P := hbd0
  have ⟨hb0, hb1⟩ : b < forestBitOffOf P ∧ b + descFieldBits P < forestBitOffOf P :=
    ⟨by omega, by omega⟩
  dsimp only [gsSb] at hf0 hf1
  let z := (prim1ToRouterRight P (prim1OfPaddedKey P x)).val
  have hz_eq : primXL (prim1OfPaddedKey (canonicalSchedule h) (recs[k]'hk).key) +
      (primXR (prim1OfPaddedKey (canonicalSchedule h) (recs[k]'hk).key) <<<
        (canonicalSchedule h).idBits 1) = z :=
    (val_prim1ToRouterRight_eq P (prim1OfPaddedKey P x)).symm
  have ⟨hR0, hU⟩ : 2 * P.routerRightUniv 0 < U ∧ U < 2 ^ c.w :=
    ⟨two_mul_routerRightUniv_zero_lt_univ h, c.u_fit⟩
  have hz_lt := (prim1ToRouterRight P (prim1OfPaddedKey P x)).isLt
  obtain ⟨hrept, _, hθt⟩ := gsScanFp_rep hb.reg hb.rep0 (hmodH.trans (gsItemToScan hmodt))
  obtain ⟨hk_p, hk_ft⟩ := gsEvalKeep_spec (t1 := t1) c.u_fit.le hfr_t hwft hrept.clmulRep x
  obtain ⟨kp, tk, hr_k, hs_k, hk_eq, hmk, hkp_v, hfrk, hwfk⟩ := hk_ft.exists_eq
  rw [hθt] at hkp_v
  have hsck := gsScratchMod hmk hfr_t
  have hmodk := hmodt.trans (gsScratchToItem hsck)
  have hcntk : gsCnt0 c base cntReg s₀ t1 seen tk.mem :=
    fun u => (gsCnt_of_scratch c.u_fit.le hb.reg hsck u).trans (hcnt u)
  obtain ⟨hbr_p, hbr_ft⟩ := gsItemBranch_spec hb hmodH ⟨hfrk.trans hfrt, hwfk, hmodk⟩ hcntk
    (hpx k hk).node_eq hxs hcard hpf_le hkp_v
  refine ⟨?_, ?_⟩
  · dsimp only [GsScanItemStepPre, e, gsCanItemEnv, canonicalItemBuf]
    rw [clientState_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, clientResult_readBitsAtGenProg, hf0, hf1, hz_eq]
    dsimp only [z, P]
    dsimp only [x] at hr_k hs_k ⊢
    rw [hr_k, hs_k]
    exact ⟨hpf.w_pos, hb1.trans hfbo_lt,
      ⟨forestBitOffOf P, rfl, hpf.w_pos, hpf.fb_le_w, hb0, hfr_fbo⟩,
      ⟨forestBitOffOf P, rfl, hpf.w_pos, hpf.fb_le_w, hb1, hfr_fbo⟩,
      show (prim1ToRouterRight P (prim1OfPaddedKey P x)).val < 2 ^ c.w by omega, hk_p, hbr_p⟩
  · dsimp only [gsScanItemStepProg, e, gsCanItemEnv, canonicalItemBuf]
    refine (readBitsAtGenProg_framedTriple_bind hpf.w_pos _ _ _ hb0 hfr_fbo
      (readBitsAtGenProg_framedTriple_bind
        (c₂ := bridgeEvalCost P + (2 * routerRoundCostBound P 0 P.cap + 6))
        hpf.w_pos _ _ _ hb1 hfr_fbo ?_)).mono
      (by
        dsimp only [scanItemCost]
        omega) fun _ _ hx => hx
    rw [hf0, hf1, hz_eq]
    exact hk_eq.call_eq Set.subset_union_left hbr_ft

private theorem gsScanItems_spec {sH : Memory.State} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))} (hb : GsBase c base cntReg s₀)
    (hsH : GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem sH)
    (hnk : (recs.map (·.key)).Nodup)
    (htf : (recs.map (·.key)).toFinset =
      c.st.seeds.activeAt ((canonicalSchedule h).paddedDom c.d) 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
    (hpx : EmitPrefixOk h c.w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      c.st.seeds u₁ sH.mem recs)
    (hlen_cap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hcntH : gsCnt0 c base cntReg s₀ t1 (gsPrefix c u₁.val) sH.mem) :
    let P := canonicalSchedule h
    let e := gsCanItemEnv c base cntReg u₁.val t1
    forRangeFoldSafe gsScanItemStepProg GsScanItemStepPre c.w e recs.length 0 sH ∧
    Memory.FramedTriple c.w sH (forRangeFoldProg gsScanItemStepProg e recs.length 0)
      (scanItemCost P * recs.length) (queryModSet h c.w base) fun pf t =>
        GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem t ∧
        pf = ((c.st.seeds.activeAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u₁).filter
          (keepKey P (gsTheta h c.w base s₀.mem) t1)).card ∧
        gsCnt0 c base cntReg s₀ t1 (gsPrefix c (u₁.val + 1)) t.mem := by
  intro P e
  obtain ⟨hfrH, hwfH, hmodH⟩ := hsH
  obtain ⟨_, hS_hi⟩ := c.wf_pad.goodSeeds.1
  have hS_le : (P.paddedDom c.d).card ≤ n := hS_hi.trans_eq (canonicalSchedule_cap h)
  let ks := recs.map (·.key)
  let seen (k : ℕ) := gsPrefix c u₁.val ∪ (ks.take k).toFinset
  have hks_len : ks.length = recs.length := List.length_map _
  have hseen_sub (k : ℕ) : seen k ⊆ P.paddedDom c.d := fun y hy =>
    (Finset.mem_union.mp hy).elim (fun hp => (Finset.mem_filter.mp hp).1) fun hk =>
      (mem_activeAt_iff.mp (Eq.mp (congrArg (y ∈ ·) htf) (List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp hk))))).1
  refine forRangeFoldProg_framed
    (fun k pf t => GsStateOk c base s₀ (gsItemFp cntReg) sH.mem t ∧
      pf = ((ks.take k).toFinset.filter (keepKey P (gsTheta h c.w base s₀.mem) t1)).card ∧
      gsCnt0 c base cntReg s₀ t1 (seen k) t.mem)
    ⟨⟨hfrH, hwfH, ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩⟩,
      by simp only [List.take_zero, List.toFinset_nil, Finset.filter_empty, Finset.card_empty],
      by simpa only [seen, List.take_zero, List.toFinset_nil, Finset.union_empty] using hcntH⟩
    (fun k hk pf t ⟨hst, hpf_eq, hcnt⟩ _ => ?_)
    (fun pf t ⟨⟨hfrt, hwft, hmodt⟩, hpf_eq, hcnt⟩ _ => ?_)
  · have hkk : k < ks.length := hk.trans_eq hks_len.symm
    have hxk : ks[k]'hkk = (recs[k]'hk).key := List.getElem_map ..
    have htake : (ks.take (k + 1)).toFinset = insert (recs[k]'hk).key (ks.take k).toFinset := by
      rw [List.take_succ_eq_append_getElem hkk, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, Finset.union_insert, Finset.union_empty, hxk]
    have hx_nt : (recs[k]'hk).key ∉ (ks.take k).toFinset := fun hm =>
      List.Pairwise.rel_of_mem_take_of_mem_drop (l := ks) (R := (· ≠ ·)) hnk
        (List.mem_toFinset.mp hm) (by
          rw [List.drop_eq_getElem_cons hkk, hxk]
          exact List.mem_cons_self) rfl
    have hx_ns : (recs[k]'hk).key ∉ seen k := fun hm => (Finset.mem_union.mp hm).elim
      (fun hp => Nat.lt_irrefl u₁.val ((congrArg Fin.val (hpx k hk).node_eq).symm.trans_lt
        (Finset.mem_filter.mp hp).2)) hx_nt
    have hseen_s : seen (k + 1) = insert (recs[k]'hk).key (seen k) := by
      dsimp only [seen]
      rw [htake, Finset.union_insert]
    have hcard : (insert (recs[k]'hk).key (seen k)).card ≤ n :=
      (congrArg Finset.card hseen_s).symm.trans_le
        ((Finset.card_le_card (hseen_sub (k + 1))).trans hS_le)
    obtain ⟨hp, hft⟩ := gsScanItemStep_spec hk hb hmodH hpx hlen_cap hst hcnt hx_ns hcard
      (hpf_eq.trans_le ((Finset.card_filter_le _ _).trans
        (Finset.card_le_card Finset.subset_union_right)))
    exact ⟨hp, hft.mono le_rfl fun _ _ ⟨hs', hpf', hc⟩ => ⟨hs', by
      rw [hpf', htake, gsCardFilterInsert hx_nt, hpf_eq], by rwa [hseen_s]⟩⟩
  · have htk : (ks.take recs.length).toFinset =
        c.st.seeds.activeAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u₁ := by
      rw [← hks_len, List.take_length]
      exact htf
    have hse : seen recs.length = gsPrefix c (u₁.val + 1) := by
      dsimp only [seen, gsPrefix]
      rw [htk]
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, mem_activeAt_iff]
      exact ⟨fun hy => hy.elim (fun ⟨hs, hl⟩ => ⟨hs, Nat.lt_succ_of_lt hl⟩)
          (fun ⟨hs, he⟩ => ⟨hs, (congrArg Fin.val he).trans_lt (Nat.lt_succ_self _)⟩),
        fun ⟨hs, hl⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hl).elim
          (fun hlt => Or.inl ⟨hs, hlt⟩) (fun he => Or.inr ⟨hs, Fin.ext he⟩)⟩
    exact ⟨⟨hfrt, hwft, hmodH.trans (gsItemToScan hmodt)⟩, by rwa [← htk], by rwa [← hse]⟩

private theorem gsOldBal_iff (u₁ : Fin ((canonicalSchedule h).numNodes 1)) {len pf : ℕ}
    (hlen : len = (c.st.seeds.activeAt ((canonicalSchedule h).paddedDom c.d) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card)
    (hpf : pf = ((c.st.seeds.activeAt ((canonicalSchedule h).paddedDom c.d) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).filter
        (keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1)).card) :
    let P := canonicalSchedule h
    (t1 = 0 ∨ prefBalIneq len pf (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1) ↔
      gsOldBal c (gsTheta h c.w base s₀.mem) t1 u₁ := by
  dsimp only [gsOldBal]
  by_cases ht0 : t1 = 0
  · simp only [ht0, true_or]
  · have hAo := (c.st.seeds.card_primSetAt_eq c.wf_pad.goodSeeds
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).trans hlen.symm
    have hpfAo : prefixRoundLoad (canonicalSchedule h) (gsTheta h c.w base s₀.mem)
        (c.st.seeds.primSetAt ((canonicalSchedule h).paddedDom c.d) 1
          (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁) t1 = pf := by
      rw [prefixRoundLoad, card_primSetAt_one_filter_eq, hpf]
      congr 1
      ext y
      simp only [Finset.mem_filter, mem_activeAt_iff, keepKey, ht0, false_or, and_assoc]
    rw [hAo, hpfAo]

private abbrev GsRootInv (c : GlobalSampleCtx h) (base : ℕ) (cntReg : CoreRegion)
    (s₀ : Memory.State) (t1 k ok : ℕ) (t : Memory.State) : Prop :=
  GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem t ∧
    gsCnt0 c base cntReg s₀ t1 (gsPrefix c k) t.mem ∧ (ok = 0 ∨ ok = 1) ∧
    (ok = 1 ↔ ∀ u : Fin ((canonicalSchedule h).numNodes 1), u.val < k →
      gsOldBal c (gsTheta h c.w base s₀.mem) t1 u)

private theorem gsScanRootStep_spec {k okOld : ℕ} {t : Memory.State}
    (hb : GsBase c base cntReg s₀) (ht1 : t1 ≤ 2 ^ bridgeStepBits (canonicalSchedule h))
    (hk : k < (canonicalSchedule h).numNodes 1)
    (hinv : GsRootInv c base cntReg s₀ t1 k okOld t) :
    let P := canonicalSchedule h
    let a : ScanFilteredArgs :=
      ⟨canonicalGlobalScanEnv c base, coreStreamCut h cntReg.toFin.val, t1⟩
    let re := gsMkRootEnv a (gsRp h c.w base (seedBaseOffOf P 0))
    GsScanRootStepPre c.w ((re, k), okOld) t ∧
    Memory.FramedTriple c.w t (gsScanRootStepProg ((re, k), okOld)) (scanRootCost P)
      (queryModSet h c.w base) (GsRootInv c base cntReg s₀ t1 (k + 1)) := by
  intro P a re
  obtain ⟨⟨hfrt, hwft, hmodt⟩, hcnt, hok01, hok⟩ := hinv
  let h1d := Nat.one_le_of_lt P.two_le_depth
  let u₁ : Fin (P.numNodes 1) := ⟨k, hk⟩
  obtain ⟨hrept, _, _⟩ := gsScanFp_rep hb.reg hb.rep0 hmodt
  have hfr_t := hb.fr0.trans_eq hfrt.symm
  obtain ⟨hhv_p, hhv_ft⟩ := gsHarvestOfCtx c hfr_t hwft hrept u₁
  obtain ⟨len, sH, hr_h, hs_h, hh_eq, hmh, hpH, hwH⟩ := hhv_ft.exists_eq
  obtain ⟨recs, hlen, hnk, _, htf, hpx, _⟩ := hpH.emitted
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hlen hpx
  subst hlen
  have hlenA : recs.length = (c.st.seeds.activeAt (P.paddedDom c.d) 1 h1d u₁).card := by
    rw [← htf, List.toFinset_card_of_nodup hnk, List.length_map]
  have hlen_hi : recs.length ≤ P.nHigh 1 :=
    hlenA.trans_le (c.st.seeds.load_bounds_of_allGoodSeeds c.wf_pad.goodSeeds h1d u₁).2
  have hlen_cap : recs.length ≤ workMaxSubtreeItems P := hlen_hi.trans (Nat.le_add_right _ _)
  have hcmH := hwH.to_coreModifies hmh hfr_t hlen_cap
  have hmodH : ModifiesStore (scanFootprint cntReg) (coreView h c.w base s₀.mem)
      (coreView h c.w base sH.mem) := hmodt.trans (hcmH.mono (fun rg _ hi => by
    cases rg with
    | scratch => exact Set.mem_ofPred_eq.mpr (Or.inl rfl)
    | items => exact Set.mem_ofPred_eq.mpr (Or.inr (Or.inl rfl))
    | _ => exact absurd hi (Set.notMem_empty _)) subset_rfl)
  have hcntH := fun v => (gsCnt_eq_of_mod c.u_fit.le hb.reg hcmH (fun _ hi => hb.reg.elim
    (fun hr => Set.notMem_empty _ (hr ▸ hi)) (fun hr => Set.notMem_empty _ (hr ▸ hi))) v).trans
    (hcnt v)
  obtain ⟨hsafe, hloop⟩ := gsScanItems_spec hb ⟨hpH.frontier_eq.trans hfrt, hpH.wf, hmodH⟩
    hnk htf hpx hlen_cap hcntH
  obtain ⟨pf, sL, hr_l, hs_l, hl_eq, _, hsL, hpf_eq, hcntL⟩ := hloop.exists_eq
  have hpb_pre : PrefBalPre c.w ⟨recs.length, pf, P.delta 1 / 4, 2 ^ bridgeStepBits P, t1, okOld⟩
      sL := fun _ => ⟨hpf_eq.trans_le ((Finset.card_filter_le _ _).trans_eq hlenA.symm),
    ht1, Nat.one_le_two_pow, gsFitsOfLeN h c.u_fit.le ((Nat.mul_le_mul_right (2 ^ bridgeStepBits P)
      (Nat.add_le_add_right hlen_hi (P.delta 1 / 4))).trans (prefBal_mul_le_cap h))⟩
  have hbal_iff := gsOldBal_iff (base := base) (s₀ := s₀) u₁ hlenA hpf_eq
  refine ⟨?_, ?_⟩
  · have hhv_e : re.hv = canonicalHarvestSubtreeEnv h c.w base := rfl
    have hie : gsMkItemEnv re k = gsCanItemEnv c base cntReg k t1 := rfl
    dsimp only [u₁] at hr_h hs_h hr_l hs_l
    dsimp only [GsScanRootStepPre]
    rw [hhv_e, hie, hr_h, hs_h, hr_l, hs_l]
    exact ⟨hhv_p, hsafe, hpb_pre⟩
  · dsimp only [gsScanRootStepProg]
    refine (hh_eq.call_eq subset_rfl (hl_eq.call_eq subset_rfl
      ((checkPrefBal_framedTriple _ sL).frame_mono (Set.empty_subset _)))).mono ?_
      fun ok' t' ⟨hok', ht'⟩ => ?_
    · have hm := Nat.mul_le_mul_left (scanItemCost P) hlen_hi
      dsimp only [scanRootCost, P] at hm ⊢
      omega
    · subst ht' hok'
      refine ⟨hsL, hcntL, by split_ifs <;> first | exact hok01 | exact Or.inl rfl, ?_⟩
      split_ifs with hbal
      · rw [hok]
        exact ⟨fun hall u hu => (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (hall u) fun he =>
            Eq.mpr (congrArg (gsOldBal c _ t1) (Fin.ext he)) (hbal_iff.mp hbal),
          fun hall u hu => hall u (Nat.lt_succ_of_lt hu)⟩
      · exact ⟨False.elim, fun hall => hbal (hbal_iff.mpr (hall u₁ (Nat.lt_succ_self k)))⟩

private theorem gsAdjustCnt_spec {okOld adj : ℕ} {s2 : Memory.State}
    (hb : GsBase c base cntReg s₀) (hs2 : GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem s2)
    (hcnt2 : gsCnt0 c base cntReg s₀ t1 ((canonicalSchedule h).paddedDom c.d) s2.mem)
    (hadj_v : adj = if keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1 c.x
      then 1 else 0) :
    let P := canonicalSchedule h
    let v := (gsGAlt c base s₀.mem).nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) c.x
    let acc : BitAccess :=
      ⟨gsSb h c.w base, coreStreamCut h cntReg.toFin.val + v.val * ptrBitsOf P, ptrBitsOf P, c.w⟩
    let cur := gsCntVal h c.w base cntReg s2.mem v
    GsAdjustCntPre c.w ((acc, (cur, okOld)), (adj, c.opMode)) s2 ∧
    Memory.FramedTriple c.w s2 (gsAdjustCntProg ((acc, (cur, okOld)), (adj, c.opMode))) 4
      (queryModSet h c.w base) fun r t =>
        r = okOld ∧ GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem t ∧
        gsCnt0 c base cntReg s₀ t1 c.S' t.mem := by
  intro P v acc cur
  obtain ⟨hfr20, hwf2, hmod2⟩ := hs2
  let h1d := Nat.one_le_of_lt P.two_le_depth
  have hfr_2 := hb.fr0.trans_eq hfr20.symm
  have hw1 := (canonical_preForest_ctx h c.u_fit.le).w_pos
  have hwrite (val : ℕ) (hle : val ≤ n)
      (hmatch : ∀ u : Fin (P.numNodes 1),
        (if u = v then val else gsCntVal h c.w base cntReg s2.mem u) =
        (c.S'.filter fun y => (gsGAlt c base s₀.mem).nodeAt 1 h1d y = u ∧
          keepKey P (gsTheta h c.w base s₀.mem) t1 y).card) :
      (Fits c.w val ∧ BitAccessPre c.w acc s2) ∧
      Memory.FramedTriple c.w s2 (writeBitsAtGenProg (acc, val) >>= fun _ => pure okOld) 4
        (queryModSet h c.w base) (fun r t => r = okOld ∧
          GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem t ∧
          gsCnt0 c base cntReg s₀ t1 c.S' t.mem) :=
    let ⟨_, hfval, hba, _, hwr⟩ := gsCntSlot_spec c.u_fit.le hfr_2 hwf2 hb.reg v hle
    And.intro (And.intro hfval hba) (hwr.call (c₂ := 0) subset_rfl fun _ _ ⟨hf, hw, hm, hcu⟩ _ =>
      Memory.FramedTriple.pure (a := okOld)
        ⟨rfl, ⟨hf.trans hfr20, hw, hmod2.trans (gsItemToScan hm)⟩,
          fun u => (hcu u).trans (hmatch u)⟩)
  by_cases hkeep : keepKey (canonicalSchedule h) (gsTheta h c.w base s₀.mem) t1 c.x
  · rw [ite_eq_left hkeep] at hadj_v
    rcases c.trigger with ⟨hop, hxn, hS', hSc⟩ | ⟨hop, hxi, hS', _⟩
    · have hnew : cur + 1 = (c.S'.filter fun y => (gsGAlt c base s₀.mem).nodeAt 1 h1d y = v ∧
          keepKey P (gsTheta h c.w base s₀.mem) t1 y).card := by
        rw [hS', gsCardFilterInsert hxn, ite_eq_left ⟨rfl, hkeep⟩, ← hcnt2 v]
      obtain ⟨⟨hfval, hba⟩, hft⟩ := hwrite (cur + 1) (hnew.trans_le
        ((Finset.card_filter_le _ _).trans (hSc.trans_eq (canonicalSchedule_cap h)))) fun u => by
        rw [hS', gsCardFilterInsert hxn]
        by_cases huv : u = v
        · rw [huv, ite_eq_left rfl, ite_eq_left ⟨rfl, hkeep⟩, ← hcnt2 v]
        · rw [ite_eq_right huv, ite_eq_right fun hc => huv hc.1.symm, hcnt2 u]
      refine ⟨⟨hw1, hba, fun _ => ⟨fun _ => hfval, fun hn => absurd hop hn⟩⟩, ?_⟩
      dsimp only [gsAdjustCntProg]
      rwa [hadj_v, hop, ite_eq_left rfl, ite_eq_left rfl]
    · have hpos : 1 ≤ cur := (Finset.card_pos.mpr
        ⟨c.x, Finset.mem_filter.mpr ⟨hxi, rfl, hkeep⟩⟩).trans_eq (hcnt2 v).symm
      obtain ⟨_, hSold_hi⟩ := c.wf_pad.goodSeeds.1
      obtain ⟨⟨_, hba⟩, hft⟩ := hwrite (cur - 1) ((Nat.sub_le _ 1).trans ((hcnt2 v).trans_le
        ((Finset.card_filter_le _ _).trans (hSold_hi.trans_eq (canonicalSchedule_cap h)))))
        fun u => by
        rw [hS', gsCardFilterErase hxi]
        by_cases huv : u = v
        · rw [huv, ite_eq_left rfl, ite_eq_left ⟨rfl, hkeep⟩, ← hcnt2 v]
        · rw [ite_eq_right huv, ite_eq_right fun hc => huv hc.1.symm, hcnt2 u]
      refine ⟨⟨hw1, hba, fun _ => ⟨fun h1 => by omega, fun _ => hpos⟩⟩, ?_⟩
      dsimp only [gsAdjustCntProg]
      rwa [hadj_v, hop, ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  · rw [ite_eq_right hkeep] at hadj_v
    obtain ⟨_, _, hba, _, _⟩ :=
      gsCntSlot_spec (val := 0) c.u_fit.le hfr_2 hwf2 hb.reg v (Nat.zero_le n)
    refine ⟨⟨hw1, hba, fun h1 => by omega⟩, ?_⟩
    dsimp only [gsAdjustCntProg]
    rw [hadj_v, ite_eq_right Nat.zero_ne_one]
    refine Memory.FramedTriple.pure ⟨rfl, ⟨hfr20, hwf2, hmod2⟩, fun u => ?_⟩
    rcases c.trigger with ⟨_, hxn, hS', _⟩ | ⟨_, hxi, hS', _⟩
    · rw [hS', gsCardFilterInsert hxn, ite_eq_right fun hc => hkeep hc.2, hcnt2 u]
    · rw [hS', gsCardFilterErase hxi, ite_eq_right fun hc => hkeep hc.2, hcnt2 u]

private theorem gsTrigger_spec {okOld : ℕ} {s : Memory.State}
    (hb : GsBase c base cntReg s₀) (hs : GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem s)
    (hcnt : gsCnt0 c base cntReg s₀ t1 ((canonicalSchedule h).paddedDom c.d) s.mem) :
    let P := canonicalSchedule h
    let a : ScanFilteredArgs :=
      ⟨canonicalGlobalScanEnv c base, coreStreamCut h cntReg.toFin.val, t1⟩
    let rp0 := gsRp h c.w base (seedBaseOffOf P 0)
    GsTriggerPre c.w a rp0 okOld s ∧
    Memory.FramedTriple c.w s (gsTriggerProg a rp0 okOld)
      (bridgeEvalCost P + routerRoundCostBound P 0 P.cap + 6) (queryModSet h c.w base) fun r t =>
        r = okOld ∧ GsStateOk c base s₀ (scanFootprint cntReg) s₀.mem t ∧
        gsCnt0 c base cntReg s₀ t1 c.S' t.mem := by
  intro P a rp0
  obtain ⟨hfrs, hwfs, hmods⟩ := hs
  let zf := prim1ToRouterRight P (prim1OfPaddedKey P c.x)
  have hxR : c.x.val / 2 ^ P.branchBits 0 = zf.val := (val_prim1ToRouterRight_of_key P c.x).symm
  obtain ⟨hreps, _, hθs⟩ := gsScanFp_rep hb.reg hb.rep0 hmods
  have hfr_s := hb.fr0.trans_eq hfrs.symm
  obtain ⟨hk_p, hk_ft⟩ := gsEvalKeep_spec (t1 := t1) c.u_fit.le hfr_s hwfs hreps.clmulRep c.x
  obtain ⟨adj, s1, hr_a, hs_a, ha_eq, hma, hadj_v, hfr1, hwf1⟩ := hk_ft.exists_eq
  rw [hθs] at hadj_v
  have hsc0 := gsScratchMod hma hfr_s
  have hmod1 := hmods.trans (gsItemToScan (gsScratchToItem hsc0))
  obtain ⟨hrep1, halt1, _⟩ := gsScanFp_rep hb.reg hb.rep0 hmod1
  have hfr_1 := hfr_s.trans_eq hfr1.symm
  obtain ⟨hr_p, hr_ft⟩ :=
    gsRouterZero_spec c.u_fit.le hfr_1 hwf1 hrep1.clmulRep (gsSeedZeroBounds h).2 zf
  obtain ⟨hx, s2, hr_h, hs_h, hh_eq, hmh, hhx, _, hfr2, hwf2⟩ := hr_ft.exists_eq
  have hsc1 := gsScratchMod hmh hfr_1
  have hmod2 := hmod1.trans (gsItemToScan (gsScratchToItem hsc1))
  have hcnt2 : gsCnt0 c base cntReg s₀ t1 (P.paddedDom c.d) s2.mem := fun u =>
    ((gsCnt_of_scratch c.u_fit.le hb.reg hsc1 u).trans
      (gsCnt_of_scratch c.u_fit.le hb.reg hsc0 u)).trans (hcnt u)
  let v := (gsGAlt c base s₀.mem).nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) c.x
  have hv_eq : (c.x.val % 2 ^ P.branchBits 0) ^^^ hx = v.val := by
    have hvn := val_nodeAt_one_eq P (gsGAlt c base s₀.mem) (Nat.one_le_of_lt P.two_le_depth) c.x
    dsimp only [v, gsGAlt] at hvn ⊢
    rw [replaceSeedRow_seed_self, ← halt1] at hvn
    rw [hhx, ← halt1]
    exact hvn.symm
  obtain ⟨hfc, _, hba, hrd_ft, _⟩ :=
    gsCntSlot_spec (val := 0) c.u_fit.le (hfr_1.trans_eq hfr2.symm) hwf2 hb.reg v (Nat.zero_le n)
  obtain ⟨hadj_p, hadj_ft⟩ := gsAdjustCnt_spec (okOld := okOld) hb
    ⟨hfr2.trans (hfr1.trans hfrs), hwf2, hmod2⟩ hcnt2 hadj_v
  have hset := gsSetAltRp (h := h) c.w base
  refine ⟨?_, ?_⟩
  · have htp : (canonicalBridgeTriScalars (canonicalSchedule h)).toParams
        (canonicalHarvestSubtreeEnv h c.w base).de.sc = canonicalBridgeTriParams h c.w base := rfl
    dsimp only [zf, P] at hxR hr_h hs_h hv_eq
    dsimp only [GsTriggerPre, a, canonicalGlobalScanEnv, rp0, P]
    rw [htp, hxR, hset, hr_a, hs_a, hr_h, hs_h, hv_eq, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg]
    exact ⟨hk_p, hr_p, gsFitsNodeOne c.u_fit.le v, hfc, hba, hadj_p⟩
  · dsimp only [gsTriggerProg, a, canonicalGlobalScanEnv, rp0]
    rw [hxR, hset]
    refine (ha_eq.call_eq Set.subset_union_left
      (hh_eq.call_eq (c₂ := 6) Set.subset_union_left ?_)).mono (by
        dsimp only [P]
        omega) fun _ _ hx => hx
    rw [hv_eq]
    refine hrd_ft.call_eq (c₂ := 4) (Set.empty_subset _) ?_
    exact hadj_ft

/-- Canonical specification of `scanFilteredProg` on `cntReg ∈ {.bucketCnt, .rootPref}` for any
cutoff `t1 ≤ 2 ^ bridgeStepBits P`. -/
theorem scanFiltered_spec (c : GlobalSampleCtx h) {base t1 : ℕ} {cntReg : CoreRegion}
    {s₀ : Memory.State} (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (ht1 : t1 ≤ 2 ^ bridgeStepBits (canonicalSchedule h))
    (hfr : base + totalSpaceWords h c.w ≤ s₀.frontier)
    (hwf : Memory.WellFormed c.w s₀)
    (hrep : TreeMemRep h c.w base c.scheme c.st c.padCard s₀.mem) :
    let P := canonicalSchedule h
    let arg : ScanFilteredArgs :=
      ⟨canonicalGlobalScanEnv c base, coreStreamCut h cntReg.toFin.val, t1⟩
    ScanFilteredPre c.w arg s₀ ∧
    Memory.FramedTriple c.w s₀ (scanFilteredProg arg) (scanFilteredCost P)
      (queryModSet h c.w base) (ScanFilteredPost c base cntReg t1 s₀) := by
  intro P arg
  have hb : GsBase c base cntReg s₀ := ⟨hreg, hfr, hrep⟩
  obtain ⟨hbp_p, hbp_ft⟩ := buildPrimZeroOne_raw_spec c.u_fit.le hfr hrep.descRep
  obtain ⟨p0, _, hr_b, hs_b, hb_eq, _, hp0, ht_b⟩ := hbp_ft.exists_eq
  rw [ht_b] at hs_b hb_eq
  obtain ⟨hhi, hcv⟩ := canonical_cntRegion_valid h c.u_fit.le hfr hreg
  obtain ⟨hz_p, hz_ft⟩ := zeroBucketLoop_spec hcv hwf
  obtain ⟨_, s2, _, hs_z, hz_eq, hmz, hfrz, hwfz, hzero, hzbits⟩ := hz_ft.exists_eq
  have hmodz : ModifiesStore (scanFootprint cntReg) (coreView h c.w base s₀.mem)
      (coreView h c.w base s2.mem) :=
    coreModifies_of_region_slice h (scanFootprint cntReg) cntReg
      (fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl)) (hmz.mono Set.subset_union_right) hfr
      le_rfl hhi (fun _ _ _ => Set.mem_ofPred_eq.mpr (Or.inr (Or.inr rfl)))
      (fun o ho => hzbits o 1 ho)
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed
    (body := gsScanRootStepProg) (bodySafe := GsScanRootStepPre)
    (env := gsMkRootEnv arg (gsRp h c.w base (seedBaseOffOf P 0)))
    (n := P.numNodes 1) (init := 1) (s := s2) (GsRootInv c base cntReg s₀ t1)
    ⟨⟨hfrz, hwfz, hmodz⟩, fun v => by
        dsimp only [gsCntVal, gsSb, gsPrefix]
        rw [hzero v.val v.isLt]
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.filter_empty, Finset.card_empty],
      Or.inr rfl, ⟨fun _ _ hu => absurd hu (Nat.not_lt_zero _), fun _ => rfl⟩⟩
    (fun _ hk _ _ hI _ => gsScanRootStep_spec hb ht1 hk hI) (fun _ _ hI _ => hI)
  obtain ⟨okOld, s3, hr_l, hs_l, hl_eq, _, hs3, hcnt3, hok01, hok⟩ := hloop.exists_eq
  have hall : gsPrefix c (P.numNodes 1) = P.paddedDom c.d :=
    Finset.filter_true_of_mem fun y _ => (c.st.seeds.nodeAt 1 _ y).isLt
  obtain ⟨htr_p, htr_ft⟩ := gsTrigger_spec (okOld := okOld) hb hs3 (by rwa [← hall])
  have hp0_top : p0.topRouter = gsRp h c.w base (seedBaseOffOf P 0) := by
    rw [hp0]
    rfl
  refine ⟨?_, ?_⟩
  · dsimp only [ScanFilteredPre]
    have hde : arg.env.hv.de = descEnvOf (canonicalTreeLayout h c.w base) := rfl
    have hce : gsMkCntEnv arg =
      { w := c.w, streamBase := (canonicalTreeLayout h c.w base).mm.streamBase,
        cntBitOff := coreStreamCut h cntReg.toFin.val, cntBits := ptrBitsOf (canonicalSchedule h),
        numBuckets := (canonicalSchedule h).numNodes 1 } := rfl
    have hnr : arg.env.hv.fe.numRoots = (canonicalSchedule h).numNodes 1 := rfl
    dsimp only [P] at hp0_top hr_l hs_l hs_z
    rw [hde, hce, hnr, hr_b, hs_b, hp0_top, hs_z, hr_l, hs_l]
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hbp_p, hz_p, hsafe, htr_p⟩
  · dsimp only [scanFilteredProg]
    refine (hb_eq.call_eq (Set.empty_subset _) (hz_eq.call_eq
      (c₂ := scanRootCost P * P.numNodes 1 +
        (bridgeEvalCost P + routerRoundCostBound P 0 P.cap + 6))
      Set.subset_union_right ?_)).mono (by
        dsimp only [scanFilteredCost, P]
        omega) fun _ _ hx => hx
    rw [hp0_top]
    refine hl_eq.call_eq subset_rfl ?_
    refine htr_ft.mono le_rfl fun r t ⟨hr, ⟨hf, hw, hm⟩, hc⟩ => ?_
    obtain ⟨hrep', halt', hθ'⟩ := gsScanFp_rep hreg hrep hm
    exact ⟨hf, hw, hm, hrep', halt', hθ', hc, by rwa [hr],
      ⟨fun h1 u => hok.mp (hr.symm.trans h1) u u.isLt,
        fun hall' => hr.trans (hok.mpr fun u _ => hall' u)⟩⟩

end ScanSpec

/-! ## Section 3: Closed Non-Vacuity Witness -/

private theorem gsWitnessDepthTwo :
    ∃ (U n R w : ℕ) (h : ValidRegime U 1 n R 1 1 2 1),
      Fits w U ∧ ¬ Fits w (U + n) ∧ (canonicalSchedule h).depth = 2 := by
  let s := thresholdLogN 1 2
  let L := 2 ^ (10 * s)
  let w := 2 * L + 1
  let n := 2 ^ L
  let R := 2 ^ (L - s)
  let U := 2 ^ w - 1
  have hs16 : 16 ≤ s := by
    have h1 : 1 ≤ (max 1 1 + 2 + 4) ^ 4 := Nat.one_le_pow 4 _ (by decide)
    have hp : 2560000 * (max 1 1 + 2 + 4) ^ 4 ≤ s := poly_le_thresholdLogN 1 2
    omega
  have hsL : s < L := (show s < 10 * s by omega).trans (Nat.lt_two_pow_self (n := 10 * s))
  have ⟨h2L_pos, hn_pos⟩ : 1 ≤ 2 ^ (2 * L) ∧ 1 ≤ n := ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have hw_eq : 2 ^ w = 2 ^ (2 * L) * 2 := Nat.pow_succ 2 (2 * L)
  have hnpow (k : ℕ) : n ^ k = 2 ^ (k * L) := by
    dsimp only [n]
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hU_lo : n ^ (1 + 1) ≤ U ^ 1 := by
    rw [pow_one, show 1 + 1 = 2 from rfl, hnpow 2]
    omega
  have hU_hi : U ^ 1 ≤ n ^ (1 + 2) := (pow_one U).trans_le <| (Nat.sub_le _ 1).trans
    ((Nat.pow_le_pow_right Nat.two_pos (show w ≤ 3 * L by omega)).trans_eq (hnpow 3).symm)
  have hR_lo : n ^ 10 ≤ R ^ 10 * Nat.log 2 n := by
    rw [show Nat.log 2 n = L from Nat.log_pow Nat.one_lt_two L]
    dsimp only [n, R, L] at hsL ⊢
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    exact le_of_eq (congrArg (2 ^ ·) (by omega))
  let h : ValidRegime U 1 n R 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl,
      (thresholdN_eq 1 2).trans_le (Nat.pow_le_pow_right Nat.two_pos hsL.le),
      hU_lo, hU_hi, Nat.one_le_two_pow, Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _), hR_lo⟩
  have hlogU : Nat.log 2 U ≤ 2 * L :=
    Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega))
  have hiter2 : Nat.iterLog 2 U ≤ 10 * s + 1 := by
    dsimp only [Nat.iterLog]
    exact (Nat.log_mono_right hlogU).trans_eq <|
      (congrArg (Nat.log 2) (by rw [Nat.pow_succ, Nat.mul_comm] : 2 * L = 2 ^ (10 * s + 1))).trans
        (Nat.log_pow Nat.one_lt_two (10 * s + 1))
  have hr_ge : 2 ^ s ≤ redundancyRatio n R := by
    dsimp only [redundancyRatio]
    refine (Nat.le_div_iff_mul_le (le_max_right _ 1)).mpr <|
      (Nat.mul_le_mul_left _ (max_le (effRedundancy_le n R) Nat.one_le_two_pow)).trans_eq ?_
    dsimp only [n, R]
    rw [← Nat.pow_add, Nat.add_sub_of_le hsL.le]
  have h10s : 10 * s + 1 ≤ 2 ^ s := (show 10 * s + 1 ≤ 11 * s by omega).trans
    (((Nat.mul_le_mul_right s (by omega : 11 ≤ s)).trans_eq (Nat.pow_two s).symm).trans
      (Nat.pow_le_two_pow (by decide : 1 ≤ 2) (by omega)))
  have hdepth : (canonicalSchedule h).depth = 2 := by
    rw [canonicalSchedule_depth]
    have h2 := two_le_treeDepth U (redundancyRatio n R)
    by_contra hne
    have hgt := lt_iterLog_of_lt_treeDepth (U := U) (r := redundancyRatio n R)
      (by decide : 2 ≤ 2) (by omega)
    omega
  exact ⟨U, n, R, w, h, show U < 2 ^ w by omega, show ¬ U + n < 2 ^ w by omega, hdepth⟩

/-- Unconditional `V = 1`, `depth = 2`, `Fits w U`, `¬ Fits w (U + n)` witness exercising
`canonical_bridgeTriParamsValid`, sentinel `PaddedSplitZeroPre` at `(1, n - 1)`,
`prefBal_mul_le_cap`, `stage1CheckCost_le_sq`, `stage2CheckCost_le_sq`, and both realization
certificates. -/
private example :
    ∃ (U n R w : ℕ) (h : ValidRegime U 1 n R 1 1 2 1) (s : Memory.State),
      let P := canonicalSchedule h
      Fits w U ∧ ¬ Fits w (U + n) ∧ P.depth = 2 ∧
      TrinomialParamsValid w (forestBitOffOf P)
        (trinomialStep (P.routerRightUniv 0) (bridgeStepBits P))
        (canonicalBridgeTriParams h w 0) s ∧
      PaddedSplitZeroPre w ((U, P.branchBits 0), (1, n - 1)) s ∧
      stage1CheckCost P ≤ n * n ∧ stage2CheckCost P ≤ n * n ∧
      Fits w ((P.nHigh 1 + P.delta 1 / 4) * 2 ^ bridgeStepBits P) ∧
      RealizesBounded .exact harvestRootSubtreeGenProg encode encode
        HarvestSubtreePre (fun _ _ => 0) ∧
      RealizesBounded .exact scanFilteredProg encode encode
        ScanFilteredPre (fun _ _ => 0) := by
  obtain ⟨U, n, R, w, h, hU, hno, hd2⟩ := gsWitnessDepthTwo
  let P := canonicalSchedule h
  let s : Memory.State := ⟨fun _ => 0, totalSpaceWords h w⟩
  obtain ⟨_, _, hsp8⟩ := fits_layoutTotalBits_and_space h hU.le Nat.one_le_two_pow
  have hsp_fit : Fits w (totalSpaceWords h w) :=
    hsp8.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h hU.le)
  have hfr_fbo := canonical_forest_frontier (h := h) (w := w) (base := 0) (s := s)
    (Nat.zero_add _).le
  have hn := h.two_le_n
  have hx_lt : U + (n - 1) < P.paddedUniv := by
    have hp := P.univ_add_cap_le_paddedUniv
    rw [canonicalSchedule_univ h, canonicalSchedule_cap h] at hp
    omega
  exact ⟨U, n, R, w, h, s, hU, hno, hd2,
    canonical_bridgeTriParamsValid h hU.le hfr_fbo (hfr_fbo.trans_lt hsp_fit),
    (paddedSplitZero_of_keyEnc h hU (x := ⟨U + (n - 1), hx_lt⟩)
      (Or.inr ⟨rfl, by omega, rfl⟩) s).1,
    stage1CheckCost_le_sq h, stage2CheckCost_le_sq h, gsFitsOfLeN h hU.le (prefBal_mul_le_cap h),
    realizesBounded_harvestRootSubtree, realizesBounded_scanFiltered⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
