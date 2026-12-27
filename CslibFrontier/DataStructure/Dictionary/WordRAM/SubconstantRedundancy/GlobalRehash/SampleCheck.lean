/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Scan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Global Rehash: Sampling Footprints, Candidate Checkers, and Preparation Pass

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Provides the `CoreRegion`
footprints, deterministic Stage 1 (`s₀'`) and Stage 2 (`θ`) candidate-seed checkers over
`scanFilteredProg` and `checkPrefLoopProg`, runtime argument and preparation-pass records, and the
`48`-op read-only preparation emitter consumed by `GlobalRehash.SampleStages` and re-exported by
`GlobalRehash.Sample`.

## Main definitions

* `globalSampleFootprint`, `stage1SampleFootprint`, `stage2SampleFootprint`: non-resizing
  `CoreRegion` footprints for the combined sampler, Stage 1, and Stage 2.
* `checkTopAltProg`, `CheckTopAltPre`, `checkBridgeProg`, `CheckBridgePre`: deterministic Stage 1
  (`IsGoodNodeSeed 0`) and Stage 2 (`IsGoodBridgeSeed`) candidate-seed checkers and safety domains.
* `GlobalSampleArgs`, `encGlobalSampleArgs`: `3`-word runtime trigger-key argument record
  (`opMode`, `tag`, `idx`) and its faithful register encoding.
* `GlobalRawIn`, `encGlobalRawIn`, `canonicalGlobalRawIn`, `GlobalPrepOut`, `encGlobalPrepOut`,
  `canonicalGlobalPrepOut`: `72`-word raw configuration/argument bundle and `80`-word prepared
  environment bundle for the read-only preparation pass.

## Main results

* `stage1_to_globalSample`, `stage2_to_globalSample`, `globalSample_treeMemRep`: footprint
  inclusions and `TreeMemRep` / `rootForestPot` preservation across `globalSampleFootprint`.
* `card_newRootSet_le_of_good`, `GlobalSampleCtx.validPrimBounds_zero`: new-root load upper bound
  under a good alternate level-`0` seed and post-trigger level-`0` primitive-ID cardinality bounds.
* `realizesBounded_checkTopAlt`, `checkTopAlt_spec`, `realizesBounded_checkBridge`,
  `checkBridge_spec`: `RealizesBounded .exact` (`work = 0`) certificates and framed specifications
  for both candidate-seed checkers.
* `canonicalGlobalPrepOut_slots`, `exists_globalPrep_code`: seed-offset/width coordinate identities
  on `canonicalGlobalPrepOut` and the width-free read-only flat preparation emitter.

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
open BitPackedArray Bitstream DfsLevelDesc Layout LeafSpillover Ops RootStorage RouterEvalProg
open SeedSampleBase SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

/-! ## Section 1: Footprints and Deterministic Stage 1 / Stage 2 Checkers -/

/-- Non-resizing `CoreRegion` footprint of `exists_sampleGlobalSeeds_core`: `.scratch`,
`.altSeeds` on `[0, P.nodeHashSeedBits 0)`, `.items`, `.bucketCnt`, `.rootPref`, and
`.bridgeSeed`. -/
@[expose] def globalSampleFootprint (P : TreeSchedule) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun i =>
    rg = .scratch ∨ (rg = .altSeeds ∧ i < P.nodeHashSeedBits 0) ∨ rg = .items ∨
      rg = .bucketCnt ∨ rg = .rootPref ∨ rg = .bridgeSeed
  resize := ∅

/-- Non-resizing `CoreRegion` footprint of Stage 1 (`s₀'` sampling and checking): `.scratch`,
`.altSeeds` on `[0, P.nodeHashSeedBits 0)`, `.items`, and `.bucketCnt`. -/
@[expose] def stage1SampleFootprint (P : TreeSchedule) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun i =>
    rg = .scratch ∨ (rg = .altSeeds ∧ i < P.nodeHashSeedBits 0) ∨ rg = .items ∨ rg = .bucketCnt
  resize := ∅

/-- Non-resizing `CoreRegion` footprint of Stage 2 (`θ` sampling and checking): `.scratch`,
`.items`, `.bucketCnt`, `.rootPref`, and `.bridgeSeed` (leaving `.altSeeds` untouched). -/
@[expose] def stage2SampleFootprint : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun _ =>
    rg = .scratch ∨ rg = .items ∨ rg = .bucketCnt ∨ rg = .rootPref ∨ rg = .bridgeSeed
  resize := ∅

/-- Widen a Stage 1 `ModifiesStore` transition to `globalSampleFootprint P`. -/
theorem stage1_to_globalSample {P : TreeSchedule} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore (stage1SampleFootprint P) r r') :
    ModifiesStore (globalSampleFootprint P) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <| by
    rcases Set.mem_ofPred_eq.mp hi with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) subset_rfl

/-- Widen a Stage 2 `ModifiesStore` transition to `globalSampleFootprint P`. -/
theorem stage2_to_globalSample {P : TreeSchedule} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore stage2SampleFootprint r r') :
    ModifiesStore (globalSampleFootprint P) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <|
    (Set.mem_ofPred_eq.mp hi).imp id Or.inr) subset_rfl

private theorem gcScanToStage2 {cntReg : CoreRegion} {r r' : AddressSpaceStore CoreRegion}
    (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hm : ModifiesStore (scanFootprint cntReg) r r') :
    ModifiesStore stage2SampleFootprint r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <| by
    rcases Set.mem_ofPred_eq.mp hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact hreg.elim (fun hr => Or.inr (Or.inr (Or.inl (h.trans hr))))
        (fun hr => Or.inr (Or.inr (Or.inr (Or.inl (h.trans hr)))))) subset_rfl

private abbrev gcMkRangeEnv (e : GlobalScanEnv) : BucketRangeEnv :=
  { cnt :=
      { w := e.hv.fe.w, streamBase := e.hv.fe.streamBase, cntBitOff := e.bucketCntOff,
        cntBits := e.hv.fe.ptrBits, numBuckets := e.hv.fe.numRoots },
    lo := e.nLow1, hi := e.nHigh1 }

/-- Deterministic Stage 1 checker: scans all post-trigger keys into `CoreRegion.bucketCnt` and
checks every level-`1` bucket count against `[nLow 1, nHigh 1]`. -/
def checkTopAltProg (e : GlobalScanEnv) : Memory.Prog ℕ := do
  let _ ← scanFilteredProg ⟨e, e.bucketCntOff, 0⟩
  let res ← checkBucketRangeLoopProg ((gcMkRangeEnv e, (0, 1)), e.hv.fe.numRoots)
  pure res.2

/-- Safety domain for `checkTopAltProg`. -/
def CheckTopAltPre (w : ℕ) (e : GlobalScanEnv) (s : Memory.State) : Prop :=
  1 ≤ w ∧ ScanFilteredPre w ⟨e, e.bucketCntOff, 0⟩ s ∧
  CheckBucketLoopPre w ((gcMkRangeEnv e, (0, 1)), e.hv.fe.numRoots)
    ((Memory.spec 0).clientState s (scanFilteredProg ⟨e, e.bucketCntOff, 0⟩))

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `checkTopAltProg`. -/
theorem realizesBounded_checkTopAlt :
    RealizesBounded .exact checkTopAltProg encode encode CheckTopAltPre (fun _ _ => 0) := by
  realize [realizesBounded_scanFiltered, realizesBounded_checkBucketRangeLoop]
  all_goals
    obtain ⟨hw1, hsc, hchk⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hchk | wram_omega [h2]

private abbrev gcMkPrefEnv (e : GlobalScanEnv) (t1 : ℕ) : CheckPrefEnv :=
  ⟨e.hv.fe.w, e.hv.fe.streamBase, e.bucketCntOff, e.rootPrefOff, e.hv.fe.ptrBits, e.q, e.tBr, t1⟩

private def gcBridgeRoundStepProg : (GlobalScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, t), ok) => do
    let t1 := t + 1
    let okOld ← scanFilteredProg ⟨e, e.rootPrefOff, t1⟩
    let okNew ← checkPrefLoopProg ((gcMkPrefEnv e t1, e.hv.fe.numRoots), okOld)
    if ok = 1 then pure okNew else pure 0

private def GcBridgeRoundStepPre (w : ℕ) : (GlobalScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, t), _), s =>
    let pS := scanFilteredProg ⟨e, e.rootPrefOff, t + 1⟩
    1 ≤ w ∧ Fits w (t + 1) ∧ ScanFilteredPre w ⟨e, e.rootPrefOff, t + 1⟩ s ∧
    CheckPrefLoopPre w ((gcMkPrefEnv e (t + 1), e.hv.fe.numRoots),
      (Memory.spec 0).clientResult s pS) ((Memory.spec 0).clientState s pS)

private theorem realizesBounded_gcBridgeRoundStep :
    RealizesBounded .exact gcBridgeRoundStepProg encode encode
      GcBridgeRoundStepPre (fun _ _ => 0) := by
  realize [realizesBounded_scanFiltered, realizesBounded_checkPrefLoop]
  all_goals
    rcases d with ⟨⟨e, t⟩, ok⟩
    obtain ⟨hw1, hft, hsc, hsafe⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hsafe | wram_omega [h2, hft]

/-- Deterministic Stage 2 checker: records new-root totals in `CoreRegion.bucketCnt`, then checks
old-root and new-root prefix balance across all `e.tBr` rounds using `CoreRegion.rootPref`. -/
def checkBridgeProg (e : GlobalScanEnv) : Memory.Prog ℕ := do
  let _ ← scanFilteredProg ⟨e, e.bucketCntOff, 0⟩
  forRangeFoldProg gcBridgeRoundStepProg e e.tBr 1

/-- Safety domain for `checkBridgeProg`. -/
def CheckBridgePre (w : ℕ) (e : GlobalScanEnv) (s : Memory.State) : Prop :=
  1 ≤ w ∧ ScanFilteredPre w ⟨e, e.bucketCntOff, 0⟩ s ∧
  forRangeFoldSafe gcBridgeRoundStepProg GcBridgeRoundStepPre w e e.tBr 1
    ((Memory.spec 0).clientState s (scanFilteredProg ⟨e, e.bucketCntOff, 0⟩))

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `checkBridgeProg`. -/
theorem realizesBounded_checkBridge :
    RealizesBounded .exact checkBridgeProg encode encode CheckBridgePre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_gcBridgeRoundStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (memoryCost_scanFiltered_pos _ _)
  realize [realizesBounded_scanFiltered, hLoop]
  all_goals
    obtain ⟨hw1, hsc, hsafe⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hsafe | wram_omega [h2]

section CheckerSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private abbrev gcSb (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  (canonicalTreeLayout h w 0).mm.streamBase

private abbrev gcAltTop (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).NodeSeed 0 :=
  let P := canonicalSchedule h
  extractNodeSeed P 0 (gcSb h w) (altSeedBaseOffOf P 0) P.cap w mem

private abbrev gcTheta (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed (canonicalSchedule h) :=
  let P := canonicalSchedule h
  extractBridgeSeed P (gcSb h w) (workBridgeSeedOffOf P) P.cap w mem

private abbrev gcGAlt (c : GlobalSampleCtx h) (mem : ℕ → ℕ) :
    (canonicalSchedule h).SeedAssignment :=
  replaceSeedRow c.st.seeds 0 fun _ => gcAltTop h c.w mem

private noncomputable abbrev gcAo (c : GlobalSampleCtx h)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  let P := canonicalSchedule h
  c.st.seeds.primSetAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u

private noncomputable abbrev gcAn (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  (gcGAlt c mem).primSetAt c.S' 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u

private abbrev gcBalAt (P : TreeSchedule) (θ : BridgeSeed P) (A : Finset (P.PrimId 1))
    (t1 : ℕ) : Prop :=
  prefBalIneq A.card (prefixRoundLoad P θ A t1) (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1

private abbrev gcCntAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w off : ℕ)
    (mem : ℕ → ℕ) (v : Fin ((canonicalSchedule h).numNodes 1)) : ℕ :=
  readBitsAt (gcSb h w) (off + v.val * ptrBitsOf (canonicalSchedule h))
    (ptrBitsOf (canonicalSchedule h)) w mem

/-- Any `coreView` transition within `globalSampleFootprint` preserves `TreeMemRep` and
`rootForestPot` at `base = 0`. -/
theorem globalSample_treeMemRep (c : GlobalSampleCtx h) {m₀ m : ℕ → ℕ}
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard m₀)
    (hmod : ModifiesStore (globalSampleFootprint (canonicalSchedule h))
      (coreView h c.w 0 m₀) (coreView h c.w 0 m)) :
    TreeMemRep h c.w 0 c.scheme c.st c.padCard m ∧
    rootForestPot (canonicalTreeLayout h c.w 0).fe m =
      rootForestPot (canonicalTreeLayout h c.w 0).fe m₀ :=
  treeMemRep_of_coreModifies c.u_fit.le hrep hmod (fun _ => Set.notMem_empty _)
    (fun _ hi => by
      rcases Set.mem_ofPred_eq.mp hi with he | ⟨he, _⟩ | he | he | he | he <;>
        exact absurd he (by decide))
    fun _ _ hi => by
      rcases Set.mem_ofPred_eq.mp hi with rfl | ⟨rfl, _⟩ | rfl | rfl | rfl | rfl <;>
        exact Set.mem_ofPred_eq.mpr (by decide)

/-- The post-trigger level-`0` primitive-ID set `primSetZero P c.S'` satisfies `validPrimBounds 0`
for both insert and delete triggers. -/
theorem GlobalSampleCtx.validPrimBounds_zero (c : GlobalSampleCtx h) :
    (canonicalSchedule h).validPrimBounds 0 (primSetZero (canonicalSchedule h) c.S') := by
  obtain ⟨hlo, hhi⟩ := c.wf_pad.goodSeeds.1
  rw [← primSetAt_zero (canonicalSchedule h) c.st.seeds c.S'
    ⟨0, (canonicalSchedule h).numNodes_pos 0⟩]
  refine c.st.seeds.card_primSetAt_bounds_of_ancestorsGood ?_ (Nat.zero_le _) _
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  rcases c.trigger with ⟨_, _, hS', hSc⟩ | ⟨_, _, hS', hSc⟩
  · exact ⟨hlo.trans ((Finset.card_le_card (Finset.subset_insert _ _)).trans_eq
      (congrArg Finset.card hS').symm), hSc⟩
  · exact ⟨hSc, ((congrArg Finset.card hS').trans_le
      (Finset.card_le_card (Finset.erase_subset _ _))).trans hhi⟩

private theorem gcActiveOne_eq_load (c : GlobalSampleCtx h) {mem : ℕ → ℕ}
    {r₀ : (canonicalSchedule h).RouterSeed 0} (hs0 : gcAltTop h c.w mem = .top r₀)
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    ((gcGAlt c mem).activeAt c.S' 1 (Nat.one_le_of_lt P.two_le_depth) u).card =
      FeistelPerm.bucketLoad (P.routerRound 0 r₀) (primSetZero P c.S') (P.childBranch 0 u) := by
  dsimp only
  rw [(gcGAlt c mem).card_activeAt_one_eq_bucketLoad c.S' u
    ((replaceSeedRow_seed_self _ _ _ _).trans hs0), primSetAt_zero]

private theorem gcCardAn_eq_active (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    (gcAn c mem u).card =
      ((gcGAlt c mem).activeAt c.S' 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u).card := by
  have hf := card_primSetAt_one_filter_eq (gcGAlt c mem) c.S'
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u (fun _ => True)
  rw [Finset.filter_true] at hf
  refine hf.trans (congrArg Finset.card ?_)
  ext y
  simp only [Finset.mem_filter, mem_activeAt_iff, and_true]

/-- Under a good alternate level-`0` seed in `mem`, every new level-`1` root's primitive-ID set has
cardinality at most `P.nHigh 1`. -/
theorem card_newRootSet_le_of_good (c : GlobalSampleCtx h) {mem : ℕ → ℕ}
    (hgood :
      let P := canonicalSchedule h
      P.IsGoodNodeSeed 0
        (extractNodeSeed P 0 (canonicalTreeLayout h c.w 0).mm.streamBase
          (altSeedBaseOffOf P 0) P.cap c.w mem)
        (primSetZero P c.S'))
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
      extractNodeSeed P 0 (canonicalTreeLayout h c.w 0).mm.streamBase
        (altSeedBaseOffOf P 0) P.cap c.w mem
    (gAlt.primSetAt c.S' 1 (Nat.one_le_of_lt P.two_le_depth) u).card ≤ P.nHigh 1 := by
  intro P _
  change (gcAn c mem u).card ≤ P.nHigh 1
  have hg : P.IsGoodNodeSeed 0 (gcAltTop h c.w mem) (primSetZero P c.S') := hgood
  cases hs0 : gcAltTop h c.w mem with
  | top r₀ =>
    rw [hs0] at hg
    rw [gcCardAn_eq_active, gcActiveOne_eq_load c hs0 u]
    exact (hg (P.childBranch 0 u)).2

private theorem gcFilterKeepZero (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (θ : BridgeSeed (canonicalSchedule h)) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (c.S'.filter fun y => (gcGAlt c mem).nodeAt 1 h1d y = u ∧ keepKey P θ 0 y) =
      (gcGAlt c mem).activeAt c.S' 1 h1d u := by
  ext y
  simp only [Finset.mem_filter, mem_activeAt_iff, keepKey, true_or, and_true]

/-- Safety and framed specification for `checkTopAltProg` at `base = 0`: decides
`IsGoodNodeSeed 0` on the alternate level-`0` seed in `stage1CheckCost P` operations without
modifying the candidate seed. -/
theorem checkTopAlt_spec (c : GlobalSampleCtx h) {s₁ : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s₁.frontier) (hwf : Memory.WellFormed c.w s₁)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s₁.mem) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    let e := canonicalGlobalScanEnv c 0
    CheckTopAltPre c.w e s₁ ∧
    Memory.FramedTriple c.w s₁ (checkTopAltProg e) (stage1CheckCost P)
      (queryModSet h c.w 0) fun res s₂ =>
        s₂.frontier = s₁.frontier ∧
        ModifiesStore (stage1SampleFootprint P)
          (coreView h c.w 0 s₁.mem) (coreView h c.w 0 s₂.mem) ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ P.IsGoodNodeSeed 0
          (extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₂.mem)
          (primSetZero P c.S')) ∧
        extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₂.mem =
          extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₁.mem := by
  intro P _ e
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .bucketCnt) (t1 := 0)
    (Or.inl rfl) (Nat.zero_le _) hfr hwf hrep
  obtain ⟨_, s₂, _, hs_sc, hsc_eq, _, hp⟩ := hsc_ft.exists_eq
  obtain ⟨_, hcv⟩ := canonical_cntRegion_valid h c.u_fit.le
    (hfr.trans_eq hp.frontier_eq.symm) (Or.inl rfl)
  let re : BucketRangeEnv :=
    { cnt :=
        { w := c.w, streamBase := gcSb h c.w,
          cntBitOff := coreStreamCut h CoreRegion.bucketCnt.toFin.val,
          cntBits := ptrBitsOf P, numBuckets := P.numNodes 1 },
      lo := P.nLow 1, hi := P.nHigh 1 }
  obtain ⟨hchk_p, hchk_ft⟩ := checkBucketRangeLoop_spec (r := re) hcv
  refine ⟨?_, ?_⟩
  · rw [← hs_sc] at hchk_p
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hsc_p, hchk_p⟩
  · dsimp only [checkTopAltProg, stage1CheckCost]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hchk_ft.call (c₂ := 0) (Set.empty_subset _)
      fun res t ⟨ht, h01, hiff⟩ _ => Memory.FramedTriple.pure ?_
    subst t
    have halt : gcAltTop h c.w s₂.mem = gcAltTop h c.w s₁.mem := hp.alt_eq
    refine ⟨hp.frontier_eq, hp.mod_store.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <|
      (Set.mem_ofPred_eq.mp hi).imp id Or.inr) subset_rfl, h01, ?_, halt⟩
    change res.2 = 1 ↔ P.IsGoodNodeSeed 0 (gcAltTop h c.w s₂.mem) (primSetZero P c.S')
    rw [halt, hiff]
    cases hs0 : gcAltTop h c.w s₁.mem with
    | top r₀ =>
      have hcnt (u : Fin (P.numNodes 1)) :
          readBitsAt re.cnt.streamBase (re.cnt.cntBitOff + u.val * re.cnt.cntBits)
            re.cnt.cntBits c.w s₂.mem =
            FeistelPerm.bucketLoad (P.routerRound 0 r₀) (primSetZero P c.S')
              (P.childBranch 0 u) :=
        (hp.cnt_eq u).trans ((congrArg Finset.card (gcFilterKeepZero c s₁.mem _ u)).trans
          (gcActiveOne_eq_load c hs0 u))
      refine ⟨fun hall b => ?_, fun hg b hb => ?_⟩
      · let u : Fin (P.numNodes 1) := P.childNodeEquiv 0 (⟨0, P.numNodes_pos 0⟩, b)
        have hu := hall u.val u.isLt
        dsimp only [re] at hu hcnt
        rw [hcnt u] at hu
        dsimp only [u] at hu
        rwa [P.childBranch_childNodeEquiv] at hu
      · have hu := hcnt ⟨b, hb⟩
        dsimp only [re] at hu ⊢
        rw [hu]
        exact hg (P.childBranch 0 ⟨b, hb⟩)

private abbrev GcRoundInv (c : GlobalSampleCtx h) (s₁ sB : Memory.State)
    (k ok : ℕ) (t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let θ := gcTheta h c.w s₁.mem
  t.frontier = s₁.frontier ∧ Memory.WellFormed c.w t ∧
    ModifiesStore (scanFootprint .rootPref) (coreView h c.w 0 sB.mem) (coreView h c.w 0 t.mem) ∧
    (ok = 0 ∨ ok = 1) ∧
    (ok = 1 ↔ ∀ r < k, ∀ u : Fin (P.numNodes 1),
      gcBalAt P θ (gcAo c u) (r + 1) ∧ gcBalAt P θ (gcAn c s₁.mem u) (r + 1))

private theorem gcRootPref_ne {rg : CoreRegion} (h1 : rg ≠ .scratch) (h2 : rg ≠ .items)
    (h3 : rg ≠ .rootPref) : ∀ i, i ∉ (scanFootprint .rootPref).bits rg :=
  fun _ hi => (Set.mem_ofPred_eq.mp hi).elim h1 fun ho => ho.elim h2 h3

private theorem gcRootPref_frame (c : GlobalSampleCtx h) {mB m : ℕ → ℕ}
    (hrepB : TreeMemRep h c.w 0 c.scheme c.st c.padCard mB)
    (hmod : ModifiesStore (scanFootprint .rootPref) (coreView h c.w 0 mB) (coreView h c.w 0 m)) :
    TreeMemRep h c.w 0 c.scheme c.st c.padCard m ∧
    gcAltTop h c.w m = gcAltTop h c.w mB ∧
    gcTheta h c.w m = gcTheta h c.w mB ∧
    ∀ u, gcCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) m u =
      gcCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) mB u := by
  obtain ⟨hhiB, _⟩ := canonical_cntRegion_valid (s := ⟨mB, 0 + totalSpaceWords h c.w⟩)
    h c.u_fit.le le_rfl (Or.inl rfl)
  refine ⟨(globalSample_treeMemRep c hrepB
      (stage2_to_globalSample (gcScanToStage2 (Or.inr rfl) hmod))).1,
    extractAltTop_eq_of_coreModifies h c.u_fit.le hmod
      (gcRootPref_ne (by decide) (by decide) (by decide)),
    extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hmod
      (gcRootPref_ne (by decide) (by decide) (by decide)), fun u => ?_⟩
  have hslot := mul_add_le_of_lt (s := ptrBitsOf (canonicalSchedule h)) u.isLt
  exact readBitsAt_eq_of_coreView
    (off := coreStreamCut h CoreRegion.bucketCnt.toFin.val +
      u.val * ptrBitsOf (canonicalSchedule h))
    h .bucketCnt hmod (canonical_ptrBits_bounds h c.u_fit.le).2 (Nat.le_add_right _ _) (by omega)
    (fun _ _ => gcRootPref_ne (by decide) (by decide) (by decide) _)

private theorem gcBridgeRoundStep_spec (c : GlobalSampleCtx h) {s₁ sB t : Memory.State} {k ok : ℕ}
    (hfr1 : 0 + totalSpaceWords h c.w ≤ s₁.frontier)
    (hrepB : TreeMemRep h c.w 0 c.scheme c.st c.padCard sB.mem)
    (haltB : gcAltTop h c.w sB.mem = gcAltTop h c.w s₁.mem)
    (hθB : gcTheta h c.w sB.mem = gcTheta h c.w s₁.mem)
    (hAn_le : ∀ u, (gcAn c s₁.mem u).card ≤ (canonicalSchedule h).nHigh 1)
    (htotB : ∀ u, gcCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) sB.mem u =
      (gcAn c s₁.mem u).card)
    (hk : k < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hinv : GcRoundInv c s₁ sB k ok t) :
    let P := canonicalSchedule h
    let e := canonicalGlobalScanEnv c 0
    GcBridgeRoundStepPre c.w ((e, k), ok) t ∧
    Memory.FramedTriple c.w t (gcBridgeRoundStepProg ((e, k), ok))
      (scanFilteredCost P + 4 * P.numNodes 1) (queryModSet h c.w 0)
      (GcRoundInv c s₁ sB (k + 1)) := by
  intro P e
  obtain ⟨hfrt, hwft, hmodt, _, hok⟩ := hinv
  obtain ⟨hrept, halt0, hθ0, _⟩ := gcRootPref_frame c hrepB hmodt
  have ⟨halt_t, hθ_t⟩ := And.intro (halt0.trans haltB) (hθ0.trans hθB)
  have hfr_t := hfr1.trans_eq hfrt.symm
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .rootPref) (t1 := k + 1)
    (Or.inr rfl) hk hfr_t hwft hrept
  obtain ⟨okOld, sR, hr_sc, hs_sc, hsc_eq, _, hp⟩ := hsc_ft.exists_eq
  have hmodR := hmodt.trans hp.mod_store
  obtain ⟨_, _, _, hbcR⟩ := gcRootPref_frame c hrepB hmodR
  have hpfR (u : Fin (P.numNodes 1)) :
      gcCntAt h c.w (workRootPrefOffOf P) sR.mem u =
        prefixRoundLoad P (gcTheta h c.w s₁.mem) (gcAn c s₁.mem u) (k + 1) := by
    have hc := hp.cnt_eq u
    dsimp only [gcAltTop, gcTheta, gcSb] at halt_t hθ_t
    rw [halt_t, hθ_t] at hc
    rw [prefixRoundLoad]
    refine hc.trans ((congrArg Finset.card ?_).trans
      (card_primSetAt_one_filter_eq (gcGAlt c s₁.mem) c.S' _ u _).symm)
    ext y
    simp only [Finset.mem_filter, keepKey, Nat.succ_ne_zero, false_or]
    exact Iff.rfl
  obtain ⟨hsafe, hloop⟩ := checkPrefLoop_spec h (tot := fun u => (gcAn c s₁.mem u).card)
    (pf := fun u => prefixRoundLoad P (gcTheta h c.w s₁.mem) (gcAn c s₁.mem u) (k + 1))
    c.u_fit.le (Nat.succ_ne_zero k) hk (hfr_t.trans_eq hp.frontier_eq.symm) hp.ok_bool
    (fun _ => by
      rw [prefixRoundLoad]
      exact Finset.card_filter_le _ _)
    hAn_le (fun u => (hbcR u).trans (htotB u)) hpfR
  have hfit_t1 : Fits c.w (k + 1) :=
    Nat.lt_of_le_of_lt (hk.trans (canonical_two_pow_bridgeStepBits_lt_n h))
      (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ).trans_lt c.u_fit)
  refine ⟨?_, ?_⟩
  · rw [← hr_sc, ← hs_sc] at hsafe
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hfit_t1, hsc_p, hsafe⟩
  · dsimp only [gcBridgeRoundStepProg]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hloop.call (c₂ := 0) (Set.empty_subset _) fun okNew s' ⟨hs', hn01, hniff⟩ _ => ?_
    subst hs'
    have hold : okOld = 1 ↔ ∀ u, gcBalAt P (gcTheta h c.w s₁.mem) (gcAo c u) (k + 1) := by
      have ho := hp.ok_iff
      dsimp only [gcTheta, gcSb] at hθ_t
      dsimp only at ho
      rw [hθ_t] at ho
      simpa only [Nat.succ_ne_zero, false_or] using ho
    by_cases hok1 : ok = 1
    · rw [ite_eq_left hok1]
      exact Memory.FramedTriple.pure ⟨hp.frontier_eq.trans hfrt, hp.wf, hmodR, hn01,
        ⟨fun h1 r hr u => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun hlt => hok.mp hok1 r hlt u)
            fun he => he ▸ ⟨hold.mp (hniff.mp h1).1 u, (hniff.mp h1).2 u⟩,
          fun ha => hniff.mpr ⟨hold.mpr fun u => (ha k (Nat.lt_succ_self k) u).1,
            fun u => (ha k (Nat.lt_succ_self k) u).2⟩⟩⟩
    · rw [ite_eq_right hok1]
      exact Memory.FramedTriple.pure ⟨hp.frontier_eq.trans hfrt, hp.wf, hmodR, Or.inl rfl,
        ⟨fun h01 => absurd h01 Nat.zero_ne_one,
          fun ha => (hok1 (hok.mpr fun r hr => ha r (Nat.lt_succ_of_lt hr))).elim⟩⟩

/-- Safety and framed specification for `checkBridgeProg` at `base = 0`: given a good alternate
level-`0` seed, decides `IsGoodBridgeSeed` in `stage2CheckCost P` operations within
`stage2SampleFootprint` without modifying the candidate bridge seed. -/
theorem checkBridge_spec (c : GlobalSampleCtx h) {s₁ : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s₁.frontier) (hwf : Memory.WellFormed c.w s₁)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s₁.mem)
    (hgood :
      let P := canonicalSchedule h
      P.IsGoodNodeSeed 0
        (extractNodeSeed P 0 (canonicalTreeLayout h c.w 0).mm.streamBase
          (altSeedBaseOffOf P 0) P.cap c.w s₁.mem)
        (primSetZero P c.S')) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w s₁.mem
    let e := canonicalGlobalScanEnv c 0
    CheckBridgePre c.w e s₁ ∧
    Memory.FramedTriple c.w s₁ (checkBridgeProg e) (stage2CheckCost P)
      (queryModSet h c.w 0) fun res s₂ =>
        s₂.frontier = s₁.frontier ∧
        ModifiesStore stage2SampleFootprint (coreView h c.w 0 s₁.mem) (coreView h c.w 0 s₂.mem) ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ IsGoodBridgeSeed P (extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w
            s₂.mem)
          (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
          (fun u => gAlt.primSetAt c.S' 1 h1d u)) ∧
        extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w s₂.mem =
          extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w s₁.mem := by
  intro P _ _ _ e
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .bucketCnt) (t1 := 0)
    (Or.inl rfl) (Nat.zero_le _) hfr hwf hrep
  obtain ⟨_, sB, _, hs_sc, hsc_eq, _, hpB⟩ := hsc_ft.exists_eq
  have htotB (u : Fin (P.numNodes 1)) :
      gcCntAt h c.w (workBucketCntOffOf P) sB.mem u = (gcAn c s₁.mem u).card :=
    (hpB.cnt_eq u).trans ((congrArg Finset.card (gcFilterKeepZero c s₁.mem _ u)).trans
      (gcCardAn_eq_active c s₁.mem u).symm)
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed
    (body := gcBridgeRoundStepProg) (bodySafe := GcBridgeRoundStepPre)
    (env := e) (n := 2 ^ bridgeStepBits P) (init := 1) (s := sB) (GcRoundInv c s₁ sB)
    ⟨hpB.frontier_eq, hpB.wf, ModifiesStore.refl _ _, Or.inr rfl,
      ⟨fun _ _ hr => absurd hr (Nat.not_lt_zero _), fun _ => rfl⟩⟩
    (fun _ hk _ _ hI _ => gcBridgeRoundStep_spec c hfr hpB.tree_rep hpB.alt_eq hpB.bridge_eq
      (card_newRootSet_le_of_good c hgood) htotB hk hI)
    (fun _ _ hI _ => hI)
  refine ⟨?_, ?_⟩
  · rw [← hs_sc] at hsafe
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hsc_p, hsafe⟩
  · dsimp only [checkBridgeProg, stage2CheckCost]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hloop.mono le_rfl fun res s₂ ⟨hfr2, _, hmod2, h01, hiff⟩ => ?_
    have hθ2 : gcTheta h c.w s₂.mem = gcTheta h c.w s₁.mem :=
      (extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hmod2
        (gcRootPref_ne (by decide) (by decide) (by decide))).trans hpB.bridge_eq
    refine ⟨hfr2, (gcScanToStage2 (Or.inl rfl) hpB.mod_store).trans
      (gcScanToStage2 (Or.inr rfl) hmod2), h01, ?_, hθ2⟩
    change res = 1 ↔ IsGoodBridgeSeed P (gcTheta h c.w s₂.mem) (gcAo c) (gcAn c s₁.mem)
    rw [hθ2, hiff]
    exact ⟨fun ha u => ⟨fun t => (ha t.val t.isLt u).1, fun t => (ha t.val t.isLt u).2⟩,
      fun hg r hr u => ⟨(hg u).1 ⟨r, hr⟩, (hg u).2 ⟨r, hr⟩⟩⟩

end CheckerSpecs

/-! ## Section 2: Runtime Arguments and Read-Only Preparation Pass -/

/-- Three-word runtime trigger-key argument record for `exists_sampleGlobalSeeds_core`. -/
structure GlobalSampleArgs where
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  opMode : ℕ
  /-- Trigger key tag (`0` = real key, `1` = sentinel key). -/
  tag : ℕ
  /-- Trigger key index (`< U` when `tag = 0`, `< n` when `tag = 1`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `GlobalSampleArgs`. -/
word_enc_structure encGlobalSampleArgs : GlobalSampleArgs where
  opMode : wordWords, tag : wordWords, idx : wordWords

instance : WordEncoding GlobalSampleArgs := ⟨3, encGlobalSampleArgs⟩

/-- Seventy-two-word raw configuration and trigger-argument input to `exists_globalPrep_code`. -/
structure GlobalRawIn where
  /-- Root-forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Leaf-staging environment (`22` words). -/
  ls : LeafStageEnv
  /-- Level-descriptor lookup environment (`9` words). -/
  de : DescLookupEnv
  /-- Leaf-spillover parameters with `valBound` storing `V - 1` (`5` words). -/
  spRaw : LeafSpillParams
  /-- Bridge-router trinomial scalars (`5` words). -/
  br : BridgeTriScalars
  /-- Universe size minus one (`U - 1`). -/
  uMinus1 : ℕ
  /-- Level-`0` branch bit width `P.branchBits 0`. -/
  branchBits0 : ℕ
  /-- Starting bit offset of `CoreRegion.items`. -/
  itemsBitOff : ℕ
  /-- Starting bit offset of the leaf payload region. -/
  payloadBaseOff : ℕ
  /-- Starting bit offset of the work-path descriptor slot. -/
  wpOff : ℕ
  /-- Starting bit offset of the binomial lookup table. -/
  chooseOff : ℕ
  /-- Starting bit offset of `CoreRegion.altSeeds`. -/
  altSeedOff : ℕ
  /-- Starting bit offset of `CoreRegion.bucketCnt`. -/
  bucketCntOff : ℕ
  /-- Starting bit offset of `CoreRegion.rootPref`. -/
  rootPrefOff : ℕ
  /-- Dictionary capacity `P.cap`. -/
  cap : ℕ
  /-- Level-`1` lower load bound `P.nLow 1`. -/
  nLow1 : ℕ
  /-- Level-`1` upper load bound `P.nHigh 1`. -/
  nHigh1 : ℕ
  /-- Level-`1` slack parameter `P.delta 1`. -/
  delta1 : ℕ
  /-- Bridge-seed bit width `bridgeSeedBitsOf P`. -/
  bridgeSeedBits : ℕ
  /-- Runtime trigger-key arguments (`3` words). -/
  args : GlobalSampleArgs
  deriving DecidableEq

/-- Faithful `72`-word register encoding of `GlobalRawIn`. -/
word_enc_structure encGlobalRawIn : GlobalRawIn where
  fe : encRootForestEnv, ls : encLeafStageEnv, de : encDescLookupEnv, spRaw : encLeafSpillParams,
  br : encBridgeTriScalars, uMinus1 : wordWords, branchBits0 : wordWords, itemsBitOff : wordWords,
  payloadBaseOff : wordWords, wpOff : wordWords, chooseOff : wordWords, altSeedOff : wordWords,
  bucketCntOff : wordWords, rootPrefOff : wordWords, cap : wordWords, nLow1 : wordWords,
  nHigh1 : wordWords, delta1 : wordWords, bridgeSeedBits : wordWords, args : encGlobalSampleArgs

instance : WordEncoding GlobalRawIn := ⟨72, encGlobalRawIn⟩

/-- Eighty-word prepared environment emitted by `exists_globalPrep_code`, storing the three
`SampleBitEnv` scalars individually so both sampling stages can reindex directly into it. -/
structure GlobalPrepOut where
  /-- Prepared `75`-word filtered-scan environment. -/
  env : GlobalScanEnv
  /-- Unified bitstream base word address. -/
  sbStream : ℕ
  /-- Machine word width in bits. -/
  sbW : ℕ
  /-- Constant `1` for `SampleBitEnv.oneConst`. -/
  sbOne : ℕ
  /-- Level-`0` node-seed bit width `P.nodeHashSeedBits 0`. -/
  topSeedBits : ℕ
  /-- Bridge-seed bit width `bridgeSeedBitsOf P`. -/
  bridgeSeedBits : ℕ
  deriving DecidableEq

/-- Faithful `80`-word register encoding of `GlobalPrepOut`. -/
word_enc_structure encGlobalPrepOut : GlobalPrepOut where
  env : encGlobalScanEnv, sbStream : wordWords, sbW : wordWords, sbOne : wordWords,
  topSeedBits : wordWords, bridgeSeedBits : wordWords

instance : WordEncoding GlobalPrepOut := ⟨80, encGlobalPrepOut⟩

private abbrev gcPrepLoc (r : GlobalRawIn) : LevelDescLoc :=
  { streamBase := r.de.sc.streamBase, descBaseOff := r.de.descBaseOff,
    fieldBits := r.de.descFieldBits, wordBits := r.de.sc.w, level := 0 }

private abbrev gcMkPrepOut (r : GlobalRawIn)
    (vVal stride q tBr vLow xL xR topBits : ℕ) : GlobalPrepOut :=
  { env :=
      { hv :=
          { fe := r.fe, ls := r.ls,
            sp :=
              { w := r.spRaw.w, valBound := vVal, muLo := r.spRaw.muLo,
                muHi := r.spRaw.muHi, memBits := r.spRaw.memBits },
            de := r.de,
            buf :=
              { w := r.fe.w, streamBase := r.fe.streamBase, itemsBitOff := r.itemsBitOff,
                fieldBits := r.de.descFieldBits, stride := stride },
            payloadBaseOff := r.payloadBaseOff, wpOff := r.wpOff,
            chooseOff := r.chooseOff, valLowBits := vLow },
        br := r.br, altSeedOff := r.altSeedOff, bucketCntOff := r.bucketCntOff,
        rootPrefOff := r.rootPrefOff, cap := r.cap, nLow1 := r.nLow1, nHigh1 := r.nHigh1,
        q := q, tBr := tBr, opMode := r.args.opMode, xL := xL, xR := xR },
    sbStream := r.fe.streamBase, sbW := r.fe.w, sbOne := 1,
    topSeedBits := topBits, bridgeSeedBits := r.bridgeSeedBits }

private def gcPrepProg (r : GlobalRawIn) : Memory.Prog GlobalPrepOut := do
  let uVal := r.uMinus1 + 1
  let vVal := r.spRaw.valBound + 1
  let stride := 6 * r.de.descFieldBits + 1
  let q := r.delta1 >>> 2
  let tBr := 1 <<< r.br.sOut
  let sp0 ← paddedSplitZeroGenProg ((uVal, r.branchBits0), (r.args.tag, r.args.idx))
  let d0 ← readLevelDescGenProg (gcPrepLoc r)
  let vLow ← if r.fe.valBits ≤ r.spRaw.memBits then pure r.fe.valBits else pure r.spRaw.memBits
  pure (gcMkPrepOut r vVal stride q tBr vLow sp0.1 sp0.2 d0.nodeHashSeedBits)

private def GcPrepPre (w : ℕ) (r : GlobalRawIn) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (paddedSplitZeroGenProg
    ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)))
  3 ≤ w ∧ Fits w (r.uMinus1 + 1) ∧ Fits w (r.spRaw.valBound + 1) ∧
  Fits w (6 * r.de.descFieldBits + 1) ∧ Fits w (1 <<< r.br.sOut) ∧
  PaddedSplitZeroPre w ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)) s ∧
  LevelDescAccessPre w (gcPrepLoc r) s1

private theorem realizesBounded_gcPrep :
    RealizesBounded .exact gcPrepProg encode encode GcPrepPre (fun _ _ => 0) := by
  realize [realizesBounded_paddedSplitZeroGen, realizesBounded_readLevelDescGen]
  all_goals
    obtain ⟨hw3, hu, hv, hst, ht, hps, hld⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first | exact hps | exact hld | wram_omega [h8, hu, hv, hst, ht]

/-- Canonical `base = 0` `GlobalRawIn` bundle for a `GlobalSampleCtx`. -/
@[expose] def canonicalGlobalRawIn {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) : GlobalRawIn :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h c.w 0
  { fe := tl.fe, ls := tl.leafStageEnv, de := descEnvOf tl,
    spRaw :=
      { w := tl.sp.w, valBound := V - 1, muLo := tl.sp.muLo,
        muHi := tl.sp.muHi, memBits := tl.sp.memBits },
    br := canonicalBridgeTriScalars P, uMinus1 := U - 1, branchBits0 := P.branchBits 0,
    itemsBitOff := workSubtreeItemsOffOf P, payloadBaseOff := payloadBaseOffOf h,
    wpOff := workPathOffOf P, chooseOff := chooseTabOffOf P,
    altSeedOff := altSeedRegionOffOf P, bucketCntOff := workBucketCntOffOf P,
    rootPrefOff := workRootPrefOffOf P, cap := P.cap, nLow1 := P.nLow 1, nHigh1 := P.nHigh 1,
    delta1 := P.delta 1, bridgeSeedBits := bridgeSeedBitsOf P,
    args := ⟨c.opMode, c.tag, c.idx⟩ }

/-- Canonical `base = 0` `GlobalPrepOut` bundle for a `GlobalSampleCtx`. -/
@[expose] def canonicalGlobalPrepOut {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) : GlobalPrepOut :=
  let P := canonicalSchedule h
  { env := canonicalGlobalScanEnv c 0,
    sbStream := (canonicalTreeLayout h c.w 0).mm.streamBase, sbW := c.w, sbOne := 1,
    topSeedBits := P.nodeHashSeedBits 0, bridgeSeedBits := bridgeSeedBitsOf P }

/-- Coordinates of the Stage 1 and Stage 2 seed offsets and bit widths inside
`encGlobalPrepOut (canonicalGlobalPrepOut c)`. -/
theorem canonicalGlobalPrepOut_slots {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) :
    let P := canonicalSchedule h
    let po := canonicalGlobalPrepOut c
    encGlobalPrepOut po 64 = altSeedBaseOffOf P 0 ∧
    encGlobalPrepOut po 78 = P.nodeHashSeedBits 0 ∧
    encGlobalPrepOut po 59 = workBridgeSeedOffOf P ∧
    encGlobalPrepOut po 79 = bridgeSeedBitsOf P := by
  intro P po
  have h78 : po.topSeedBits = P.nodeHashSeedBits 0 := rfl
  have h79 : po.bridgeSeedBits = bridgeSeedBitsOf P := rfl
  exact ⟨(encGlobalPrepOut_env po 64).trans
      ((encGlobalScanEnv_coord_64 po.env).trans (altSeedBaseOffOf_zero P).symm),
    (encGlobalPrepOut_coord_78 po).trans h78,
    (encGlobalPrepOut_env po (Fin.castAdd 11 (Fin.natAdd 59 (0 : Fin 5)))).trans
      ((encGlobalScanEnv_br po.env 0).trans (encBridgeTriScalars_coord_0 po.env.br)),
    (encGlobalPrepOut_coord_79 po).trans h79⟩

private theorem gcPrep_spec {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) {s : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s.mem) :
    let r := canonicalGlobalRawIn c
    GcPrepPre c.w r s ∧
    Memory.FramedTriple c.w s (gcPrepProg r) 48 ∅ fun out t =>
      out = canonicalGlobalPrepOut c ∧ t = s := by
  intro r
  let P := canonicalSchedule h
  have hpf := canonical_preForest_ctx h c.u_fit.le
  have hfr_fbo := canonical_forest_frontier hfr
  have ⟨hn, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hU_eq : U - 1 + 1 = U := Nat.sub_add_cancel (by omega)
  have hV_eq : V - 1 + 1 = V := Nat.sub_add_cancel h.val_pos
  have hV_p : V - 1 + 1 = P.valBound := hV_eq.trans (canonicalSchedule_valBound h).symm
  have hq : P.delta 1 >>> 2 = P.delta 1 / 4 := Nat.shiftRight_eq_div_pow _ 2
  have htBr : 1 <<< bridgeStepBits P = 2 ^ bridgeStepBits P := Nat.one_shiftLeft _
  have htBr_fit : Fits c.w (2 ^ bridgeStepBits P) :=
    (canonical_two_pow_bridgeStepBits_lt_n h).trans
      (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h2n).trans_lt c.u_fit)
  have hw11 := harvest_eleven_le_w h c.u_fit.le
  obtain ⟨hd_bd, hd_pre⟩ := levelDesc_access_of_le (wordBits := c.w) rfl hpf.fb_pos hpf.fb_le_w
    hpf.desc_le_fbo hpf.fit_fbo hfr_fbo (Nat.zero_le P.depth)
  obtain ⟨hps_p, hps_v⟩ := paddedSplitZero_of_keyEnc h c.u_fit c.key_enc s
  have hps_ft := paddedSplitZero_framedTriple c.w U (P.branchBits 0) c.tag c.idx s
  obtain ⟨sp0, _, _, hs_p, hps_eq, _, hpsv, ht_p⟩ := hps_ft.exists_eq
  rw [ht_p] at hs_p hps_eq
  have hd_ft := readLevelDesc_framedTriple (w := c.w) (loc := gcPrepLoc r) rfl hpf.fb_pos hd_bd
    hpf.w_pos hfr_fbo
  have hd_bits : (readLevelDescPure (gcPrepLoc r) s.mem).nodeHashSeedBits =
      P.nodeHashSeedBits 0 := by
    have hrow : readLevelDescPure (gcPrepLoc r) s.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0 :=
      hrep.descRep 0 (Nat.zero_le _)
    rw [hrow]
    rfl
  have harg : ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)) =
      ((U, P.branchBits 0), (c.tag, c.idx)) := by
    dsimp only [r, canonicalGlobalRawIn]
    rw [hU_eq]
  refine ⟨?_, ?_⟩
  · dsimp only [GcPrepPre]
    rw [harg, hs_p]
    exact ⟨by omega, hU_eq.trans_lt c.u_fit, hV_eq.trans_lt c.v_fit, hpf.fits_stride,
      htBr.trans_lt htBr_fit, hps_p, hd_pre⟩
  · dsimp only [gcPrepProg]
    rw [harg]
    refine hps_eq.call_eq (c₂ := 48) subset_rfl ?_
    refine hd_ft.call_eq (c₂ := 0) subset_rfl ?_
    have hfin {v : ℕ} (hv : v = min r.fe.valBits r.spRaw.memBits) :
        gcMkPrepOut r (r.spRaw.valBound + 1) (6 * r.de.descFieldBits + 1) (r.delta1 >>> 2)
          (1 <<< r.br.sOut) v sp0.1 sp0.2
          (readLevelDescPure (gcPrepLoc r) s.mem).nodeHashSeedBits =
          canonicalGlobalPrepOut c := by
      rw [hv, hpsv, hps_v, hd_bits]
      dsimp only [gcMkPrepOut, r, canonicalGlobalRawIn, canonicalBridgeTriScalars, P]
        at hq htBr hV_p ⊢
      rw [hV_p, hq, htBr]
      rfl
    by_cases hle : r.fe.valBits ≤ r.spRaw.memBits
    · rw [ite_eq_left hle, pure_bind]
      exact Memory.FramedTriple.pure ⟨hfin (Nat.min_eq_left hle).symm, rfl⟩
    · rw [ite_eq_right hle, pure_bind]
      exact Memory.FramedTriple.pure ⟨hfin (Nat.min_eq_right (Nat.le_of_not_le hle)).symm, rfl⟩

/-- Parameter-free, width-free (`¬ReadsWidth`) read-only flat emitter converting
`canonicalGlobalRawIn c` into `canonicalGlobalPrepOut c` in at most `49 * Cp` steps without
modifying memory or the frontier. -/
theorem exists_globalPrep_code :
    ∃ (nP Cp : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 72 → Fin r) →
        (Fin (80 + nP + 1) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr : Fin r) (src : Fin 72 → Fin r) (tmp : Fin (80 + nP + 1) → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        (∀ j, tmp j ≠ fr) → (∀ i, src i ≠ fr) →
        ¬(emit fr src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ src = encode (canonicalGlobalRawIn c) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ y : Cslib.WordRAM.Data r,
            ExecBounded c.w (x.regs fr) (emit fr src tmp) x y (49 * Cp) ∧
            y.regs fr = x.regs fr ∧ y.mem = x.mem ∧
            (∀ j : Fin 80, y.regs (tmp (Fin.castAdd (nP + 1) j)) =
              encGlobalPrepOut (canonicalGlobalPrepOut c) j) ∧
            ∀ i, i ≠ fr → (∀ j, tmp j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨nP, Cp, emitP, hP⟩ := realizesBounded_gcPrep
  refine ⟨nP, Cp, emitP, fun {r} fr src tmp hti hst htf hsf => ?_⟩
  obtain ⟨hnw, hrun⟩ := hP fr src tmp hti hst htf hsf
  refine ⟨hnw, fun {_ _ _ _ _ _ _ _ h} c x hxb hfr hin hrep => ?_⟩
  obtain ⟨hpre, hft⟩ := gcPrep_spec c (s := memoryState fr x) hfr hrep
  obtain ⟨hvh, hcost, _, hres, hst'⟩ := framedTriple_iff_realization.mp hft
  obtain ⟨y, hex, hms, hout, hreg⟩ := hrun c.w (canonicalGlobalRawIn c) x hxb hin hpre hvh
  have hms' : memoryState fr y = memoryState fr x :=
    hms.trans ((Realization.clientState_width c.w _ _).trans hst')
  have hy_fr : y.regs fr = x.regs fr := congrArg Memory.State.frontier hms'
  exact ⟨y, (hex.mono_bound hy_fr.le).mono ((Nat.mul_le_mul_left Cp
      (Nat.add_le_add_right (Nat.add_le_add_right hcost 0) 1)).trans_eq (Nat.mul_comm Cp 49)),
    hy_fr, congrArg Memory.State.mem hms',
    fun j => (hout j).trans (congrArg (fun o => encGlobalPrepOut o j)
      ((Realization.clientResult_width c.w _ _).trans hres)), hreg⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
