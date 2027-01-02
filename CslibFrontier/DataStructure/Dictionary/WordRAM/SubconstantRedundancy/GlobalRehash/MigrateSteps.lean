/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
import CslibFrontier.Tactic.RealizeStore

/-!
# Global Rehash: Trigger Preprocessing and Departing-Key Scan Steps

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash migration). Defines the `FindDepArgs`, `FindDepOut`, and `FindDepCtx`
contracts (`FindDepOutOk`), the `PrepTrigArgs` and `PrepTrigOut` contracts, and the two-port
`coreSig` store programs `prepTrigger` (`loadCfgSlice 92 0`, `17` of `95` slots consumed) and
`findDeparting` (`loadCfgSlice 92 1`, `54` of `95` slots consumed, writing only
`CoreRegion.scratch` and `CoreRegion.items` within `harvestFootprint ∅`), together with their
`work = 0` `Store.Realizes coreSig .exact` certificates and framed `Store.StoreTriple`
specifications. Internal two-router evaluation and `forRangeFoldProg` scan helpers stay private to
this module.

## Main definitions

* `FindDepArgs`, `encFindDepArgs`, `FindDepOut`, `encFindDepOut`, `FindDepCtx`, `FindDepOutOk`:
  `5`-word input, `6`-word output, faithful `WordEncoding`s, `TreeMemRep`-free entry context, and
  exposed found/not-found specification for `findDeparting`.
* `PrepTrigArgs`, `encPrepTrigArgs`, `PrepTrigOut`, `encPrepTrigOut`, `prepTrigger`,
  `PrepTrigStorePre`: `2`-word-to-`6`-word trigger-key preprocessing step on `coreSig`.
* `findDeparting`, `FindDepStorePre`: `5`-word-to-`6`-word departing-key scan and reroute step on
  `coreSig`.

## Main results

* `realizes_prepTrigger`, `prepTrigger_storeTriple`: `Store.Realizes` certificate and
  `188 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap` specification for `prepTrigger`.
* `realizes_findDeparting`, `findDeparting_storeTriple`: `Store.Realizes` certificate and
  `188 + scanRootCost P` specification for `findDeparting`.

## Implementation notes

* `prepTrigger` splits the trigger key with `paddedSplitZeroGenProg` so `U + n` is never formed.
* `findDeparting` runs the internal `bridgeRound` scan loop and deferred two-router tail inside
  `CoreRegion.scratch` and `CoreRegion.items`, keeping its footprint within `harvestFootprint ∅`.
* `Tactic.RealizeStore` is kept as a private `import` so downstream modules do not pull it in.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream ClmulTabProg DfsCoordSpec
open Layout LeafMinimap LeafSpillover Ops RootStorage RouterEvalProg StepCoordProg
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace TrinomialEvalProg
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

private abbrev mfRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev mfSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-! ## Section 1: Shared Two-Router and Departing-Key Scan Internals -/

/-- Build the level-`0` router descriptor and evaluate both the primary and alternate level-`0`
routers on packed coordinate `z`. -/
private def bothRoutersProg : (DescLookupEnv × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((de, altOff), z) => do
    let p0 ← buildPrimZeroOneGenProg de
    let h0 ← routerRoundGenProg (p0.topRouter, z)
    let h1 ← routerRoundGenProg (setRouterBitOff p0.topRouter altOff, z)
    pure (h0, h1)

/-- Non-exposed safety domain for `bothRoutersProg`, discharged by `bothRouters_spec`. -/
private def BothRoutersPre (w : ℕ) : (DescLookupEnv × ℕ) × ℕ → Memory.State → Prop
  | ((de, altOff), z), s =>
    let pB := buildPrimZeroOneGenProg de
    let rp0 := (mfRes s pB).topRouter
    let s1 := mfSt s pB
    let s2 := mfSt s1 (routerRoundGenProg (rp0, z))
    BuildZeroOneStepPre w de s ∧ RouterRoundPre w (rp0, z) s1 ∧
      RouterRoundPre w (setRouterBitOff rp0 altOff, z) s2

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `bothRoutersProg`. -/
private theorem realizesBounded_bothRouters :
    RealizesBounded .exact bothRoutersProg encode encode BothRoutersPre (fun _ _ => 0) := by
  realize [realizesBounded_buildPrimZeroOneGen, realizesBounded_routerRoundGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, _⟩
    obtain ⟨_, _, _⟩ := h
    assumption

/-- Five-word runtime input `(u1, round, op, uXOld, zX)` for `findDeparting`. -/
structure FindDepArgs where
  /-- Level-`1` root index to scan. -/
  u1 : ℕ
  /-- Current bridge round index. -/
  round : ℕ
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  op : ℕ
  /-- Old level-`1` root index of the trigger key. -/
  uXOld : ℕ
  /-- Packed level-`1` primitive coordinate of the trigger key. -/
  zX : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `FindDepArgs`. -/
word_enc_structure encFindDepArgs : FindDepArgs where
  u1 : wordWords, round : wordWords, op : wordWords, uXOld : wordWords, zX : wordWords

instance : WordEncoding FindDepArgs := ⟨5, encFindDepArgs⟩

/-- Six-word output `(found, xL, xR, z, vNew, doPush)` of `findDeparting`. -/
structure FindDepOut where
  /-- Tag: `1` when a departing item in `round` was found, `0` otherwise. -/
  found : ℕ
  /-- Left coordinate `primXL p` of the found item (or `0`). -/
  xL : ℕ
  /-- Right coordinate `primXR p` of the found item (or `0`). -/
  xR : ℕ
  /-- Packed coordinate `(prim1ToRouterRight P p).val` of the found item (or `0`). -/
  z : ℕ
  /-- Destination level-`1` root index under the alternate level-`0` seed (or `0`). -/
  vNew : ℕ
  /-- Push flag: when `found = 1`, `0` if `op = 2`, `u1 = uXOld`, and `z = zX`, else `1`; `0` when
  `found = 0`. -/
  doPush : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `FindDepOut`. -/
word_enc_structure encFindDepOut : FindDepOut where
  found : wordWords, xL : wordWords, xR : wordWords, z : wordWords,
  vNew : wordWords, doPush : wordWords

instance : WordEncoding FindDepOut := ⟨6, encFindDepOut⟩

/-- Return `0` when `op = 2 ∧ u1 = uXOld ∧ z = zX` (skip deleted trigger), else `1`. -/
private def findDepDoPushProg : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | ((op, u1), (uXOld, (z, zX))) =>
    if op = 2 then
      if u1 = uXOld then
        if z = zX then pure 0 else pure 1
      else pure 1
    else pure 1

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `findDepDoPushProg`. -/
private theorem realizesBounded_findDepDoPush :
    RealizesBounded .exact findDepDoPushProg encode encode (fun w _ _ => 2 ≤ w) (fun _ _ => 0) := by
  realize
  all_goals
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos h
    wram_omega [h4]

/-- Seventeen-word environment for the per-item departing-key `bridgeRound` scan step. -/
private structure FindDepStepEnv where
  /-- Harvested item-buffer environment. -/
  buf : ItemBufEnv
  /-- Bridge-seed trinomial evaluation parameters. -/
  tp : TrinomialEvalParams
  /-- Level-`1` identifier bit width `P.idBits 1`. -/
  idBits1 : ℕ
  /-- Target bridge round index. -/
  round : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `FindDepStepEnv`. -/
private word_enc_structure encFindDepStepEnv : FindDepStepEnv where
  buf : encItemBufEnv, tp : encTrinomialEvalParams, idBits1 : wordWords, round : wordWords

private instance : WordEncoding FindDepStepEnv := ⟨17, encFindDepStepEnv⟩

/-- Four-word accumulator `(found, xL, xR, z)` for the departing-key scan loop. -/
private structure FindDepAcc where
  /-- Tag: `1` once an item in `round` has been seen, `0` otherwise. -/
  found : ℕ
  /-- Left coordinate `primXL p` of the recorded item (or `0`). -/
  xL : ℕ
  /-- Right coordinate `primXR p` of the recorded item (or `0`). -/
  xR : ℕ
  /-- Packed coordinate `(prim1ToRouterRight P p).val` of the recorded item (or `0`). -/
  z : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `FindDepAcc`. -/
private word_enc_structure encFindDepAcc : FindDepAcc where
  found : wordWords, xL : wordWords, xR : wordWords, z : wordWords

private instance : WordEncoding FindDepAcc := ⟨4, encFindDepAcc⟩

/-- Read harvested item `i`'s primitive-ID pair, evaluate `bridgeRound`, and record it when it
matches `e.round`. -/
private def findDepStepProg : (FindDepStepEnv × ℕ) × FindDepAcc → Memory.Prog FindDepAcc
  | ((e, i), acc) => do
    let b := e.buf.itemsBitOff + i * e.buf.stride
    let f0 ← readBitsAtGenProg ⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩
    let f1 ← readBitsAtGenProg ⟨e.buf.streamBase, b + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let z := f0 + (f1 <<< e.idBits1)
    let br ← evalTrinomialGenProg (e.tp, z)
    if br = e.round then pure ⟨1, f0, f1, z⟩ else pure acc

/-- Non-exposed per-item safety domain for `findDepStepProg`. -/
private def FindDepStepPre (w : ℕ) : (FindDepStepEnv × ℕ) × FindDepAcc → Memory.State → Prop
  | ((e, i), _), s =>
    let b := e.buf.itemsBitOff + i * e.buf.stride
    let a0 : BitAccess := ⟨e.buf.streamBase, b, e.buf.fieldBits, e.buf.w⟩
    let a1 : BitAccess := ⟨e.buf.streamBase, b + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    let s1 := mfSt s (readBitsAtGenProg a0)
    let s2 := mfSt s1 (readBitsAtGenProg a1)
    let z := mfRes s (readBitsAtGenProg a0) + (mfRes s1 (readBitsAtGenProg a1) <<< e.idBits1)
    1 ≤ w ∧ Fits w (b + e.buf.fieldBits) ∧ BitAccessPre w a0 s ∧ BitAccessPre w a1 s1 ∧
      Fits w z ∧ EvalTrinomialPre w (e.tp, z) s2

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `findDepStepProg`. -/
private theorem realizesBounded_findDepStep :
    RealizesBounded .exact findDepStepProg encode encode FindDepStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_evalTrinomialGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, _⟩
    obtain ⟨hw1, hfb, _, _, hfz, _⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | assumption | wram_omega [h2, hfb, hfz]

/-- Every call to `findDepStepProg` performs at least one memory operation. -/
private theorem one_le_memoryCost_findDepStep (x : (FindDepStepEnv × ℕ) × FindDepAcc)
    (s : Memory.State) :
    1 ≤ memoryCost (findDepStepProg x) s := by
  rcases x with ⟨⟨_, _⟩, _⟩
  exact one_le_memoryCost_bind_left (by
    rw [memoryCost_readBitsAtGenProg]
    omega)

/-- Exposed safety side conditions for the `acc.found = 1` reroute branch after the scan loop. -/
private def FindDepFoundPre (w : ℕ) (de : DescLookupEnv) (altOff u1 z : ℕ)
    (s : Memory.State) : Prop :=
  let hh := (Memory.spec 0).clientResult s (bothRoutersProg ((de, altOff), z))
  BothRoutersPre w ((de, altOff), z) s ∧
    Fits w (u1 ^^^ hh.1) ∧ Fits w ((u1 ^^^ hh.1) ^^^ hh.2)

/-! ## Section 2: Scratch Footprint, Two-Router, Loop, and Tail Specifications -/

section FindSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Non-resizing `CoreRegion` footprint touching only `CoreRegion.scratch`. -/
private def scratchOnlyFp : StoreFootprint CoreRegion where
  bits | .scratch => Set.univ | _ => ∅
  resize := ∅

/-- Every `CoreRegion` other than `CoreRegion.scratch` is untouched by `scratchOnlyFp`. -/
private theorem scratchOnlyFp_not_mem {rg : CoreRegion} (hne : rg ≠ .scratch) (i : ℕ) :
    i ∉ scratchOnlyFp.bits rg := by
  cases rg with
  | scratch => exact absurd rfl hne
  | _ => exact Set.notMem_empty i

/-- Lift a flat `base = 0` scratch-word mutation into `ModifiesStore scratchOnlyFp`. -/
private theorem scratchOnlyFp_of_mod {w : ℕ} {s s' : Memory.State}
    (hm : Memory.Modifies (Set.Ico 0 (0 + scratchWords (canonicalSchedule h) w)) s s')
    (hfr : 0 + totalSpaceWords h w ≤ s.frontier) :
    ModifiesStore scratchOnlyFp (coreView h w 0 s.mem) (coreView h w 0 s'.mem) :=
  coreModifies_of_scratch h scratchOnlyFp (fun _ => trivial) hm hfr

/-- Canonical safety precondition and `96 + 2 * routerRoundCostBound P 0 P.cap`
`Memory.FramedTriple` for `bothRoutersProg`. -/
private theorem bothRouters_spec {w : ℕ} {s : Memory.State}
    {seeds : (canonicalSchedule h).SeedAssignment}
    (hU : U ≤ 2 ^ w) (hfr : 0 + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hrdy : SeedsAndDescReady h w 0 seeds s.mem)
    (zf : Fin ((canonicalSchedule h).routerRightUniv 0)) :
    let P := canonicalSchedule h
    let h0d := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
    let arg := ((descEnvOf (canonicalTreeLayout h w 0), altSeedRegionOffOf P), zf.val)
    BothRoutersPre w arg s ∧
    Memory.FramedTriple w s (bothRoutersProg arg) (96 + 2 * routerRoundCostBound P 0 P.cap)
      (Set.Ico 0 (0 + scratchWords P w)) fun hh t =>
        hh.1 = (P.routerRound 0 (P.routerSeedOfNodeSeed h0d
          (seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)) zf).val ∧
        hh.2 = (P.routerRound 0 (P.routerSeedOfNodeSeed h0d (altTopSeedOf h w s.mem)) zf).val ∧
        Fits w hh.1 ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t := by
  intro P h0d arg
  obtain ⟨hs0, ha0⟩ := seedBaseOffOf_add_nodeHashSeedBits_le P (Nat.zero_le _) (P.numNodes_pos 0)
  simp only [Nat.zero_mul, Nat.add_zero] at hs0 ha0
  obtain ⟨hbp_p, hbp_ft⟩ := buildPrimZeroOne_raw_spec hU hfr hrdy.descRep
  obtain ⟨p0, _, hr_b, hs_b, hb_eq, _, hp0, ht_b⟩ := hbp_ft.exists_eq
  rw [ht_b] at hs_b hb_eq
  let rp (off : ℕ) := mkRouterEvalParams P 0 w (canonicalTreeLayout h w 0).mm.streamBase off
    (canonicalTreeLayout h w 0).dfs.sc.clmulBase 0 P.cap
  have hp0_top : p0.topRouter = rp (seedBaseOffOf P 0) := by
    rw [hp0]
    rfl
  have hset : setRouterBitOff (rp (seedBaseOffOf P 0)) (altSeedRegionOffOf P) =
      rp (altSeedBaseOffOf P 0) := by
    simp only [altSeedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    rfl
  obtain ⟨hr0_p, hr0_ft⟩ := routerZero_spec hU hfr hwf hrdy.clmulRep
    (hs0.trans (coreStreamCut_mono h (by decide : 5 ≤ 23))) zf
  obtain ⟨h0, s1, _, hs_0, h0_eq, hm0, hh0, hh0_fit, hfr1, hwf1⟩ := hr0_ft.exists_eq
  have hsc0 := scratchOnlyFp_of_mod hm0 hfr
  have hcl1 := rebuild_clmul_of_mod h hU hsc0 (Set.notMem_empty _)
    (scratchOnlyFp_not_mem (by decide)) hrdy.clmulRep
  have halt1 : altTopSeedOf h w s1.mem = altTopSeedOf h w s.mem :=
    extractAltTop_eq_of_coreModifies h hU hsc0 (scratchOnlyFp_not_mem (by decide))
  obtain ⟨hr1_p, hr1_ft⟩ := routerZero_spec hU (hfr.trans_eq hfr1.symm) hwf1 hcl1
    (ha0.trans (coreStreamCut_mono h (by decide : 6 ≤ 23))) zf
  have htop : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 (canonicalTreeLayout h w 0).mm.streamBase
        (seedBaseOffOf P 0) P.cap w s.mem := by
    rw [← hrdy.seeds_eq]
    simp only [extractAllSeeds, seedNodeBitOff, seedLevelBaseOff, ↓reduceIte, Nat.zero_mul,
      Nat.add_zero, P]
  refine ⟨?_, ?_⟩
  · dsimp only [BothRoutersPre, mfRes, mfSt, arg]
    rw [hr_b, hs_b, hp0_top, hset]
    dsimp only [rp, P] at hs_0 ⊢
    rw [hs_0]
    exact ⟨hbp_p, hr0_p, hr1_p⟩
  · dsimp only [bothRoutersProg, arg]
    refine (hb_eq.call_eq (Set.empty_subset _) ?_).mono
      (show 96 + (routerRoundCostBound P 0 P.cap + routerRoundCostBound P 0 P.cap) ≤ _ by omega)
      fun _ _ hx => hx
    rw [hp0_top, hset]
    refine h0_eq.call_eq (c₂ := routerRoundCostBound P 0 P.cap) Set.Subset.rfl ?_
    refine hr1_ft.call (c₂ := 0) Set.Subset.rfl
      fun h1 _ ⟨hh1, _, hfr2, hwf2⟩ _ => Memory.FramedTriple.pure ?_
    refine ⟨?_, ?_, hh0_fit, hfr2.trans hfr1, hwf2⟩
    · rw [htop]
      exact hh0
    · rw [← halt1]
      exact hh1

/-- Memory-only `TreeMemRep`-free entry context for `findDeparting_storeTriple` at root `u₁`. -/
structure FindDepCtx (c : GlobalSampleCtx h) (seeds : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (st : (canonicalSchedule h).TreeState) (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready. -/
  ready : SeedsAndDescReady h c.w 0 seeds mem
  /-- Shared leaf minimap lookup tables are valid. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h c.w 0).mm
    (leafX (canonicalSchedule h)) c.scheme mem
  /-- Persistent Pascal binomial table `chooseTab` is valid. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h c.w 0).mm (canonicalTreeLayout h c.w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem
  /-- Level-`1` root-subtree representation of `u₁`. -/
  subtree_rep : RootSubtreeRep (canonicalSchedule h) c.w c.scheme st u₁ (cnts u₁.val)
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h c.w 0 mem)) (vals u₁.val)
  /-- Shared doubled root value pool representation. -/
  pool_rep : SharedRootPoolRep h c.w cnts vals
    (coreView h c.w 0 mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h c.w 0 mem))
  /-- Per-node storage semantics across `P.InSubtree 1 u₁`. -/
  node_sem : ∀ j (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree 1 u₁ j v →
    NodeStoreSem seeds S_dom sl valOf h1j hjd v
      (st.nodeDom j h1j hjd v) (st.nodeQuery c.scheme j h1j hjd v)
  /-- Storage levels of keys active at `(1, u₁)` lie in `[1, P.depth]`. -/
  sl_bounds : ∀ y ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
    1 ≤ sl y ∧ sl y ≤ (canonicalSchedule h).depth
  /-- Active load at `(1, u₁)` is at most `P.nHigh 1`. -/
  load_le : (seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card ≤
    (canonicalSchedule h).nHigh 1

/-- Non-exposed prefix-scan accumulator invariant for `findDepLoop_spec`. -/
private def FindDepAccOk (P : TreeSchedule) (θ : BridgeSeed P (bridgeStepBits P)) (round : ℕ)
    (recs : List (EmittedRec P)) (k : ℕ) (acc : FindDepAcc) : Prop :=
  (acc.found = 0 ∧ ∀ (i : ℕ) (hi : i < recs.length), i < k →
      (bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P (recs[i]'hi).key)).val ≠ round) ∨
  (∃ (i : ℕ) (hi : i < recs.length), i < k ∧
    let p := prim1OfPaddedKey P (recs[i]'hi).key
    (bridgeRound P (bridgeStepBits P) θ p).val = round ∧
    acc = ⟨1, primXL p, primXR p, (prim1ToRouterRight P p).val⟩)

private theorem ms_acc_step {P : TreeSchedule} {θ : BridgeSeed P (bridgeStepBits P)}
    {round k rv : ℕ}
    {recs : List (EmittedRec P)} {acc : FindDepAcc} (hk : k < recs.length)
    (hacc : FindDepAccOk P θ round recs k acc)
    (hbr : rv = (bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P (recs[k]'hk).key)).val) :
    let p := prim1OfPaddedKey P (recs[k]'hk).key
    (rv = round → FindDepAccOk P θ round recs (k + 1)
      ⟨1, primXL p, primXR p, (prim1ToRouterRight P p).val⟩) ∧
    (rv ≠ round → FindDepAccOk P θ round recs (k + 1) acc) := by
  refine ⟨fun heq => Or.inr ⟨k, hk, Nat.lt_succ_self k, hbr.symm.trans heq, rfl⟩,
    fun hne => hacc.imp ?_ ?_⟩
  · rintro ⟨h0, hall⟩
    refine ⟨h0, fun i hi hik => (Nat.lt_succ_iff_lt_or_eq.mp hik).elim (hall i hi) ?_⟩
    rintro rfl
    exact fun hc => hne (hbr.trans hc)
  · rintro ⟨i, hi, hik, h1, h2⟩
    exact ⟨i, hi, Nat.lt_succ_of_lt hik, h1, h2⟩

private theorem ms_findStep_spec {w round k : ℕ} {sH t : Memory.State}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))} {acc : FindDepAcc}
    (hU : U ≤ 2 ^ w) (hfrH : 0 + totalSpaceWords h w ≤ sH.frontier)
    (hclH : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w sH.mem)
    (hpx : EmitPrefixOk h w 0 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      seeds u₁ sH.mem recs)
    (hcap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h)) (hk : k < recs.length)
    (hfrt : t.frontier = sH.frontier) (hwft : Memory.WellFormed w t)
    (hmodt : ModifiesStore scratchOnlyFp (coreView h w 0 sH.mem) (coreView h w 0 t.mem))
    (hacc : FindDepAccOk (canonicalSchedule h) (bridgeSeedOf h w sH.mem) round recs k acc) :
    let P := canonicalSchedule h
    let e : FindDepStepEnv :=
      ⟨canonicalItemBuf h w 0, canonicalBridgeTriParams h w 0, P.idBits 1, round⟩
    FindDepStepPre w ((e, k), acc) t ∧
    Memory.FramedTriple w t (findDepStepProg ((e, k), acc)) (4 + bridgeEvalCost P)
      (Set.Ico 0 (0 + scratchWords P w)) fun acc' t' =>
        t'.frontier = sH.frontier ∧ Memory.WellFormed w t' ∧
        FindDepAccOk P (bridgeSeedOf h w sH.mem) round recs (k + 1) acc' := by
  intro P e
  have hpf := canonical_preForest_ctx h hU
  have hfr_t := hfrH.trans_eq hfrt.symm
  have hfr_fbo := canonical_forest_frontier hfr_t
  let b := workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1)
  let p := prim1OfPaddedKey P (recs[k]'hk).key
  obtain ⟨hbd0, hf0, hf1⟩ := readItemPrimPair_of_coreModifies hpf.fb_le_w hpx hcap hk hmodt
    (scratchOnlyFp_not_mem (by decide))
  have hbd : b + 2 * descFieldBits P ≤ forestBitOffOf P := hbd0
  have ⟨hfbp, hfbo⟩ : 1 ≤ descFieldBits P ∧ forestBitOffOf P < 2 ^ w := ⟨hpf.fb_pos, hpf.fit_fbo⟩
  have ⟨hb0, hb1⟩ : b < forestBitOffOf P ∧ b + descFieldBits P < forestBitOffOf P :=
    ⟨by omega, by omega⟩
  have hz_eq := (val_prim1ToRouterRight_eq P p).symm
  dsimp only [P, p] at hz_eq
  have hR0 : 2 * P.routerRightUniv 0 < U := two_mul_routerRightUniv_zero_lt_univ h
  have hz_lt : (prim1ToRouterRight P p).val < P.routerRightUniv 0 := (prim1ToRouterRight P p).isLt
  have hclt := rebuild_clmul_of_mod h hU hmodt (Set.notMem_empty _)
    (scratchOnlyFp_not_mem (by decide)) hclH
  have hθt : bridgeSeedOf h w t.mem = bridgeSeedOf h w sH.mem :=
    extractBridgeSeed_eq_of_coreModifies h hU hmodt (scratchOnlyFp_not_mem (by decide))
  obtain ⟨hev_p, hev_ft⟩ := evalBridgeRound_spec hU hfr_t hwft hclt p
  refine ⟨?_, ?_⟩
  · dsimp only [FindDepStepPre, mfRes, mfSt, e, canonicalItemBuf, P]
    rw [clientState_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, clientResult_readBitsAtGenProg, hf0, hf1, hz_eq]
    exact ⟨hpf.w_pos, hb1.trans hfbo,
      ⟨forestBitOffOf P, rfl, hpf.w_pos, hpf.fb_le_w, hb0, hfr_fbo⟩,
      ⟨forestBitOffOf P, rfl, hpf.w_pos, hpf.fb_le_w, hb1, hfr_fbo⟩,
      show (prim1ToRouterRight P p).val < 2 ^ w by omega, hev_p⟩
  · dsimp only [findDepStepProg, e, canonicalItemBuf, P]
    refine (readBitsAtGenProg_framedTriple_bind hpf.w_pos _ _ _ hb0 hfr_fbo
      (readBitsAtGenProg_framedTriple_bind (c₂ := bridgeEvalCost P)
        hpf.w_pos _ _ _ hb1 hfr_fbo ?_)).mono (by
          dsimp only [P]
          omega) fun _ _ hx => hx
    rw [hf0, hf1, hz_eq]
    refine (hev_ft.call (c₂ := 0) Set.Subset.rfl fun rv _ ⟨hrv, hfr', hwf'⟩ _ => ?_).mono
      (Nat.add_zero _).le fun _ _ hx => hx
    have hbr : rv = (bridgeRound P (bridgeStepBits P) (bridgeSeedOf h w sH.mem) p).val := by
      rwa [← hθt]
    obtain ⟨hpos, hneg⟩ := ms_acc_step hk hacc hbr
    by_cases heq : rv = round
    · rw [ite_eq_left heq]
      exact Memory.FramedTriple.pure ⟨hfr'.trans hfrt, hwf', hpos heq⟩
    · rw [ite_eq_right heq]
      exact Memory.FramedTriple.pure ⟨hfr'.trans hfrt, hwf', hneg heq⟩

private theorem ms_doPush_ft {w : ℕ} (op u1 uX z zX : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (findDepDoPushProg ((op, u1), (uX, (z, zX)))) 0 ∅ fun dp t =>
      dp = (if op = 2 ∧ u1 = uX ∧ z = zX then 0 else 1) ∧ t = s := by
  dsimp only [findDepDoPushProg]
  by_cases h1 : op = 2 <;> by_cases h2 : u1 = uX <;> by_cases h3 : z = zX <;>
    simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;>
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Exposed output specification of the departing-key scan and reroute step on root `u₁`. -/
@[expose] def FindDepOutOk (P : TreeSchedule) (seeds gAlt : P.SeedAssignment)
    (θ : BridgeSeed P (bridgeStepBits P))
    (u₁ : Fin (P.numNodes 1)) (S_dom : Finset (Fin P.paddedUniv)) (a : FindDepArgs)
    (out : FindDepOut) : Prop :=
  let h1d := Nat.one_le_of_lt P.two_le_depth
  (out.found = 0 ∧ ∀ y ∈ seeds.activeAt S_dom 1 h1d u₁,
      (bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P y)).val ≠ a.round) ∨
  (∃ y ∈ seeds.activeAt S_dom 1 h1d u₁,
    let p := prim1OfPaddedKey P y
    let z := (prim1ToRouterRight P p).val
    (bridgeRound P (bridgeStepBits P) θ p).val = a.round ∧
    out = ⟨1, primXL p, primXR p, z, (gAlt.nodeAt 1 h1d y).val,
      if a.op = 2 ∧ a.u1 = a.uXOld ∧ z = a.zX then 0 else 1⟩)

/-- Canonical safety precondition and `96 + 2 * routerRoundCostBound P 0 P.cap`
`Memory.FramedTriple` for the deferred reroute-and-push-flag branch. -/
private theorem findDepTail_spec {w : ℕ} {sL : Memory.State} {a : FindDepArgs}
    {s₀ seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {recs : List (EmittedRec (canonicalSchedule h))} {acc : FindDepAcc}
    {θ : BridgeSeed (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h))}
    (hU : U ≤ 2 ^ w) (hu1 : a.u1 = u₁.val)
    (hfr : 0 + totalSpaceWords h w ≤ sL.frontier) (hwf : Memory.WellFormed w sL)
    (hrdy : SeedsAndDescReady h w 0 seeds sL.mem)
    (htf : (recs.map (·.key)).toFinset =
      seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
    (hacc : FindDepAccOk (canonicalSchedule h) θ a.round recs recs.length acc) :
    let P := canonicalSchedule h
    let de := descEnvOf (canonicalTreeLayout h w 0)
    let gAlt := replaceSeedRow s₀ 0 (fun _ => altTopSeedOf h w sL.mem)
    (acc.found = 1 → FindDepFoundPre w de (altSeedRegionOffOf P) a.u1 acc.z sL) ∧
    Memory.FramedTriple w sL
      (if acc.found = 1 then do
        let hh ← bothRoutersProg ((de, altSeedRegionOffOf P), acc.z)
        let vNew := (a.u1 ^^^ hh.1) ^^^ hh.2
        let dp ← findDepDoPushProg ((a.op, a.u1), (a.uXOld, (acc.z, a.zX)))
        pure ⟨1, acc.xL, acc.xR, acc.z, vNew, dp⟩
      else pure ⟨0, 0, 0, 0, 0, 0⟩)
      (96 + 2 * routerRoundCostBound P 0 P.cap) (Set.Ico 0 (0 + scratchWords P w))
      fun out t => t.frontier = sL.frontier ∧ FindDepOutOk P seeds gAlt θ u₁ S_dom a out := by
  intro P de gAlt
  let h1d := Nat.one_le_of_lt P.two_le_depth
  rcases hacc with ⟨hf0, hnone⟩ | ⟨i, hi, _, hbr, hacc_eq⟩
  · rw [hf0, ite_eq_right Nat.zero_ne_one]
    refine ⟨fun h01 => absurd h01 Nat.zero_ne_one,
      Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨rfl, fun y hy => ?_⟩⟩⟩
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp
      (Eq.mpr (congrArg (y ∈ ·) htf) hy))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrc
    exact hnone j hj hj
  · let y := (recs[i]'hi).key
    let p := prim1OfPaddedKey P y
    have hyA : y ∈ seeds.activeAt S_dom 1 h1d u₁ :=
      Eq.mp (congrArg (y ∈ ·) htf) (List.mem_toFinset.mpr
        (List.mem_map_of_mem (List.getElem_mem hi)))
    have hyu : seeds.nodeAt 1 h1d y = u₁ := (mem_activeAt_iff.mp hyA).2
    obtain ⟨hbr_p, hbr_ft⟩ := bothRouters_spec hU hfr hwf hrdy (prim1ToRouterRight P p)
    obtain ⟨hh, s2, hr_b, _, hb_eq, _, hh0, hh1, hh0_fit, hfr2, _⟩ := hbr_ft.exists_eq
    have hv_eq : (u₁.val ^^^ hh.1) ^^^ hh.2 = (gAlt.nodeAt 1 h1d y).val := by
      have hrr := reroute_nodeAt_one_eq P seeds gAlt h1d y
      dsimp only [gAlt] at hrr ⊢
      rw [hyu, replaceSeedRow_seed_self] at hrr
      rw [hh0, hh1]
      exact hrr
    rw [hacc_eq]
    dsimp only
    rw [ite_eq_left rfl]
    refine ⟨fun _ => ?_, ?_⟩
    · dsimp only [FindDepFoundPre, de, P]
      dsimp only [P, p, y] at hr_b
      rw [hr_b, hu1, hv_eq]
      exact ⟨hbr_p, Nat.xor_lt_two_pow (fits_node_one hU u₁) hh0_fit, fits_node_one hU _⟩
    · dsimp only [de]
      refine (hb_eq.call_eq (c₂ := 0) Set.Subset.rfl ?_).mono (Nat.add_zero _).le fun _ _ hx => hx
      refine (ms_doPush_ft a.op a.u1 a.uXOld (prim1ToRouterRight P p).val a.zX s2).call_eq
        (c₂ := 0) (Set.empty_subset _) ?_
      refine Memory.FramedTriple.pure ⟨hfr2, Or.inr ⟨y, hyA, hbr, ?_⟩⟩
      rw [hu1, hv_eq]

private theorem ms_sem_cast {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {sl : Fin P.paddedUniv → ℕ}
    {valOf : Fin P.paddedUniv → Fin P.valBound} {j : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth}
    {v : Fin (P.numNodes j)} {d₁ d₂ : Finset (Fin (2 ^ P.idBits j))}
    {q₁ q₂ : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}
    (hs : NodeStoreSem seeds S sl valOf h1j hjd v d₁ q₁)
    (hd : d₁ = d₂) (hq : ∀ k, q₁ k = q₂ k) :
    NodeStoreSem seeds S sl valOf h1j hjd v d₂ q₂ :=
  ⟨hd.symm.trans hs.dom_eq, fun x hx hsl => (hq _).symm.trans (hs.query_eq x hx hsl)⟩

/-- The combined min, harvest, scan-loop, and deferred-reroute cost fits in
`96 + scanRootCost P`. -/
private theorem findDep_cost_le {tc len : ℕ}
    (htc : tc ≤ (canonicalSchedule h).tableCap 1)
    (hlen : len ≤ (canonicalSchedule h).nHigh 1) :
    let P := canonicalSchedule h
    0 + (harvestRootSubtreeCost P tc + ((4 + bridgeEvalCost P) * len +
      (96 + 2 * routerRoundCostBound P 0 P.cap))) ≤ 96 + scanRootCost P := by
  intro P
  have h1d : 1 ≤ P.delta 1 :=
    Nat.one_le_two_pow.trans (canonical_two_pow_bridgeStepBits_le_delta_one h)
  have h1h : 1 ≤ P.nHigh 1 := by
    simp only [TreeSchedule.nHigh, Nat.one_ne_zero, ↓reduceIte]
    omega
  have hhv : harvestRootSubtreeCost P tc ≤ harvestRootSubtreeCost P (P.tableCap 1) := by
    have hm := Nat.mul_le_mul_left (130 + idCompressorCostBound P 1 P.cap) htc
    dsimp only [harvestRootSubtreeCost, harvestRootCost, P] at hm ⊢
    omega
  have hlp : (4 + bridgeEvalCost P) * len ≤ (4 + bridgeEvalCost P) * P.nHigh 1 :=
    Nat.mul_le_mul_left (4 + bridgeEvalCost P) hlen
  have hrr := Nat.le_mul_of_pos_right (2 * routerRoundCostBound P 0 P.cap) h1h
  dsimp only [scanRootCost, scanItemCost]
  rw [Nat.add_mul _ 6, Nat.add_mul (4 + bridgeEvalCost P) (2 * routerRoundCostBound P 0 P.cap)]
  omega

/-- Convert a `FindDepCtx` with frontier and well-formedness into `HarvestSubtreeCtx`. -/
private theorem FindDepCtx.toHarvest {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {st : (canonicalSchedule h).TreeState} {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier) (hwf : Memory.WellFormed c.w s)
    (ctx : FindDepCtx c seeds u₁ S_dom st sl valOf cnts vals s.mem) :
    HarvestSubtreeCtx h c.w 0 (cnts u₁.val) c.scheme st cnts vals (vals u₁.val) seeds u₁
      S_dom sl valOf s :=
  let P := canonicalSchedule h
  let h1d := Nat.one_le_of_lt P.two_le_depth
  { u_le := c.u_fit.le, v_lt := c.v_fit, frontier_le := hfr, wf := hwf, ready := ctx.ready,
    mm_rep := ctx.mm_rep, choose_rep := ctx.choose_rep, subtree_rep := ctx.subtree_rep,
    pool_rep := ctx.pool_rep, tc_le_cnt := le_rfl, row_eq := fun _ _ => rfl,
    root_sem := ms_sem_cast (ctx.node_sem 1 le_rfl h1d u₁ (P.inSubtree_refl u₁))
      (st.nodeDom_one le_rfl h1d u₁) (st.nodeQuery_one c.scheme le_rfl h1d u₁),
    inner_sem := fun j h2 hlt v hin =>
      ms_sem_cast (ctx.node_sem j (Nat.one_le_of_lt h2) hlt.le v hin)
        (st.nodeDom_inner (Nat.one_le_of_lt h2) h2 hlt hlt.le v)
        (st.nodeQuery_inner c.scheme (Nat.one_le_of_lt h2) h2 hlt hlt.le v),
    leaf_sem := fun v hin => ms_sem_cast (ctx.node_sem P.depth h1d le_rfl v hin)
      (st.nodeDom_depth h1d le_rfl v) (st.nodeQuery_depth c.scheme h1d le_rfl v),
    sl_bounds := ctx.sl_bounds, emit_cap := ctx.load_le.trans (Nat.le_add_right _ _) }

/-- Canonical paired `forRangeFoldSafe` and `(4 + bridgeEvalCost P) * recs.length`
`Memory.FramedTriple` for scanning `recs` with `findDepStepProg`. -/
private theorem findDepLoop_spec {w round : ℕ} {sH : Memory.State}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))}
    (hU : U ≤ 2 ^ w) (hfrH : 0 + totalSpaceWords h w ≤ sH.frontier)
    (hwfH : Memory.WellFormed w sH)
    (hclH : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w sH.mem)
    (hpx : EmitPrefixOk h w 0 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      seeds u₁ sH.mem recs)
    (hcap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let e : FindDepStepEnv :=
      ⟨canonicalItemBuf h w 0, canonicalBridgeTriParams h w 0, P.idBits 1, round⟩
    forRangeFoldSafe findDepStepProg FindDepStepPre w e recs.length ⟨0, 0, 0, 0⟩ sH ∧
    Memory.FramedTriple w sH (forRangeFoldProg findDepStepProg e recs.length ⟨0, 0, 0, 0⟩)
      ((4 + bridgeEvalCost P) * recs.length) (Set.Ico 0 (0 + scratchWords P w)) fun acc t =>
        t.frontier = sH.frontier ∧ Memory.WellFormed w t ∧
        FindDepAccOk P (bridgeSeedOf h w sH.mem) round recs recs.length acc :=
  forRangeFoldProg_framed
    (fun k acc t => t.frontier = sH.frontier ∧ Memory.WellFormed w t ∧
      FindDepAccOk (canonicalSchedule h) (bridgeSeedOf h w sH.mem) round recs k acc)
    ⟨rfl, hwfH, Or.inl ⟨rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
    (fun _ hk _ _ ⟨hf, hwt, ha⟩ hmt =>
      ms_findStep_spec hU hfrH hclH hpx hcap hk hf hwt (scratchOnlyFp_of_mod hmt hfrH) ha)
    (fun _ _ hI _ => hI)

end FindSpecs

private abbrev msRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev msSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p
private abbrev msMem (b : Cslib.WordRAM.AddressSpace) : Memory.State := ⟨b.mem, b.frontier⟩

/-! ## Section 3: Trigger Preprocessing (`prepTrigger`) -/

/-- Two-word runtime input `(tag, idx)` for `prepTrigger`. -/
structure PrepTrigArgs where
  /-- Trigger key tag (`0` = real key, `1` = sentinel key). -/
  tag : ℕ
  /-- Trigger key index (`< U` when `tag = 0`, `< n` when `tag = 1`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `2`-word register encoding of `PrepTrigArgs`. -/
word_enc_structure encPrepTrigArgs : PrepTrigArgs where
  tag : wordWords, idx : wordWords

instance : WordEncoding PrepTrigArgs := ⟨2, encPrepTrigArgs⟩

/-- Six-word output `(rX, zX, uXOld, vXNew, tBr, twoDelta1)` of `prepTrigger`. -/
structure PrepTrigOut where
  /-- Bridge round index of the trigger key. -/
  rX : ℕ
  /-- Packed primitive coordinate `(prim1ToRouterRight P (prim1OfPaddedKey P c.x)).val`. -/
  zX : ℕ
  /-- Old level-`1` root index of the trigger key under `c.st.seeds`. -/
  uXOld : ℕ
  /-- New level-`1` root index of the trigger key under the alternate level-`0` seed. -/
  vXNew : ℕ
  /-- Total bridge round count `2 ^ bridgeStepBits P`. -/
  tBr : ℕ
  /-- Per-root overflow-stack capacity `2 * P.delta 1`. -/
  twoDelta1 : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `PrepTrigOut`. -/
word_enc_structure encPrepTrigOut : PrepTrigOut where
  rX : wordWords, zX : wordWords, uXOld : wordWords, vXNew : wordWords,
  tBr : wordWords, twoDelta1 : wordWords

instance : WordEncoding PrepTrigOut := ⟨6, encPrepTrigOut⟩

private structure MsPrepIn where
  de : DescLookupEnv
  br : BridgeTriScalars
  (uMinus1 branchBits0 altSeedOff delta1 : ℕ)
  args : PrepTrigArgs
  deriving DecidableEq
private word_enc_structure encMsPrepIn : MsPrepIn where
  de : encDescLookupEnv, br : encBridgeTriScalars, uMinus1 : wordWords, branchBits0 : wordWords,
  altSeedOff : wordWords, delta1 : wordWords, args : encPrepTrigArgs
private instance : WordEncoding MsPrepIn := ⟨20, encMsPrepIn⟩

private def msPrepProg (e : MsPrepIn) : Memory.Prog PrepTrigOut := do
  let uVal := e.uMinus1 + 1
  let sp0 ← paddedSplitZeroGenProg ((uVal, e.branchBits0), (e.args.tag, e.args.idx))
  let rX ← evalTrinomialGenProg (e.br.toParams e.de.sc, sp0.2)
  let hh ← bothRoutersProg ((e.de, e.altSeedOff), sp0.2)
  let uXOld := sp0.1 ^^^ hh.1
  let vXNew := sp0.1 ^^^ hh.2
  let tBr := 1 <<< e.br.sOut
  let twoD1 := 2 * e.delta1
  pure ⟨rX, sp0.2, uXOld, vXNew, tBr, twoD1⟩

private def MsPrepPre (w : ℕ) (e : MsPrepIn) (s : Memory.State) : Prop :=
  let pS := paddedSplitZeroGenProg ((e.uMinus1 + 1, e.branchBits0), (e.args.tag, e.args.idx))
  let sp0 := msRes s pS
  let s1 := msSt s pS
  let s2 := msSt s1 (evalTrinomialGenProg (e.br.toParams e.de.sc, sp0.2))
  let hh := msRes s2 (bothRoutersProg ((e.de, e.altSeedOff), sp0.2))
  2 ≤ w ∧ Fits w (e.uMinus1 + 1) ∧
    PaddedSplitZeroPre w ((e.uMinus1 + 1, e.branchBits0), (e.args.tag, e.args.idx)) s ∧
    EvalTrinomialPre w (e.br.toParams e.de.sc, sp0.2) s1 ∧
    BothRoutersPre w ((e.de, e.altSeedOff), sp0.2) s2 ∧
    Fits w (sp0.1 ^^^ hh.1) ∧ Fits w (sp0.1 ^^^ hh.2) ∧
    Fits w (1 <<< e.br.sOut) ∧ Fits w (2 * e.delta1)

private theorem realizesBounded_msPrep :
    RealizesBounded .exact msPrepProg encode encode MsPrepPre (fun _ _ => 0) := by
  realize [realizesBounded_paddedSplitZeroGen, realizesBounded_evalTrinomialGen,
    realizesBounded_bothRouters]
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
    assumption

private def msLoadCfg0 (_ : Unit) : Store.Prog coreSig (Fin 92 → ℕ) := loadCfgSlice 92 0
private theorem msLoadCfg0_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (msLoadCfg0 ()) =
      fun i : Fin 92 => (s .cfg).mem (0 + i.val) := (loadCfgSlice_run 92 0 s).1
private theorem msLoadCfg0_state (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientState s (msLoadCfg0 ()) = s :=
  match loadCfgSlice_run 92 0 s with | ⟨_, hs, _, _⟩ => hs
private theorem realizes_msLoadCfg0 :
    Store.Realizes coreSig .exact msLoadCfg0 encode
      (Function.Embedding.refl (Fin 92 → ℕ)) (fun w _ _ => Fits w 91) (fun _ _ => 0) :=
  realizes_loadCfgSlice 91 0

private abbrev msMkPrepIn (c : Fin 92 → ℕ) (a : PrepTrigArgs) : MsPrepIn :=
  ⟨⟨⟨c 2, c 3, c 37, 0, c 38, c 39, c 40⟩, c 18, c 19⟩,
    ⟨c 82, c 89, c 90, c 91, c 83⟩, c 0, c 64, c 41, c 88, a⟩

/-- Two-port trigger-key preprocessing step: loads `cfg[0..91]` (`17` slots consumed) and computes
`(rX, zX, uXOld, vXNew, tBr, twoDelta1)` on `CorePort.core` without forming `U + n`. -/
def prepTrigger (a : PrepTrigArgs) : Store.Prog coreSig PrepTrigOut := do
  let c ← msLoadCfg0 ()
  Store.onPort .core rfl (msPrepProg (msMkPrepIn c a))

/-- Non-exposed safety domain for `prepTrigger`, discharged by `prepTrigger_storeTriple`. -/
def PrepTrigStorePre (w : ℕ) (a : PrepTrigArgs) (s : AddressSpaceStore CorePort) : Prop :=
  let inp := msMkPrepIn (fun i => (s .cfg).mem (0 + i.val)) a
  Fits w 91 ∧ (s .core).width = w ∧ Fits w (s .core).frontier ∧
    MsPrepPre w inp (msMem (s .core)) ∧
    (msSt (msMem (s .core)) (msPrepProg inp)).frontier ≤ (s .core).frontier

/-- Uniform `Store.Realizes coreSig .exact` (`work = 0`) certificate for `prepTrigger`. -/
theorem realizes_prepTrigger :
    Store.Realizes coreSig .exact prepTrigger encode encode PrepTrigStorePre (fun _ _ => 0) := by
  realize [realizes_msLoadCfg0, realizesBounded_msPrep]
  all_goals
    obtain ⟨_, _, _, _, _⟩ := h
    simp only [msLoadCfg0_res, msLoadCfg0_state]
    assumption

/-! ## Section 4: `findDeparting` Program and Realization -/

private structure MsFindIn where
  fe : RootForestEnv
  ls : LeafStageEnv
  spRaw : LeafSpillParams
  de : DescLookupEnv
  br : BridgeTriScalars
  (itemsBitOff payloadBaseOff wpOff chooseOff altSeedOff : ℕ)
  args : FindDepArgs
  deriving DecidableEq
private word_enc_structure encMsFindIn : MsFindIn where
  fe : encRootForestEnv, ls : encLeafStageEnv, spRaw : encLeafSpillParams,
  de : encDescLookupEnv, br : encBridgeTriScalars, itemsBitOff : wordWords,
  payloadBaseOff : wordWords, wpOff : wordWords, chooseOff : wordWords,
  altSeedOff : wordWords, args : encFindDepArgs
private instance : WordEncoding MsFindIn := ⟨65, encMsFindIn⟩

private abbrev msMkBuf (r : MsFindIn) (stride : ℕ) : ItemBufEnv :=
  ⟨r.fe.w, r.fe.streamBase, r.itemsBitOff, r.de.descFieldBits, stride⟩

private abbrev msMkHv (r : MsFindIn) (vVal stride vLow : ℕ) : HarvestSubtreeEnv :=
  { fe := r.fe, ls := r.ls,
    sp := ⟨r.spRaw.w, vVal, r.spRaw.muLo, r.spRaw.muHi, r.spRaw.memBits⟩,
    de := r.de, buf := msMkBuf r stride, payloadBaseOff := r.payloadBaseOff,
    wpOff := r.wpOff, chooseOff := r.chooseOff, valLowBits := vLow }

private abbrev msMkStepEnv (r : MsFindIn) (stride : ℕ) : FindDepStepEnv :=
  ⟨msMkBuf r stride, r.br.toParams r.de.sc, r.fe.fpBits, r.args.round⟩

/-- Non-exposed pure `Memory.Prog` returning `min a b` (`cost = 0`). -/
private def msMinNatProg : ℕ × ℕ → Memory.Prog ℕ
  | (a, b) => if a ≤ b then pure a else pure b

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `msMinNatProg`. -/
private theorem realizesBounded_msMinNat :
    RealizesBounded .exact msMinNatProg encode encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Zero-cost framed specification for `msMinNatProg`. -/
private theorem msMinNat_framedTriple {w : ℕ} (a b : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (msMinNatProg (a, b)) 0 ∅ fun r t => r = min a b ∧ t = s := by
  dsimp only [msMinNatProg]
  by_cases hle : a ≤ b
  · rw [ite_eq_left hle, Nat.min_eq_left hle]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · rw [ite_eq_right hle, Nat.min_eq_right (Nat.le_of_not_le hle)]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private def msFindProg (r : MsFindIn) : Memory.Prog FindDepOut := do
  let vVal := r.spRaw.valBound + 1
  let stride := 6 * r.de.descFieldBits + 1
  let vLow ← msMinNatProg (r.fe.valBits, r.spRaw.memBits)
  let len ← harvestRootSubtreeGenProg (msMkHv r vVal stride vLow, r.args.u1)
  let acc ← forRangeFoldProg findDepStepProg (msMkStepEnv r stride) len ⟨0, 0, 0, 0⟩
  if acc.found = 1 then do
    let hh ← bothRoutersProg ((r.de, r.altSeedOff), acc.z)
    let vNew := (r.args.u1 ^^^ hh.1) ^^^ hh.2
    let dp ← findDepDoPushProg ((r.args.op, r.args.u1), (r.args.uXOld, (acc.z, r.args.zX)))
    pure ⟨1, acc.xL, acc.xR, acc.z, vNew, dp⟩
  else pure ⟨0, 0, 0, 0, 0, 0⟩

private def MsFindPre (w : ℕ) (r : MsFindIn) (s : Memory.State) : Prop :=
  let vVal := r.spRaw.valBound + 1
  let stride := 6 * r.de.descFieldBits + 1
  let pM := msMinNatProg (r.fe.valBits, r.spRaw.memBits)
  let sM := msSt s pM
  let pH := harvestRootSubtreeGenProg (msMkHv r vVal stride (msRes s pM), r.args.u1)
  let sH := msSt sM pH
  let pL := forRangeFoldProg findDepStepProg (msMkStepEnv r stride) (msRes sM pH) ⟨0, 0, 0, 0⟩
  let acc := msRes sH pL
  3 ≤ w ∧ Fits w vVal ∧ Fits w stride ∧
    HarvestSubtreePre w (msMkHv r vVal stride (msRes s pM), r.args.u1) sM ∧
    forRangeFoldSafe findDepStepProg FindDepStepPre w (msMkStepEnv r stride) (msRes sM pH)
      ⟨0, 0, 0, 0⟩ sH ∧
    (acc.found = 1 → FindDepFoundPre w r.de r.altSeedOff r.args.u1 acc.z (msSt sH pL))

private theorem realizesBounded_msFind :
    RealizesBounded .exact msFindProg encode encode MsFindPre (fun _ _ => 0) := by
  have hLoop :=
    realizesBounded_forRangeFoldProg realizesBounded_findDepStep one_le_memoryCost_findDepStep
  realize [realizesBounded_msMinNat, realizesBounded_harvestRootSubtree, hLoop,
    realizesBounded_bothRouters, realizesBounded_findDepDoPush]
  all_goals
    obtain ⟨hw3, hv, hst, _, _, hfd⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first
    | assumption
    | (obtain ⟨_, _, _⟩ := hfd (by assumption)
       assumption)
    | wram_omega [h8, hv, hst, hw3]

private def msLoadCfg1 (_ : Unit) : Store.Prog coreSig (Fin 92 → ℕ) := loadCfgSlice 92 1
private theorem msLoadCfg1_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (msLoadCfg1 ()) =
      fun i : Fin 92 => (s .cfg).mem (1 + i.val) := (loadCfgSlice_run 92 1 s).1
private theorem msLoadCfg1_state (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientState s (msLoadCfg1 ()) = s :=
  match loadCfgSlice_run 92 1 s with | ⟨_, hs, _, _⟩ => hs
private theorem realizes_msLoadCfg1 :
    Store.Realizes coreSig .exact msLoadCfg1 encode
      (Function.Embedding.refl (Fin 92 → ℕ)) (fun w _ _ => Fits w 92) (fun _ _ => 0) :=
  realizes_loadCfgSlice 91 1

private abbrev msMkFindIn (c : Fin 92 → ℕ) (a : FindDepArgs) : MsFindIn :=
  ⟨⟨c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14⟩,
    ⟨⟨c 1, c 2, c 41, c 23, c 42, c 43, c 44, c 45, c 46⟩,
      c 15, c 47, c 70, c 56, c 57, c 73, c 54, c 16, c 74, c 71, c 72, c 78, c 22⟩,
    ⟨c 1, c 0, c 52, c 53, c 24⟩,
    ⟨⟨c 1, c 2, c 36, 0, c 37, c 38, c 39⟩, c 17, c 18⟩,
    ⟨c 81, c 88, c 89, c 90, c 82⟩,
    c 30, c 21, c 79, c 91, c 40, a⟩

/-- Two-port departing-key scan: loads `cfg[1..92]` (`54` slots consumed), harvests root `u1` with
`stageVals = 0`, scans for an item in `round`, and if found reroutes it to `vNew`. -/
def findDeparting (a : FindDepArgs) : Store.Prog coreSig FindDepOut := do
  let c ← msLoadCfg1 ()
  Store.onPort .core rfl (msFindProg (msMkFindIn c a))

/-- Non-exposed safety domain for `findDeparting`, discharged by `findDeparting_storeTriple`. -/
def FindDepStorePre (w : ℕ) (a : FindDepArgs) (s : AddressSpaceStore CorePort) : Prop :=
  let inp := msMkFindIn (fun i => (s .cfg).mem (1 + i.val)) a
  Fits w 92 ∧ (s .core).width = w ∧ Fits w (s .core).frontier ∧
    MsFindPre w inp (msMem (s .core)) ∧
    (msSt (msMem (s .core)) (msFindProg inp)).frontier ≤ (s .core).frontier

/-- Uniform `Store.Realizes coreSig .exact` (`work = 0`) certificate for `findDeparting`. -/
theorem realizes_findDeparting :
    Store.Realizes coreSig .exact findDeparting encode encode FindDepStorePre (fun _ _ => 0) := by
  realize [realizes_msLoadCfg1, realizesBounded_msFind]
  all_goals
    obtain ⟨_, _, _, _, _⟩ := h
    simp only [msLoadCfg1_res, msLoadCfg1_state]
    assumption

/-! ## Section 5: Canonical Specifications of `prepTrigger` and `findDeparting` -/

section StepSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem ms_scratch_to_harvest {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore scratchOnlyFp r r') : ModifiesStore (harvestFootprint ∅) r r' :=
  hm.mono (fun rg _ hi => by
    cases rg with
    | scratch => trivial
    | _ => exact absurd hi (scratchOnlyFp_not_mem (by decide) _)) Set.Subset.rfl

private theorem ms_cfgSlice_storeTriple {δ α : Type} {w off c c' : ℕ}
    {s : AddressSpaceStore CorePort} {mkIn : (Fin 92 → ℕ) → δ} {inp : δ}
    {prog : δ → Memory.Prog α} {pre : ℕ → δ → Memory.State → Prop} {Q : α → (ℕ → ℕ) → Prop}
    (hoff : off + 92 ≤ cfgWords) (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hwf : Memory.WellFormed w (msMem (s .core)))
    (hmk : mkIn (fun i => canonicalCfgWord h w (off + i.val)) = inp)
    (hpre : pre w inp (msMem (s .core)))
    (hft : Memory.FramedTriple w (msMem (s .core)) (prog inp) c (queryModSet h w 0) fun out t =>
      t.frontier = (s .core).frontier ∧ Q out t.mem)
    (hc : 92 + c ≤ c') :
    let got := mkIn (fun i => (s .cfg).mem (off + i.val))
    (Fits w (off + 91) ∧ (s .core).width = w ∧ Fits w (s .core).frontier ∧
      pre w got (msMem (s .core)) ∧
      (msSt (msMem (s .core)) (prog got)).frontier ≤ (s .core).frontier) ∧
    Store.StoreTriple w s
      (loadCfgSlice 92 off >>= fun cv => Store.onPort .core rfl (prog (mkIn cv)))
      c' (StoreFootprint.only {.core}) fun out s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        Q out (s' .core).mem := by
  intro got
  have hinp : got = inp :=
    (congrArg mkIn (funext fun i => hcfg.2 (off + i.val) (by omega))).trans hmk
  obtain ⟨hcfg_fit, hld⟩ := loadCfgSlice_of_cfgRep h hU hV 92 off hoff hcfg
  have hfbo_le : (canonicalTreeLayout h w 0).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ totalSpaceWords h w :=
    (canonical_forest_frontier (h := h) (w := w) (base := 0)
      (s := ⟨fun _ => 0, 0 + totalSpaceWords h w⟩) le_rfl).trans_eq (Nat.zero_add _)
  obtain ⟨hfr0, _, hof⟩ := onPort_core_step h (M := queryModSet h w 0) hw hwf
    (fun _ hm => hm.elim
      (fun h1 => h1.2.trans_le ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans hfbo_le)))
      (fun h2 => h2.2.trans_le hfbo_le))
    hft (fun _ _ hp => hp.1)
  refine ⟨⟨(show off + 91 < cfgWords by omega).trans hcfg_fit, hw, hwf.frontier_fits,
    Eq.mpr (congrArg (pre w · (msMem (s .core))) hinp) hpre, by
      rw [hinp]
      exact hfr0⟩, ?_⟩
  refine Store.StoreTriple.bind (σ := coreSig) (F := StoreFootprint.only {CorePort.core})
    (F₂ := StoreFootprint.only {CorePort.core}) hld ?_
    (fun _ _ hm => by simp only [StoreFootprint.only, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false] at hm)
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl hc
  rintro cv s' ⟨rfl, rfl⟩
  dsimp only [got] at hinp
  rw [hinp]
  exact hof.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ _ _ ⟨hce, _, _, htl, _, hQ⟩ => ⟨hce, htl, hQ⟩

private theorem ms_de_eq (w : ℕ) :
    let tl := canonicalTreeLayout h w 0
    (⟨⟨tl.fe.w, tl.fe.streamBase, tl.wl.scratchWords, 0, tl.dfs.sc.bTri, tl.dfs.sc.dtChars,
      tl.dfs.sc.dtRep⟩, tl.dfs.descBaseOff, tl.dfs.descFieldBits⟩ : DescLookupEnv) =
      descEnvOf tl := by
  intro tl
  have hcl : tl.wl.scratchWords = tl.dfs.sc.clmulBase := (Nat.zero_add _).symm
  rw [hcl]
  rfl

private def msCanPrepIn (c : GlobalSampleCtx h) : MsPrepIn :=
  let P := canonicalSchedule h
  ⟨descEnvOf (canonicalTreeLayout h c.w 0), canonicalBridgeTriScalars P,
    U - 1, P.branchBits 0, altSeedRegionOffOf P, P.delta 1, ⟨c.tag, c.idx⟩⟩

private theorem ms_prepProg_spec (c : GlobalSampleCtx h) {s : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier) (hwf : Memory.WellFormed c.w s)
    (hrdy : SeedsAndDescReady h c.w 0 c.st.seeds s.mem) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let gAlt := replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w s.mem)
    let pX := prim1OfPaddedKey P c.x
    MsPrepPre c.w (msCanPrepIn c) s ∧
    Memory.FramedTriple c.w s (msPrepProg (msCanPrepIn c))
      (96 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap) (queryModSet h c.w 0)
      fun out t =>
        t.frontier = s.frontier ∧
        out = ⟨(bridgeRound P (bridgeStepBits P) (bridgeSeedOf h c.w s.mem) pX).val,
          (prim1ToRouterRight P pX).val, (c.st.seeds.nodeAt 1 h1d c.x).val,
          (gAlt.nodeAt 1 h1d c.x).val, 2 ^ bridgeStepBits P, 2 * P.delta 1⟩ ∧
        ModifiesStore (harvestFootprint ∅) (coreView h c.w 0 s.mem) (coreView h c.w 0 t.mem) := by
  intro P h1d gAlt pX
  have ⟨hn, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hU_eq : U - 1 + 1 = U := Nat.sub_add_cancel (by omega)
  have hw11 := harvest_eleven_le_w h c.u_fit.le
  obtain ⟨hps_p, hps_v⟩ := paddedSplitZero_of_keyEnc h c.u_fit c.key_enc s
  obtain ⟨sp0, _, hr_s, hs_s, hs_eq, _, hspv, ht_s⟩ :=
    (paddedSplitZero_framedTriple c.w U (P.branchBits 0) c.tag c.idx s).exists_eq
  rw [ht_s] at hs_s hs_eq
  have hsp_eq : sp0 = (c.x.val % 2 ^ P.branchBits 0, (prim1ToRouterRight P pX).val) :=
    hspv.trans (hps_v.trans (Prod.ext rfl (val_prim1ToRouterRight_of_key P c.x).symm))
  obtain ⟨hev_p, hev_ft⟩ := evalBridgeRound_spec c.u_fit.le hfr hwf hrdy.clmulRep pX
  obtain ⟨rX, s1, _, hs_e, he_eq, hme, hrX, hfr1, hwf1⟩ := hev_ft.exists_eq
  have hsc1 := scratchOnlyFp_of_mod hme hfr
  have hrdy1 := rebuild_ready_of_mod h c.u_fit.le hwf hwf1 hsc1 (Set.notMem_empty _)
    (scratchOnlyFp_not_mem (by decide)) (scratchOnlyFp_not_mem (by decide))
    (scratchOnlyFp_not_mem (by decide)) hrdy
  have halt1 : altTopSeedOf h c.w s1.mem = altTopSeedOf h c.w s.mem :=
    extractAltTop_eq_of_coreModifies h c.u_fit.le hsc1 (scratchOnlyFp_not_mem (by decide))
  obtain ⟨hbr_p, hbr_ft⟩ := bothRouters_spec c.u_fit.le (hfr.trans_eq hfr1.symm) hwf1 hrdy1
    (prim1ToRouterRight P pX)
  obtain ⟨hh, s2, hr_b, _, hb_eq, hmb, hh0, hh1, _, hfr2, _⟩ := hbr_ft.exists_eq
  have hsc2 := scratchOnlyFp_of_mod hmb (hfr.trans_eq hfr1.symm)
  have hu_eq : (c.x.val % 2 ^ P.branchBits 0) ^^^ hh.1 = (c.st.seeds.nodeAt 1 h1d c.x).val := by
    rw [hh0, ← val_nodeAt_one_eq P c.st.seeds h1d c.x]
  have hv_eq : (c.x.val % 2 ^ P.branchBits 0) ^^^ hh.2 = (gAlt.nodeAt 1 h1d c.x).val := by
    rw [val_nodeAt_one_eq P gAlt h1d c.x, hh1]
    dsimp only [gAlt]
    rw [replaceSeedRow_seed_self, halt1]
  have htBr : 1 <<< bridgeStepBits P = 2 ^ bridgeStepBits P := Nat.one_shiftLeft _
  have h2d_le : 2 * P.delta 1 ≤ n :=
    (canonicalSchedule_two_mul_delta_le_nFloor h h1d).trans
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos 1)).trans
        ((P.numNodes_mul_nFloor_le_cap h1d).trans_eq (canonicalSchedule_cap h)))
  have htp : (canonicalBridgeTriScalars P).toParams (descEnvOf (canonicalTreeLayout h c.w 0)).sc =
      canonicalBridgeTriParams h c.w 0 := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [MsPrepPre, msRes, msSt, msCanPrepIn]
    dsimp only [P] at hr_s hs_s
    rw [hU_eq, hr_s, hs_s, hsp_eq]
    dsimp only [P, pX] at htp hs_e hr_b hu_eq hv_eq htBr ⊢
    rw [htp, hs_e, hr_b, hu_eq, hv_eq]
    dsimp only [canonicalBridgeTriScalars]
    rw [htBr]
    exact ⟨by omega, c.u_fit, hps_p, hev_p, hbr_p, fits_node_one c.u_fit.le _,
      fits_node_one c.u_fit.le _,
      fits_of_le_n h c.u_fit.le (canonical_two_pow_bridgeStepBits_lt_n h).le,
      fits_of_le_n h c.u_fit.le h2d_le⟩
  · dsimp only [msPrepProg, msCanPrepIn]
    rw [hU_eq]
    refine (hs_eq.call_eq (Set.empty_subset _) ?_).mono
      (show 0 + (bridgeEvalCost P + (96 + 2 * routerRoundCostBound P 0 P.cap)) ≤ _ by omega)
      fun _ _ hx => hx
    rw [hsp_eq]
    refine he_eq.call_eq Set.subset_union_left (hb_eq.call_eq (c₂ := 0) Set.subset_union_left ?_)
    refine Memory.FramedTriple.pure ⟨hfr2.trans hfr1, ?_,
      ms_scratch_to_harvest (hsc1.trans hsc2)⟩
    dsimp only [canonicalBridgeTriScalars, P] at hu_eq hv_eq htBr ⊢
    rw [hrX, hu_eq, hv_eq, htBr]

/-- Canonical `Store.StoreTriple` for `prepTrigger`
(`cost ≤ 188 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap`), modifying only
`CoreRegion.scratch` (weakened to `harvestFootprint ∅`). -/
theorem prepTrigger_storeTriple (c : GlobalSampleCtx h) {s : AddressSpaceStore CorePort}
    (hcfg : CfgRep h c.w (s .cfg)) (hw : (s .core).width = c.w)
    (hfr : 0 + totalSpaceWords h c.w ≤ (s .core).frontier)
    (hwf : Memory.WellFormed c.w ⟨(s .core).mem, (s .core).frontier⟩)
    (hrdy : SeedsAndDescReady h c.w 0 c.st.seeds (s .core).mem) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let gAlt := replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w (s .core).mem)
    let pX := prim1OfPaddedKey P c.x
    let a : PrepTrigArgs := ⟨c.tag, c.idx⟩
    PrepTrigStorePre c.w a s ∧
    Store.StoreTriple c.w s (prepTrigger a)
      (188 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap)
      (StoreFootprint.only {.core}) fun out s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h c.w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        out = ⟨(bridgeRound P (bridgeStepBits P) (bridgeSeedOf h c.w (s .core).mem) pX).val,
          (prim1ToRouterRight P pX).val, (c.st.seeds.nodeAt 1 h1d c.x).val,
          (gAlt.nodeAt 1 h1d c.x).val, 2 ^ bridgeStepBits P, 2 * P.delta 1⟩ ∧
        ModifiesStore (harvestFootprint ∅)
          (coreView h c.w 0 (s .core).mem) (coreView h c.w 0 (s' .core).mem) := by
  intro P h1d gAlt pX a
  obtain ⟨hpre, hft⟩ := ms_prepProg_spec c (s := msMem (s .core)) hfr hwf hrdy
  refine ms_cfgSlice_storeTriple (off := 0) (mkIn := fun cv => msMkPrepIn cv a)
    (prog := msPrepProg) (pre := MsPrepPre)
    (Q := fun (out : PrepTrigOut) mem =>
      out = ⟨(bridgeRound P (bridgeStepBits P) (bridgeSeedOf h c.w (s .core).mem) pX).val,
        (prim1ToRouterRight P pX).val, (c.st.seeds.nodeAt 1 h1d c.x).val,
        (gAlt.nodeAt 1 h1d c.x).val, 2 ^ bridgeStepBits P, 2 * P.delta 1⟩ ∧
      ModifiesStore (harvestFootprint ∅)
        (coreView h c.w 0 (s .core).mem) (coreView h c.w 0 mem))
    (by decide) hcfg hw c.u_fit.le c.v_fit.le hwf
    (congrArg (fun de : DescLookupEnv =>
      (⟨de, canonicalBridgeTriScalars P, U - 1, P.branchBits 0, altSeedRegionOffOf P,
        P.delta 1, a⟩ : MsPrepIn)) (ms_de_eq (h := h) c.w))
    hpre hft ?_
  dsimp only [P]
  omega

private def msCanFindIn (w : ℕ) (a : FindDepArgs) : MsFindIn :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  ⟨tl.fe, tl.leafStageEnv, ⟨tl.sp.w, V - 1, tl.sp.muLo, tl.sp.muHi, tl.sp.memBits⟩,
    descEnvOf tl, canonicalBridgeTriScalars P, workSubtreeItemsOffOf P, payloadBaseOffOf h,
    workPathOffOf P, chooseTabOffOf P, altSeedRegionOffOf P, a⟩

private theorem ms_find_hv_eq {w vL : ℕ} {a : FindDepArgs}
    (hvL : vL = min (msCanFindIn (h := h) w a).fe.valBits
      (msCanFindIn (h := h) w a).spRaw.memBits) :
    let r := msCanFindIn (h := h) w a
    msMkHv r (r.spRaw.valBound + 1) (6 * r.de.descFieldBits + 1) vL =
      canonicalHarvestSubtreeEnv h w 0 := by
  have hV_p : V - 1 + 1 = (canonicalSchedule h).valBound :=
    (Nat.sub_add_cancel h.val_pos).trans (canonicalSchedule_valBound h).symm
  dsimp only [msMkHv, msMkBuf, msCanFindIn]
  rw [hvL, hV_p]
  rfl

private theorem ms_findProg_spec {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {st : (canonicalSchedule h).TreeState} {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {a : FindDepArgs} {s : Memory.State}
    (hu1 : a.u1 = u₁.val) (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier)
    (hwf : Memory.WellFormed c.w s)
    (ctx : FindDepCtx c seeds u₁ S_dom st sl valOf cnts vals s.mem) :
    let P := canonicalSchedule h
    let gAlt := replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w s.mem)
    MsFindPre c.w (msCanFindIn (h := h) c.w a) s ∧
    Memory.FramedTriple c.w s (msFindProg (msCanFindIn (h := h) c.w a)) (96 + scanRootCost P)
      (queryModSet h c.w 0) fun out t =>
        t.frontier = s.frontier ∧
        ModifiesStore (harvestFootprint ∅) (coreView h c.w 0 s.mem) (coreView h c.w 0 t.mem) ∧
        FindDepOutOk P seeds gAlt (bridgeSeedOf h c.w s.mem) u₁ S_dom a out := by
  intro P gAlt
  let r := msCanFindIn (h := h) c.w a
  obtain ⟨vL, _, hr_m, hs_m, hm_eq, _, hvL, ht_m⟩ :=
    (msMinNat_framedTriple (w := c.w) r.fe.valBits r.spRaw.memBits s).exists_eq
  rw [ht_m] at hs_m hm_eq
  have hhv_arg : (msMkHv r (r.spRaw.valBound + 1) (6 * r.de.descFieldBits + 1) vL, r.args.u1) =
      (canonicalHarvestSubtreeEnv h c.w 0, u₁.val) := Prod.ext (ms_find_hv_eq hvL) hu1
  have hse : msMkStepEnv r (6 * r.de.descFieldBits + 1) =
      ⟨canonicalItemBuf h c.w 0, canonicalBridgeTriParams h c.w 0, P.idBits 1, a.round⟩ := rfl
  obtain ⟨hhv_p, hhv_ft⟩ := harvestRootSubtree_spec (ctx.toHarvest hfr hwf)
  obtain ⟨len, sH, hr_h, hs_h, hh_eq, hmh, hpH, hwH⟩ := hhv_ft.exists_eq
  obtain ⟨recs, hlen, hnk, _, htf, hpx, _⟩ := hpH.emitted
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hlen hpx
  subst hlen
  have hlen_hi : recs.length ≤ P.nHigh 1 :=
    (by rw [← htf, List.toFinset_card_of_nodup hnk, List.length_map] :
      recs.length = (seeds.activeAt S_dom 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card).trans_le
      ctx.load_le
  have hcap : recs.length ≤ workMaxSubtreeItems P := hlen_hi.trans (Nat.le_add_right _ _)
  have hcmH := hwH.to_coreModifies hmh hfr hcap
  have hfrH := hfr.trans_eq hpH.frontier_eq.symm
  obtain ⟨hsafe, hloop⟩ := findDepLoop_spec (round := a.round) c.u_fit.le hfrH hpH.wf
    hpH.ready.clmulRep hpx hcap
  obtain ⟨acc, sL, hr_l, hs_l, hl_eq, hmL, hfrL, hwfL, hacc⟩ := hloop.exists_eq
  have hscL := scratchOnlyFp_of_mod hmL hfrH
  have hfrL' := hfrH.trans_eq hfrL.symm
  have hrdyL := rebuild_ready_of_mod h c.u_fit.le hpH.wf hwfL hscL (Set.notMem_empty _)
    (scratchOnlyFp_not_mem (by decide)) (scratchOnlyFp_not_mem (by decide))
    (scratchOnlyFp_not_mem (by decide)) hpH.ready
  have hθH : bridgeSeedOf h c.w sH.mem = bridgeSeedOf h c.w s.mem :=
    extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hcmH Set.notMem_empty
  have haltL : altTopSeedOf h c.w sL.mem = altTopSeedOf h c.w s.mem :=
    (extractAltTop_eq_of_coreModifies h c.u_fit.le hscL (scratchOnlyFp_not_mem (by decide))).trans
      (extractAltTop_eq_of_coreModifies h c.u_fit.le hcmH Set.notMem_empty)
  obtain ⟨htl_p, htl_ft⟩ := findDepTail_spec (s₀ := c.st.seeds) (a := a) c.u_fit.le hu1 hfrL' hwfL
    hrdyL htf (Eq.mp (congrArg (fun θ => FindDepAccOk P θ a.round recs recs.length acc) hθH) hacc)
  obtain ⟨out, sT, _, _, ht_eq, hmT, hfrT, hok⟩ := htl_ft.exists_eq
  have hw11 := harvest_eleven_le_w h c.u_fit.le
  refine ⟨?_, ?_⟩
  · change MsFindPre c.w r s
    dsimp only [MsFindPre, msRes, msSt]
    rw [hr_m, hs_m, hhv_arg, hse]
    dsimp only [P] at hr_h hs_h hr_l hs_l ⊢
    rw [hr_h, hs_h, hr_l, hs_l]
    exact ⟨by omega, (Nat.sub_add_cancel h.val_pos).trans_lt c.v_fit,
      (canonical_preForest_ctx h c.u_fit.le).fits_stride, hhv_p, hsafe, htl_p⟩
  · change Memory.FramedTriple c.w s (msFindProg r) _ _ _
    dsimp only [msFindProg]
    refine (hm_eq.call_eq (Set.empty_subset _) ?_).mono
      (findDep_cost_le ctx.subtree_rep.rootNode.count_le hlen_hi) fun _ _ hx => hx
    rw [hhv_arg, hse]
    refine hh_eq.call_eq Set.Subset.rfl (hl_eq.call_eq Set.subset_union_left ?_)
    refine (ht_eq.frame_mono Set.subset_union_left).mono le_rfl ?_
    rintro _ _ ⟨ho, rfl⟩
    rw [ho]
    exact ⟨hfrT.trans (hfrL.trans hpH.frontier_eq),
      hcmH.trans (ms_scratch_to_harvest (hscL.trans (scratchOnlyFp_of_mod hmT hfrL'))),
      Eq.mp (congrArg (fun s0' => FindDepOutOk P seeds (replaceSeedRow c.st.seeds 0 (fun _ => s0'))
        (bridgeSeedOf h c.w s.mem) u₁ S_dom a out) haltL) hok⟩

/-- Canonical `Store.StoreTriple` for `findDeparting` (`cost ≤ 188 + scanRootCost P`), modifying
only `harvestFootprint ∅` (`CoreRegion.scratch` and `CoreRegion.items`). -/
theorem findDeparting_storeTriple {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {st : (canonicalSchedule h).TreeState} {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {a : FindDepArgs} {s : AddressSpaceStore CorePort}
    (hu1 : a.u1 = u₁.val) (hcfg : CfgRep h c.w (s .cfg)) (hw : (s .core).width = c.w)
    (hfr : 0 + totalSpaceWords h c.w ≤ (s .core).frontier)
    (hwf : Memory.WellFormed c.w ⟨(s .core).mem, (s .core).frontier⟩)
    (ctx : FindDepCtx c seeds u₁ S_dom st sl valOf cnts vals (s .core).mem) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let gAlt := replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w (s .core).mem)
    let θ := bridgeSeedOf h c.w (s .core).mem
    FindDepStorePre c.w a s ∧
    Store.StoreTriple c.w s (findDeparting a) (188 + scanRootCost P)
      (StoreFootprint.only {.core}) fun out s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h c.w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        ModifiesStore (harvestFootprint ∅)
          (coreView h c.w 0 (s .core).mem) (coreView h c.w 0 (s' .core).mem) ∧
        ((out.found = 0 ∧ ∀ y ∈ seeds.activeAt S_dom 1 h1d u₁,
            (bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P y)).val ≠ a.round) ∨
         (∃ y ∈ seeds.activeAt S_dom 1 h1d u₁,
            let p := prim1OfPaddedKey P y
            let z := (prim1ToRouterRight P p).val
            (bridgeRound P (bridgeStepBits P) θ p).val = a.round ∧
            out = ⟨1, primXL p, primXR p, z, (gAlt.nodeAt 1 h1d y).val,
              if a.op = 2 ∧ a.u1 = a.uXOld ∧ z = a.zX then 0 else 1⟩)) := by
  intro P h1d gAlt θ
  let tl := canonicalTreeLayout h c.w 0
  obtain ⟨hpre, hft⟩ := ms_findProg_spec hu1 (s := msMem (s .core)) hfr hwf ctx
  refine ms_cfgSlice_storeTriple (off := 1) (mkIn := fun cv => msMkFindIn cv a)
    (prog := msFindProg) (pre := MsFindPre)
    (Q := fun (out : FindDepOut) mem =>
      ModifiesStore (harvestFootprint ∅)
        (coreView h c.w 0 (s .core).mem) (coreView h c.w 0 mem) ∧
      FindDepOutOk P seeds gAlt θ u₁ S_dom a out)
    (by decide) hcfg hw c.u_fit.le c.v_fit.le hwf
    (congrArg (fun de : DescLookupEnv =>
      (⟨tl.fe, tl.leafStageEnv, ⟨tl.sp.w, V - 1, tl.sp.muLo, tl.sp.muHi, tl.sp.memBits⟩,
        de, canonicalBridgeTriScalars P, workSubtreeItemsOffOf P, payloadBaseOffOf h,
        workPathOffOf P, chooseTabOffOf P, altSeedRegionOffOf P, a⟩ : MsFindIn))
      (ms_de_eq (h := h) c.w))
    hpre hft ?_
  dsimp only [P]
  omega

end StepSpecs

/-- Closed witness verifying `Store.Realizes.Spec` and width-blindness (`¬ReadsWidth`) on disjoint
contiguous register banks for both `realizes_prepTrigger` and `realizes_findDeparting`. -/
private example :
    (∃ (ns C : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 2 → Fin r) → (Fin (6 + ns + 1) → Fin r) →
        AddressSpace.Code coreSig .exact r),
      Store.Realizes.Spec coreSig .exact prepTrigger encode encode PrepTrigStorePre
        (fun _ _ => 0) ns C emit ∧
      ¬(emit (r := 2 + (6 + ns + 1)) (Fin.castAdd (6 + ns + 1))
        (Fin.natAdd 2)).ReadsWidth) ∧
    (∃ (ns C : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 5 → Fin r) → (Fin (6 + ns + 1) → Fin r) →
        AddressSpace.Code coreSig .exact r),
      Store.Realizes.Spec coreSig .exact findDeparting encode encode FindDepStorePre
        (fun _ _ => 0) ns C emit ∧
      ¬(emit (r := 5 + (6 + ns + 1)) (Fin.castAdd (6 + ns + 1))
        (Fin.natAdd 5)).ReadsWidth) := by
  obtain ⟨nP, cP, eP, hP⟩ := realizes_prepTrigger
  obtain ⟨nF, cF, eF, hF⟩ := realizes_findDeparting
  exact ⟨⟨nP, cP, eP, hP,
      (hP (Fin.castAdd (6 + nP + 1)) (Fin.natAdd 2) (Fin.natAdd_injective (6 + nP + 1) 2)
        (fun i j he => absurd (congrArg Fin.val he)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 j.val))))).1⟩,
    ⟨nF, cF, eF, hF,
      (hF (Fin.castAdd (6 + nF + 1)) (Fin.natAdd 5) (Fin.natAdd_injective (6 + nF + 1) 5)
        (fun i j he => absurd (congrArg Fin.val he)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 5 j.val))))).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
