/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.PhysCommon
import CslibFrontier.Computability.WordRAM.AddressSpace.ForLoop
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamCopy
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Migrate
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Sample
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.ForestSplice
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Full Emitter, Seed Law, and Amortized Potential Bound on `physSig`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash execution). Composes `GlobalRehash.exists_sampleGlobalSeeds_core`,
`GlobalRehash.exists_migrateGlobal_phys`, bitwise installation of the sampled alternate level-`0`
seed from `CoreRegion.altSeeds` into `CoreRegion.seeds`, and the `opMode = 3` level-`1` resampling
loop into the parameter-free, `¬ReadsWidth` global-rehash emitter `exists_globalRehash_phys`
(accepting aliased `src` registers) with exact `initIdealTrunc` / `stepIdealTrunc` seed laws and
universal `∀ K : ℕ` `rootForestPot` amortized expected-time bound. Internal level-`0` seed copy,
resampling invariant, and Stage 4 loop helpers stay private to this module.

## Main definitions

* `GlobalRehashPost`: exit postcondition on `physSig` preserving the seven-port frame and
  `[coreWords h c.w, ∞)` and witnessing `TreeStoreRep`, `WellFormedPadded`, preserved `sentCount`,
  `st'.seeds = coreSeedsOf`, and `waitEntriesOf P st' = canonFullWait P st'.seeds c.S'`.

## Main results

* `exists_globalRehash_phys`: parameter-free, `¬ReadsWidth` full global-rehash emitter on
  `physSig` running in expected time at most `cTot * (maxLevelStepCost q_min p_max + 1) * n ^ 2`
  plus `K * rootForestPot` amortization against any `K : ℕ` (`3 * K` after flat lowering).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace
  (CodeExecDist HasPackHeaderAt forRangeCode forRangeCode_not_readsWidth ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_op readsWidth_seq)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability.PMF (RepInv tsum_map_mul tsum_mul_le_of_support)
open BitPackedArray Bitstream BitstreamCopy DfsLevelDesc Layout LeafSort Ops
open RootStorage RouterEvalProg SubtreePrePass SubtreeRehash SubtreeSample SubtreeSpace
open SubtreeRebuild (canonical_preForest_ctx rebuild_clmul_of_mod)
open TreeSchedule.SeedAssignment (activeAt_congr_ancestors mem_activeAt_iff
  primSetAt_congr_ancestors)
open scoped BigOperators ENNReal

private abbrev GeData (r : ℕ) := AddressSpace.Data PhysPort r
private abbrev GeCode (r : ℕ) := AddressSpace.Code physSig .exact r
private abbrev geMap {r : ℕ} (cd : AddressSpace.Code coreSig .exact r) : GeCode r :=
  cd.mapPort CorePort.toPhys coreSig_le_physSig

/-! ## Section 1: Public Exit Contract -/

/-- Exit postcondition of `exists_globalRehash_phys` on `physSig`. Preserves all seven
`PhysPort`s via `frame` (`.cfg`, `.rootPref`, `.bridgeSeed`, `.rKeys` verbatim; cell width and
frontier of all seven ports; non-`tmp` registers; and the `.core` memory tail
`[coreWords h c.w, ∞)`), and exhibits a valid post-rehash `TreeState` and storage-level map for
`d'` with unchanged `c.scheme`, `c.padCard`, and `c.st.sentCount`, and canonical waiting lists
`canonFullWait P st'.seeds c.S'`. -/
structure GlobalRehashPost {U V n R p_min q_min p_max q_max r m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (d' : (canonicalSchedule h).PaddedDict)
    (tmp : Fin m → Fin r) (x z : AddressSpace.Data PhysPort r) : Prop where
  /-- Full seven-port frame, register preservation, and `[coreWords h c.w, ∞)` core tail. -/
  frame : PhysRehashFrame h c.w tmp x z
  /-- Assembled post-rehash abstract tree state, `TreeStoreRep` (including
  `RootPoolOverflowEmpty`), `WellFormedPadded` (including `AllGoodSeeds`), and `canonFullWait`. -/
  state :
    let P := canonicalSchedule h
    let mem := (z.addressSpaces .core).mem
    ∃ (st' : P.TreeState) (sl' : Fin P.paddedUniv → ℕ),
      st'.seeds = coreSeedsOf h c.w mem ∧
      st'.sentCount = c.st.sentCount ∧
      TreeStoreRep h c.w c.scheme st' c.padCard (coreView h c.w 0 mem) ∧
      st'.WellFormedPadded c.scheme d' sl' ∧
      waitEntriesOf P st' = canonFullWait P st'.seeds c.S'


/-! ## Section 2: Level-`0` Seed Copy and Coordinate Transport -/

private abbrev scSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p
private abbrev scRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

/-- Five-word runtime input `(w, sb, descOff, fb, altOff)` for `copySeed0Store`. -/
private structure CopySeed0Args where
  /-- Word width. -/
  w : ℕ
  /-- Canonical bitstream base word address. -/
  sb : ℕ
  /-- Level-descriptor table bit offset. -/
  descOff : ℕ
  /-- Level-descriptor field bit width. -/
  fb : ℕ
  /-- Alternate seed-region bit offset `altSeedRegionOffOf P`. -/
  altOff : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `CopySeed0Args`. -/
private word_enc_structure encCopySeed0Args : CopySeed0Args where
  w : wordWords, sb : wordWords, descOff : wordWords, fb : wordWords, altOff : wordWords

private instance : WordEncoding CopySeed0Args := ⟨5, encCopySeed0Args⟩

private abbrev scCopyLoc (a : CopySeed0Args) : LevelDescLoc :=
  { streamBase := a.sb, descBaseOff := a.descOff, fieldBits := a.fb, wordBits := a.w, level := 0 }

private def scCopySeed0Prog (a : CopySeed0Args) : Memory.Prog Unit := do
  let d0 ← readLevelDescGenProg (scCopyLoc a)
  copyBitsLoopProg (⟨a.w, a.sb, a.altOff, d0.seedBaseOff⟩, d0.nodeHashSeedBits)

private def ScCopySeed0Pre (w : ℕ) (a : CopySeed0Args) (s : Memory.State) : Prop :=
  let pD := readLevelDescGenProg (scCopyLoc a)
  let d0 := scRes s pD
  LevelDescAccessPre w (scCopyLoc a) s ∧
    CopyBitsLoopPre w (⟨a.w, a.sb, a.altOff, d0.seedBaseOff⟩, d0.nodeHashSeedBits) (scSt s pD)

private theorem realizesBounded_scCopySeed0 :
    RealizesBounded .exact scCopySeed0Prog encode encode ScCopySeed0Pre (fun _ _ => 0) := by
  realize [realizesBounded_readLevelDescGen, realizesBounded_copyBitsLoop]
  all_goals
    obtain ⟨_, _⟩ := h
    assumption

/-- Single-port `coreSig` store program copying the alternate level-`0` seed into
`CoreRegion.seeds` one bit at a time. -/
private def copySeed0Store (a : CopySeed0Args) : Store.Prog coreSig Unit :=
  Store.onPort .core rfl (scCopySeed0Prog a)

/-- Non-exposed safety domain for `copySeed0Store`, discharged by `copySeed0_storeTriple`. -/
private def CopySeed0StorePre (w : ℕ) (a : CopySeed0Args) (s : AddressSpaceStore CorePort) : Prop :=
  (s .core).width = w ∧ Fits w (s .core).frontier ∧
    ScCopySeed0Pre w a ⟨(s .core).mem, (s .core).frontier⟩ ∧
    (scSt ⟨(s .core).mem, (s .core).frontier⟩ (scCopySeed0Prog a)).frontier ≤ (s .core).frontier

/-- Uniform `Store.Realizes coreSig .exact` (`work = 0`) certificate for `copySeed0Store`. -/
private theorem realizes_copySeed0Store :
    Store.Realizes coreSig .exact copySeed0Store encode encode
      CopySeed0StorePre (fun _ _ => 0) :=
  Store.Realizes.of_realizesBounded (σ := coreSig) CorePort.core rfl realizesBounded_scCopySeed0

/-- Non-resizing `CoreRegion` footprint covering the level-`0` seed slice
`[0, P.nodeHashSeedBits 0)` inside `CoreRegion.seeds`. -/
private def topSeedFp (P : TreeSchedule) : StoreFootprint CoreRegion where
  bits | .seeds => Set.Ico 0 (P.nodeHashSeedBits 0) | _ => ∅
  resize := ∅

section CopyAndTransport

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- A `topSeedFp` mutation leaves every level-`1` `RootSubtreeRep` unchanged. -/
private theorem rootSubtree_of_topSeed {w tc : ℕ}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {u : Fin ((canonicalSchedule h).numNodes 1)}
    {r r' : AddressSpaceStore CoreRegion} {row : ℕ → ℕ}
    (hmod : ModifiesStore (topSeedFp (canonicalSchedule h)) r r')
    (hr : RootSubtreeRep (canonicalSchedule h) w scheme st u tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r) row) :
    RootSubtreeRep (canonicalSchedule h) w scheme st u tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r') row := by
  let P := canonicalSchedule h
  have hsd {j x : ℕ} (hj0 : j ≠ 0) (hjd : j ≤ P.depth) (hx : x < P.numNodes j) :
      Disjoint (Set.Ico ((∑ i ∈ Finset.range j, levelSeedSliceBits P i) + x * P.nodeHashSeedBits j)
          ((∑ i ∈ Finset.range j, levelSeedSliceBits P i) + x * P.nodeHashSeedBits j +
            P.nodeHashSeedBits j))
        (Set.Ico 0 (P.nodeHashSeedBits 0)) := by
    simpa only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.add_zero,
      Nat.zero_add] using seed_slot_disj P hjd (Nat.zero_le _) hx (P.numNodes_pos 0) (Or.inl hj0)
  have hget : (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r' =
      (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r := by
    refine BitLayout.get_eq_of_disjoint _ hmod (fun _ => Set.notMem_empty _) fun sl => ?_
    cases sl with
    | root fr =>
      cases fr with
      | seed => exact hsd Nat.one_ne_zero (Nat.one_le_of_lt P.two_le_depth) u.isLt
      | _ => exact Set.disjoint_empty _
    | child b s =>
      have ps := resolve_spec s P.two_le_depth (P.childNodeEquiv 1 (u, b))
      dsimp only [rootSubtreeLayoutWith, subtreeLayoutWith]
      rcases hres : s.resolve (P.childNodeEquiv 1 (u, b)) with ⟨m, x, fm⟩
      dsimp only [P] at hres ps
      rw [hres] at ps
      obtain ⟨h2m, hmd, hx, _⟩ := ps
      cases fm with
      | seed => exact hsd (by omega) hmd hx
      | wait => exact Set.disjoint_empty _
      | nodeMeta | sub3Seed | spillHdr | payload =>
        dsimp only [nodeSpanWith]
        split_ifs <;> exact Set.disjoint_empty _
  rwa [hget]

private theorem ge_copySeed0_meta {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment} {m₀ t : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ m₀.frontier)
    (hmeta : GlobalCoreMeta c seeds m₀.mem)
    (hs0_eq : seedBaseOffOf (canonicalSchedule h) 0 = seedRegionOffOf (canonicalSchedule h))
    (ha0_eq : altSeedBaseOffOf (canonicalSchedule h) 0 = altSeedRegionOffOf (canonicalSchedule h))
    (hsep0 : seedRegionOffOf (canonicalSchedule h) + (canonicalSchedule h).nodeHashSeedBits 0 ≤
      altSeedRegionOffOf (canonicalSchedule h))
    (hml : Memory.Modifies
      (Set.Ico (canonicalTreeLayout h c.w 0).mm.streamBase
        ((canonicalTreeLayout h c.w 0).mm.streamBase +
          packedWords (forestBitOffOf (canonicalSchedule h)) 1 c.w)) m₀ t)
    (hcp : ∀ i < (canonicalSchedule h).nodeHashSeedBits 0,
      readBitsAt (canonicalTreeLayout h c.w 0).mm.streamBase
        (seedRegionOffOf (canonicalSchedule h) + i) 1 c.w t.mem =
      readBitsAt (canonicalTreeLayout h c.w 0).mm.streamBase
        (altSeedRegionOffOf (canonicalSchedule h) + i) 1 c.w m₀.mem)
    (hout : ∀ o, (o + 1 ≤ seedRegionOffOf (canonicalSchedule h) ∨
        seedRegionOffOf (canonicalSchedule h) + (canonicalSchedule h).nodeHashSeedBits 0 ≤ o) →
      readBitsAt (canonicalTreeLayout h c.w 0).mm.streamBase o 1 c.w t.mem =
      readBitsAt (canonicalTreeLayout h c.w 0).mm.streamBase o 1 c.w m₀.mem) :
    ModifiesStore (topSeedFp (canonicalSchedule h))
      (coreView h c.w 0 m₀.mem) (coreView h c.w 0 t.mem) ∧
    GlobalCoreMeta c (replaceSeedRow seeds 0 (fun _ => altTopSeedOf h c.w m₀.mem)) t.mem := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
  have hcm : ModifiesStore (topSeedFp P) (coreView h c.w 0 m₀.mem) (coreView h c.w 0 t.mem) :=
    coreModifies_of_stream_bits (tot := forestBitOffOf P) h (topSeedFp P) hml hfr
      fun o _ hcb => hout o (hcb .seeds le_rfl hsep0 fun j _ hj =>
        ⟨Nat.zero_le j, by
          change seedRegionOffOf P + j < seedRegionOffOf P + P.nodeHashSeedBits 0 at hj
          omega⟩)
  have hsn : seedNodeBitOff (canonicalSchedule h) 0 0 0 =
      seedRegionOffOf (canonicalSchedule h) := by
    simp only [seedNodeBitOff, seedLevelBaseOff, ↓reduceIte, Nat.zero_mul, Nat.add_zero, hs0_eq]
  obtain ⟨hs_r0, hs_off⟩ := extractAllSeeds_step_node (streamBase := sb) (useAlt := 0) (j := 0)
    (mem := m₀.mem) (mem' := t.mem) h c.u_fit.le (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
    fun pos _ _ hdisj => by
      rw [hsn] at hdisj
      exact hout pos hdisj
  have htop_eq : extractNodeSeed (canonicalSchedule h) 0 sb
      (seedRegionOffOf (canonicalSchedule h)) (canonicalSchedule h).cap c.w t.mem =
      altTopSeedOf h c.w m₀.mem := by
    dsimp only [altTopSeedOf]
    rw [ha0_eq]
    exact extractNodeSeed_canonical_congr_off h c.u_fit.le hcp
  have hsd' : extractAllSeeds (canonicalSchedule h) 0 sb (canonicalSchedule h).cap c.w t.mem =
      replaceSeedRow seeds 0 (fun _ => altTopSeedOf h c.w m₀.mem) :=
    (replaceSeedRow_ext_iff (Nat.zero_le _)
      (fun i hi v hi0 => (hs_off i hi v hi0).trans
        (congrArg (fun g : P.SeedAssignment => g.seed i hi v) hmeta.ready.seeds_eq)) _).mpr
      (funext fun v => by
        rw [hs_r0, Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩, Function.update_self, hsn, htop_eq])
  obtain ⟨hhr, htr⟩ := hdr_tabs_of_toBits rfl
    (hcm.toBits_eq (t := .hdr) (Set.notMem_empty _) Set.notMem_empty)
    (hcm.toBits_eq (t := .tabs) (Set.notMem_empty _) Set.notMem_empty)
    hmeta.hdr_rep hmeta.tabs_rep
  obtain ⟨_, hmm, _, hch, hdesc, _⟩ :=
    (staticTabsRep_core_iff (base := 0) h c.u_fit.le le_rfl c.scheme t.mem).mpr htr
  exact ⟨hcm, hhr, htr,
    ⟨rebuild_clmul_of_mod h c.u_fit.le hcm (Set.notMem_empty _) Set.notMem_empty
        hmeta.ready.clmulRep, hdesc, hsd'⟩, hmm, hch⟩

/-- Canonical safety precondition and `48 + 6 * P.nodeHashSeedBits 0` `Store.StoreTriple` for
`copySeed0Store`, updating `CoreRegion.seeds` at level `0` and `GlobalCoreMeta`. -/
private theorem copySeed0_storeTriple {c : GlobalSampleCtx h}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : AddressSpaceStore CorePort}
    (hw : (s .core).width = c.w) (hfr : 0 + totalSpaceWords h c.w ≤ (s .core).frontier)
    (hwf : Memory.WellFormed c.w ⟨(s .core).mem, (s .core).frontier⟩)
    (hmeta : GlobalCoreMeta c seeds (s .core).mem) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    let a : CopySeed0Args := ⟨c.w, sb, descBaseOffOf P, descFieldBits P, altSeedRegionOffOf P⟩
    let seeds' := replaceSeedRow seeds 0 (fun _ => altTopSeedOf h c.w (s .core).mem)
    CopySeed0StorePre c.w a s ∧
    Store.StoreTriple c.w s (copySeed0Store a) (48 + 6 * P.nodeHashSeedBits 0)
      (StoreFootprint.only {.core}) fun _ s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h c.w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        ModifiesStore (topSeedFp P)
          (coreView h c.w 0 (s .core).mem) (coreView h c.w 0 (s' .core).mem) ∧
        GlobalCoreMeta c seeds' (s' .core).mem := by
  intro P sb a seeds'
  let m₀ : Memory.State := ⟨(s .core).mem, (s .core).frontier⟩
  have hpf := canonical_preForest_ctx h c.u_fit.le
  have hfr_fbo := canonical_forest_frontier (s := m₀) hfr
  obtain ⟨hd_bd, hd_pre⟩ := levelDesc_access_of_le (wordBits := c.w) rfl hpf.fb_pos hpf.fb_le_w
    hpf.desc_le_fbo hpf.fit_fbo hfr_fbo (Nat.zero_le P.depth)
  have hd_ft := readLevelDesc_framedTriple (w := c.w) (loc := scCopyLoc a) rfl hpf.fb_pos hd_bd
    hpf.w_pos hfr_fbo
  obtain ⟨hs_d, _, hr_d⟩ := readLevelDesc_state_and_cost (scCopyLoc a) m₀
  have hrow : readLevelDescPure (scCopyLoc a) m₀.mem =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0 :=
    hmeta.ready.descRep 0 (Nat.zero_le _)
  have hs0_eq : seedBaseOffOf P 0 = seedRegionOffOf P := by
    simp only [seedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  have ha0_eq : altSeedBaseOffOf P 0 = altSeedRegionOffOf P := altSeedBaseOffOf_zero P
  obtain ⟨hsep0, hend0⟩ := seedBaseOffOf_add_nodeHashSeedBits_le P (Nat.zero_le _)
    (P.numNodes_pos 0)
  simp only [Nat.zero_mul, Nat.add_zero, hs0_eq, ha0_eq] at hsep0 hend0
  have hend : altSeedRegionOffOf P + P.nodeHashSeedBits 0 ≤ forestBitOffOf P :=
    hend0.trans (coreStreamCut_mono h (by decide : 6 ≤ 23))
  obtain ⟨hlp_p, hlp_ft⟩ := copyBitsLoop_spec hpf.fit_fbo (Or.inl hsep0) hend
    (hsep0.trans ((Nat.le_add_right _ _).trans hend)) hfr_fbo hwf
  obtain ⟨_, t, _, _, hl_eq, hml, hfrt, _, hcp, hout⟩ := hlp_ft.exists_eq
  obtain ⟨hcm, hmeta'⟩ := ge_copySeed0_meta hfr hmeta hs0_eq ha0_eq hsep0 hml hcp hout
  have hft : Memory.FramedTriple c.w m₀ (scCopySeed0Prog a) (48 + 6 * P.nodeHashSeedBits 0)
      (Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 c.w)) fun _ u =>
        u.frontier = (s .core).frontier ∧ u = t := by
    dsimp only [scCopySeed0Prog]
    refine hd_ft.call_eq (Set.empty_subset _) ?_
    rw [hrow]
    dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets, a]
    rw [hs0_eq]
    exact hl_eq.mono le_rfl fun _ _ ⟨_, hu⟩ => ⟨(congrArg Memory.State.frontier hu).trans hfrt, hu⟩
  have hfbo_le : sb + packedWords (forestBitOffOf P) 1 c.w ≤ totalSpaceWords h c.w :=
    (canonical_forest_frontier (h := h) (w := c.w) (base := 0)
      (s := ⟨fun _ => 0, 0 + totalSpaceWords h c.w⟩) le_rfl).trans_eq (Nat.zero_add _)
  obtain ⟨hfr0, _, hof⟩ := onPort_core_step h
    (M := Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 c.w)) hw hwf
    (fun _ hm => hm.2.trans_le hfbo_le) hft (fun _ _ hp => hp.1)
  refine ⟨⟨hw, hwf.frontier_fits, ?_, hfr0⟩,
    hof.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
      fun _ s' _ ⟨hce, _, _, htl, _, hu⟩ => ?_⟩
  · change ScCopySeed0Pre c.w a m₀
    dsimp only [ScCopySeed0Pre, scRes, scSt]
    rw [hr_d, hs_d, hrow]
    dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets, a]
    rw [hs0_eq]
    exact ⟨hd_pre, hlp_p⟩
  · have hmem : (s' .core).mem = t.mem := congrArg Memory.State.mem hu
    refine ⟨hce, htl, ?_, ?_⟩
    · rwa [hmem]
    · rwa [hmem]

private theorem ge_transport_sem {P : TreeSchedule}
    {s0 seeds gAlt seeds' : P.SeedAssignment} {S' : Finset (Fin P.paddedUniv)}
    {u : Fin (P.numNodes 1)} {An : Finset (P.PrimId 1)}
    {sl_u : Fin P.paddedUniv → ℕ} {vD' : Fin P.paddedUniv → Fin P.valBound}
    {j : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth} {v : Fin (P.numNodes j)}
    {dom : Finset (Fin (2 ^ P.idBits j))}
    {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}
    (hg0 : seeds'.seed 0 (Nat.zero_le _) = gAlt.seed 0 (Nat.zero_le _))
    (hAn_eq : An = seeds'.primSetAt S' 1 (Nat.one_le_of_lt P.two_le_depth) u)
    (hcoord : ∀ p : P.PrimId 1,
      seeds.levelCoordEquiv j h1j hjd (liftPrimOne s0 u p) =
        seeds'.levelCoordEquiv j h1j hjd (liftPrimOne seeds' u p))
    (hin : P.InSubtree 1 u j v)
    (hsem : NodeStoreSem seeds (An.map (liftPrimOne s0 u)) sl_u
      (fun y => vD' (liftPrimOne gAlt u (prim1OfPaddedKey P y))) h1j hjd v dom qry) :
    NodeStoreSem seeds' S' (fun y => sl_u (liftPrimOne s0 u (prim1OfPaddedKey P y)))
      vD' h1j hjd v dom qry := by
  let h1d := Nat.one_le_of_lt P.two_le_depth
  have hnode (p : P.PrimId 1) :
      seeds.nodeAt j hjd (liftPrimOne s0 u p) = seeds'.nodeAt j hjd (liftPrimOne seeds' u p) :=
    (seeds.levelCoordEquiv_node h1j hjd _).symm.trans
      ((congrArg TreeSchedule.LevelCoord.node (hcoord p)).trans
        (seeds'.levelCoordEquiv_node h1j hjd _))
  have hlift {y : Fin P.paddedUniv} (hyS : y ∈ S') (hnv : seeds'.nodeAt j hjd y = v) :
      liftPrimOne seeds' u (prim1OfPaddedKey P y) = y ∧ prim1OfPaddedKey P y ∈ An := by
    have hly := liftPrimOne_prim1OfPaddedKey seeds' h1d
      (harvest_nodeAt_of_inSubtree h1j hjd hin hnv)
    refine ⟨hly, ?_⟩
    rwa [hAn_eq, grMem_primSetAt_one_iff, hly]
  refine ⟨?_, fun y hy hsly => ?_⟩
  · rw [hsem.dom_eq]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, mem_activeAt_iff, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨⟨p, hpA, rfl⟩, hnv⟩, hsx⟩, rfl⟩
      have hyS : liftPrimOne seeds' u p ∈ S' :=
        (grMem_primSetAt_one_iff _ _ _ _ _).mp (Eq.mp (congrArg (p ∈ ·) hAn_eq) hpA)
      exact ⟨liftPrimOne seeds' u p, ⟨⟨hyS, (hnode p).symm.trans hnv⟩, by rwa [grPrim1_lift]⟩,
        (congrArg TreeSchedule.LevelCoord.id (hcoord p)).symm⟩
    · rintro ⟨y, ⟨⟨hyS, hnv⟩, hsx⟩, rfl⟩
      obtain ⟨hly, hpA⟩ := hlift hyS hnv
      refine ⟨liftPrimOne s0 u (prim1OfPaddedKey P y),
        ⟨⟨⟨_, hpA, rfl⟩, (hnode _).trans (by rwa [hly])⟩, hsx⟩, ?_⟩
      have hc := congrArg TreeSchedule.LevelCoord.id (hcoord (prim1OfPaddedKey P y))
      rwa [hly] at hc
  · obtain ⟨hyS, hnv⟩ := mem_activeAt_iff.mp hy
    let p := prim1OfPaddedKey P y
    have ⟨hly, hpA⟩ : liftPrimOne seeds' u p = y ∧ p ∈ An := hlift hyS hnv
    have hq := hsem.query_eq (liftPrimOne s0 u p)
      (mem_activeAt_iff.mpr ⟨Finset.mem_map_of_mem _ hpA, (hnode p).trans (by rwa [hly])⟩) hsly
    have hc := hcoord p
    rw [hly] at hc
    rw [show seeds.idAt j h1j hjd (liftPrimOne s0 u p) = seeds'.idAt j h1j hjd y from
        congrArg TreeSchedule.LevelCoord.id hc,
      show seeds.quotAt j h1j hjd (liftPrimOne s0 u p) = seeds'.quotAt j h1j hjd y from
        congrArg TreeSchedule.LevelCoord.quot hc,
      grPrim1_lift, ← grLiftPrimOne_congr hg0 u p, hly] at hq
    exact hq

/-- Transport level-`1` active cardinality, storage-level bounds, and `NodeStoreSem` of root
`u` from `An.map (liftPrimOne s0 u)` to `S'` across replacing the level-`0` seed row with
`s0'`. -/
private theorem transport_root_seed0 {P : TreeSchedule}
    {s0 seeds : P.SeedAssignment} {s0' : P.NodeSeed 0}
    {S' : Finset (Fin P.paddedUniv)} {u : Fin (P.numNodes 1)}
    {sl_u : Fin P.paddedUniv → ℕ} {vD' : Fin P.paddedUniv → Fin P.valBound}
    (hs0 : seeds.seed 0 (Nat.zero_le _) = s0.seed 0 (Nat.zero_le _)) :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let gAlt := replaceSeedRow s0 0 (fun _ => s0')
    let seeds' := replaceSeedRow seeds 0 (fun _ => s0')
    let An := gAlt.primSetAt S' 1 h1d u
    let Su := An.map (liftPrimOne s0 u)
    let sl' : Fin P.paddedUniv → ℕ := fun y => sl_u (liftPrimOne s0 u (prim1OfPaddedKey P y))
    An.card = (seeds'.activeAt S' 1 h1d u).card ∧
    ((∀ y ∈ seeds.activeAt Su 1 h1d u, 1 ≤ sl_u y ∧ sl_u y ≤ P.depth) →
      ∀ y ∈ seeds'.activeAt S' 1 h1d u, 1 ≤ sl' y ∧ sl' y ≤ P.depth) ∧
    ∀ {j : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth} {v : Fin (P.numNodes j)}
      {dom : Finset (Fin (2 ^ P.idBits j))}
      {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)},
      P.InSubtree 1 u j v →
      NodeStoreSem seeds Su sl_u (fun y => vD' (liftPrimOne gAlt u (prim1OfPaddedKey P y)))
        h1j hjd v dom qry →
      NodeStoreSem seeds' S' sl' vD' h1j hjd v dom qry := by
  intro h1d gAlt seeds' An Su sl'
  have hg0 : seeds'.seed 0 (Nat.zero_le _) = gAlt.seed 0 (Nat.zero_le _) :=
    funext fun v => (replaceSeedRow_seed_self seeds (Nat.zero_le _) (fun _ => s0') v).trans
      (replaceSeedRow_seed_self s0 (Nat.zero_le _) (fun _ => s0') v).symm
  have hAn_eq : An = seeds'.primSetAt S' 1 h1d u :=
    primSetAt_congr_ancestors S' h1d u fun i hi => by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact (congrFun hg0 _).symm
  have hcoord (p : P.PrimId 1) {j : ℕ} (h1j : 1 ≤ j) (hjd : j ≤ P.depth) :
      seeds.levelCoordEquiv j h1j hjd (liftPrimOne s0 u p) =
        seeds'.levelCoordEquiv j h1j hjd (liftPrimOne seeds' u p) :=
    levelCoordEquiv_of_primCoordAt_one
      (fun i hi hi1 v => (replaceSeedRow_seed_of_ne _ hi (by omega) _ v).symm)
      (by
        rw [← grLiftPrimOne_congr hs0 u p, primCoordAt_one_liftPrimOne,
          primCoordAt_one_liftPrimOne]) j h1j hjd
  refine ⟨(congrArg Finset.card hAn_eq).trans (card_primSetAt_one_eq seeds' S' h1d u),
    fun hsl y hy => ?_,
    fun hin hsem => ge_transport_sem hg0 hAn_eq (fun p => hcoord p _ _) hin hsem⟩
  obtain ⟨hyS, hyu⟩ := mem_activeAt_iff.mp hy
  have hpA : prim1OfPaddedKey P y ∈ An := by
    rw [hAn_eq, grMem_primSetAt_one_iff, liftPrimOne_prim1OfPaddedKey seeds' h1d hyu]
    exact hyS
  exact hsl _ (by
    rw [grActiveAt_one_map_lift hs0]
    exact Finset.mem_map_of_mem _ hpA)

end CopyAndTransport

/-! ## Section 3: Resampling Invariant and Full-Tree Assembly -/

section Inv

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Stage 4 forest-resampling memory invariant after resampling roots `0 .. i - 1`. -/
private structure ResampleMem (c : GlobalSampleCtx h) (d' : (canonicalSchedule h).PaddedDict)
    (s0' : (canonicalSchedule h).NodeSeed 0) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header, static tables, readiness, and lookup tables. -/
  meta_rep : GlobalCoreMeta c (coreSeedsOf h c.w mem) mem
  /-- Installed primary level-`0` root seed equals `s0'`. -/
  top_eq : (coreSeedsOf h c.w mem).seed 0 (Nat.zero_le _)
    ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ = s0'
  /-- Shared root value pool (empty overflow) and per-root subtrees. -/
  forest :
    let P := canonicalSchedule h
    let g := coreSeedsOf h c.w mem
    let rv := coreView h c.w 0 mem
    let vD' : Fin P.paddedUniv → Fin P.valBound := fun y => (d' y).getD ⟨0, P.val_pos⟩
    ∃ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      SharedRootPoolRep h c.w cnts vals (rv .rootPoolDir) ((rootPoolValSpan h).get rv) ∧
      RootPoolOverflowEmpty P cnts ∧
      ∀ u : Fin (P.numNodes 1),
        ∃ (st_u : P.TreeState) (sl_u : Fin P.paddedUniv → ℕ),
          RootStored h c.w c.scheme c.S' vD' g u (cnts u.val) st_u sl_u rv (vals u.val) ∧
          (u.val < i → RootDone c.S' g u st_u sl_u)

/-- Advance `ResampleMem` from `u₁.val` to `u₁.val + 1` across an `opMode = 3` level-`1`
subtree rehash at `u₁`. -/
private theorem ResampleMem.of_rehash {c : GlobalSampleCtx h}
    {d' : (canonicalSchedule h).PaddedDict}
    {s0' : (canonicalSchedule h).NodeSeed 0} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {m₀ m₁ : ℕ → ℕ}
    (hmeta : GlobalCoreMeta c (coreSeedsOf h c.w m₀) m₀)
    (htop : (coreSeedsOf h c.w m₀).seed 0 (Nat.zero_le _)
      ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ = s0')
    (hemp : RootPoolOverflowEmpty (canonicalSchedule h) cnts)
    (hroots : ∀ u : Fin ((canonicalSchedule h).numNodes 1),
      let P := canonicalSchedule h
      let g := coreSeedsOf h c.w m₀
      ∃ (st_u : P.TreeState) (sl_u : Fin P.paddedUniv → ℕ),
        RootStored h c.w c.scheme c.S' (fun y => (d' y).getD ⟨0, P.val_pos⟩) g u (cnts u.val)
          st_u sl_u (coreView h c.w 0 m₀) (vals u.val) ∧
        (u.val < u₁.val → RootDone c.S' g u st_u sl_u))
    (hp : RehashLvl1Post h c.w 3
      ((coreSeedsOf h c.w m₀).activeAt c.S' 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card
      c.scheme (coreSeedsOf h c.w m₀) c.S' u₁
      (fun y => (d' y).getD ⟨0, (canonicalSchedule h).val_pos⟩) cnts vals m₀ m₁) :
    ResampleMem c d' s0' (u₁.val + 1) m₁ := by
  let P := canonicalSchedule h
  let h1d := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨vals', st_n, sl_n, hpool', hvals', _, hsub_n, hsl_n, hsem_n, hfull_n, hwait_n⟩ :=
    hp.state
  have hact1 :
      (coreSeedsOf h c.w m₁).activeAt c.S' 1 h1d u₁ =
        (coreSeedsOf h c.w m₀).activeAt c.S' 1 h1d u₁ :=
    activeAt_congr_ancestors c.S' h1d u₁ fun j hj => hp.seed_off j _ _ fun ⟨h1, _⟩ => by omega
  refine ⟨hmeta.of_rehash hp,
    (hp.seed_off 0 (Nat.zero_le _) _ fun ⟨h1, _⟩ => by omega).trans htop,
    _, vals', hpool', fun u hlo hhi => by
      have hu1 := u₁.isLt
      rw [Function.update_of_ne (by omega)]
      exact hemp u hlo hhi,
    fun u => ?_⟩
  by_cases hu : u = u₁
  · rw [hu, Function.update_self]
    exact ⟨st_n, sl_n, ⟨hp.c1_add.trans (congrArg Finset.card hact1.symm),
      hsub_n, hsl_n, hsem_n⟩, fun _ => ⟨hp.seed_good, hfull_n, hwait_n⟩⟩
  · have hnu := Fin.val_ne_of_ne hu
    rw [Function.update_of_ne hnu]
    obtain ⟨st_u, sl_u, hs, hdone⟩ := hroots u
    exact ⟨st_u, sl_u,
      hs.of_sibling hu
        (hp.modifies.mono (rehashLvl1Fp_subset_rootSubtreeWriteFp 3 u₁) Set.Subset.rfl)
        rfl (fun i hi => hvals' u.val (by
          have := u.isLt
          omega) hnu i hi) hp.seed_off,
      fun hlt => (hdone ((Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right hnu)).of_sibling
        hu hp.seed_off⟩

/-- Establish `ResampleMem` at `i = 0` from `MigratePost` and a `topSeedFp` level-`0` seed
install. -/
private theorem ResampleMem.init {r : ℕ} {c : GlobalSampleCtx h}
    {d' : (canonicalSchedule h).PaddedDict}
    {mMig : ℕ} {sub : Fin mMig → Fin r} {y₁ y₂ : AddressSpace.Data PhysPort r} {mem₃ : ℕ → ℕ}
    (hmp : MigratePost c d' sub y₁ y₂)
    (hcm : ModifiesStore (topSeedFp (canonicalSchedule h))
      (coreView h c.w 0 (y₂.addressSpaces .core).mem) (coreView h c.w 0 mem₃))
    (hmeta₃ : GlobalCoreMeta c
      (replaceSeedRow (coreSeedsOf h c.w (y₂.addressSpaces .core).mem) 0
        (fun _ => altTopSeedOf h c.w (y₂.addressSpaces .core).mem)) mem₃) :
    ResampleMem c d' (altTopSeedOf h c.w (y₁.addressSpaces .core).mem) 0 mem₃ := by
  let s0' := altTopSeedOf h c.w (y₁.addressSpaces .core).mem
  let seeds' := replaceSeedRow (coreSeedsOf h c.w (y₂.addressSpaces .core).mem) 0 (fun _ => s0')
  have hmeta' : GlobalCoreMeta c seeds' mem₃ := by
    dsimp only [seeds', s0']
    rwa [← hmp.alt_eq]
  have hsd : coreSeedsOf h c.w mem₃ = seeds' := hmeta'.ready.seeds_eq
  obtain ⟨cnts, vals, hpool, hemp, hroots⟩ := hmp.forest
  refine ⟨by rwa [hsd], by
      rw [hsd]
      exact replaceSeedRow_seed_self _ _ _ _,
    cnts, vals, sharedRootPoolRep_of_coreModifies hcm (Set.notMem_empty _) (Set.notMem_empty _)
      Set.notMem_empty (Set.disjoint_empty _) hpool, hemp, fun u => ?_⟩
  obtain ⟨st_u, sl_u, hca, hsub, hsl, hsem⟩ := hroots u
  obtain ⟨hcard, hsl_t, hsem_t⟩ := transport_root_seed0 (s0' := s0') (S' := c.S') (u := u)
    (sl_u := sl_u) (vD' := fun y => (d' y).getD ⟨0, (canonicalSchedule h).val_pos⟩)
    hmp.seed_zero_eq
  rw [hsd]
  exact ⟨st_u, fun y => sl_u (liftPrimOne c.st.seeds u (prim1OfPaddedKey _ y)),
    ⟨hca.trans hcard, rootSubtree_of_topSeed hcm hsub, hsl_t hsl,
      fun j h1j hjd v hin => hsem_t hin (hsem j h1j hjd v hin)⟩,
    fun h0 => absurd h0 (Nat.not_lt_zero _)⟩

end Inv

/-! ## Section 4: Stage 4 Loop Fragments and Law Composition -/

private def geCopySlots : Fin 5 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 18 | ⟨3, _⟩ => 19 | ⟨4, _⟩ => 41

private def geSrcS4 {r m : ℕ} (tmp : Fin m → Fin r) (h6 : 6 ≤ m) : Fin 7 → Fin r
  | ⟨0, _⟩ => tmp ⟨2, by omega⟩ | ⟨1, _⟩ => tmp ⟨3, by omega⟩
  | ⟨2, _⟩ => tmp ⟨1, by omega⟩ | ⟨3, _⟩ => tmp ⟨1, by omega⟩
  | ⟨4, _⟩ => tmp ⟨1, by omega⟩ | ⟨5, _⟩ => tmp ⟨4, by omega⟩
  | ⟨6, _⟩ => tmp ⟨1, by omega⟩

/-- Step-indexed Markov kernel resampling level-`1` root `u₁` via `subtreeSeedPMF` when
`u₁ < P.numNodes 1`, and returning `PMF.pure s` otherwise. -/
private noncomputable def resampleRootKern {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (u₁ : ℕ) (s : P.SeedAssignment) : PMF P.SeedAssignment :=
  if hu : u₁ < P.numNodes 1 then subtreeSeedPMF P hcr S 1 ⟨u₁, hu⟩ s else PMF.pure s

/-- For `u₁ < P.numNodes 1`, `resampleRootKern` has pointwise mass `subtreeSeedDensity`. -/
private theorem resampleRootKern_apply {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1)
    (s g : P.SeedAssignment) :
    resampleRootKern hcr S u₁ s g = subtreeSeedDensity P hcr S 1 ⟨u₁, hu₁⟩ s g := by
  dsimp only [resampleRootKern]
  rw [dite_eq_left hu₁, subtreeSeedPMF_apply]

private theorem ge_disj_s4 {r m nReh : ℕ} {tmp : Fin m → Fin r} (htmp : Function.Injective tmp)
    (h6 : 6 ≤ m) (hle : 5 + (1 + nReh) ≤ m) :
    ∀ i j, geSrcS4 tmp h6 i ≠ grRegSlice tmp 5 (1 + nReh) hle j :=
  fun i j => match i with
    | ⟨0, _⟩ => grNe_regSlice htmp hle (show 2 < 5 by decide) j
    | ⟨1, _⟩ => grNe_regSlice htmp hle (show 3 < 5 by decide) j
    | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => grNe_regSlice htmp hle (show 1 < 5 by decide) j
    | ⟨5, _⟩ => grNe_regSlice htmp hle (show 4 < 5 by decide) j

/-- Load configuration slots `2, 3, 18, 19, 41` into `tmp[0..4]` and run `emitCopy` at `tmp[5..)`
to install the alternate level-`0` seed into `CoreRegion.seeds`. -/
private def copySeed0PhysCode {r m nCopy : ℕ}
    (emitCopy : ∀ {r' : ℕ}, (Fin 5 → Fin r') → (Fin (0 + nCopy + 1) → Fin r') →
      AddressSpace.Code coreSig .exact r')
    (tmp : Fin m → Fin r) (hC : 6 + nCopy ≤ m) : AddressSpace.Code physSig .exact r :=
  .seq (geMap (emitCfgWords 5 geCopySlots (grRegSlice tmp 0 5 (by omega))))
    (geMap (emitCopy (grRegSlice tmp 0 5 (by omega))
      (grRegSlice tmp 5 (0 + nCopy + 1) (by omega))))

/-- Load `P.numNodes 1` (slot `5`), set constants `0, 1, 3`, and resample every level-`1` root
subtree `0 .. P.numNodes 1 - 1` via `emitReh` (`opMode = 3`). -/
private def resampleForestCode {r m nReh : ℕ} (emitReh : RehLvl1Emit nReh)
    (tmp : Fin m → Fin r) (hR : 6 + nReh ≤ m) : AddressSpace.Code physSig .exact r :=
  .seq (geMap (emitCfgWords 1 (fun _ => 5) (grRegSlice tmp 0 1 (by omega)))) <|
  .seq (.op (.const (tmp ⟨1, by omega⟩) 0)) <|
  .seq (.op (.const (tmp ⟨2, by omega⟩) 1)) <|
  .seq (.op (.const (tmp ⟨3, by omega⟩) 3))
    (forRangeCode (tmp ⟨4, by omega⟩) (tmp ⟨0, by omega⟩) (tmp ⟨2, by omega⟩)
      (geMap (emitReh (geSrcS4 tmp (by omega)) (grRegSlice tmp 5 (1 + nReh) (by omega)))))

/-- `copySeed0PhysCode` never reads the CPU word width. -/
private theorem copySeed0Phys_not_readsWidth {r m nCopy cCopy : ℕ}
    {emitCopy : ∀ {r' : ℕ}, (Fin 5 → Fin r') → (Fin (0 + nCopy + 1) → Fin r') →
      AddressSpace.Code coreSig .exact r'} {tmp : Fin m → Fin r}
    (hCopy : Store.Realizes.Spec (k := 5) coreSig .exact copySeed0Store encode encode
      CopySeed0StorePre (fun _ _ => 0) nCopy cCopy emitCopy)
    (htmp : Function.Injective tmp) (hC : 6 + nCopy ≤ m) :
    ¬(copySeed0PhysCode emitCopy tmp hC).ReadsWidth := by
  have h05 : 0 + 5 ≤ m := by omega
  have h5C : 5 + (0 + nCopy + 1) ≤ m := by omega
  dsimp only [copySeed0PhysCode, geMap]
  simp only [readsWidth_seq, readsWidth_mapPort, not_or]
  exact ⟨emitCfgWords_not_readsWidth _ _ _,
    (hCopy (grRegSlice tmp 0 5 h05) (grRegSlice tmp 5 (0 + nCopy + 1) h5C) (slice_inj htmp h5C)
      (fun i j => grNe_regSlice htmp h5C (show 0 + i.val < 5 by omega) j)).1⟩

/-- `resampleForestCode` never reads the CPU word width. -/
private theorem resampleForest_not_readsWidth {r m nReh cReh : ℕ}
    {emitReh : RehLvl1Emit nReh} {tmp : Fin m → Fin r}
    (hReh : RehLvl1Spec nReh cReh emitReh)
    (htmp : Function.Injective tmp) (hR : 6 + nReh ≤ m) :
    ¬(resampleForestCode emitReh tmp hR).ReadsWidth := by
  have h5R : 5 + (1 + nReh) ≤ m := by omega
  dsimp only [resampleForestCode, geMap]
  simp only [readsWidth_seq, readsWidth_mapPort, readsWidth_op, not_or]
  exact ⟨emitCfgWords_not_readsWidth _ _ _, id, id, id,
    forRangeCode_not_readsWidth _ _ _ (mt (readsWidth_mapPort ..).mp
      (hReh (geSrcS4 tmp (by omega)) (grRegSlice tmp 5 (1 + nReh) h5R) (slice_inj htmp h5R)
        (ge_disj_s4 htmp (by omega) h5R)).1)⟩

section TailExec

variable {U V n R p_min q_min p_max q_max r m : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Extract the assembled post-rehash `TreeState` and storage-level map from `ResampleMem` at
`i = P.numNodes 1`. -/
private theorem ResampleMem.assemble {c : GlobalSampleCtx h} {insVal : ℕ}
    {d' : (canonicalSchedule h).PaddedDict} {s0' : (canonicalSchedule h).NodeSeed 0}
    {mem : ℕ → ℕ} (hd' : GlobalRehashDictMode c insVal d')
    (htop_good : (canonicalSchedule h).IsGoodNodeSeed 0 s0'
      (primSetZero (canonicalSchedule h) c.S'))
    (hM : ResampleMem c d' s0' ((canonicalSchedule h).numNodes 1) mem) :
    let P := canonicalSchedule h
    ∃ (st' : P.TreeState) (sl' : Fin P.paddedUniv → ℕ),
      st'.seeds = coreSeedsOf h c.w mem ∧ st'.sentCount = c.st.sentCount ∧
      TreeStoreRep h c.w c.scheme st' c.padCard (coreView h c.w 0 mem) ∧
      st'.WellFormedPadded c.scheme d' sl' ∧
      waitEntriesOf P st' = canonFullWait P st'.seeds c.S' := by
  intro P
  obtain ⟨cnts, vals, hpool, hemp, hroots⟩ := hM.forest
  let stOf (u : Fin (P.numNodes 1)) := (hroots u).choose
  let slOf (u : Fin (P.numNodes 1)) := (hroots u).choose_spec.choose
  have hsp (u : Fin (P.numNodes 1)) := (hroots u).choose_spec.choose_spec
  have hs (u : Fin (P.numNodes 1)) := (hsp u).1
  have hdone (u : Fin (P.numNodes 1)) := (hsp u).2 u.isLt
  have hcard0 : P.nLow 0 ≤ c.S'.card ∧ c.S'.card ≤ P.nHigh 0 := by
    obtain ⟨hlo, hhi⟩ := c.wf_pad.goodSeeds.1
    rcases c.trigger with ⟨_, _, hS', hS'hi⟩ | ⟨_, _, hS', hS'lo⟩
    · exact ⟨(hlo.trans (Finset.card_le_card (Finset.subset_insert _ _))).trans_eq
        (congrArg Finset.card hS'.symm), hS'hi⟩
    · exact ⟨hS'lo, (congrArg Finset.card hS').trans_le (Finset.card_erase_le.trans hhi)⟩
  obtain ⟨hsr, hsd⟩ := assembleRootState_storeRep (sc := c.st.sentCount) (padCard := c.padCard)
    (stOf := stOf) c.u_fit.le c.v_fit.le hM.meta_rep.ready.clmulRep hM.meta_rep.hdr_rep
    hM.meta_rep.tabs_rep hM.top_eq hpool hemp (fun u => (hs u).rep)
  exact ⟨assembleRootState s0' c.st.sentCount stOf, _, hsd, rfl, hsr,
    assembleRootState_wf (valOf := fun y => (d' y).getD ⟨0, P.val_pos⟩) (slOf := slOf)
      hd'.paddedDom_eq hcard0 hsd htop_good (fun u => (hs u).sl_bounds)
      (fun u => (hs u).node_sem)
      (fun y vy hdy => show (d' y).getD ⟨0, P.val_pos⟩ = vy by rw [hdy, Option.getD_some])
      hdone,
    assembleRootState_wait_eq hsd hdone⟩

private theorem ge_s4_loop {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {s0' : (canonicalSchedule h).NodeSeed 0} {nReh cReh : ℕ} {emitReh : RehLvl1Emit nReh}
    {tmp : Fin m → Fin r} {x₀ z₀ : GeData r}
    (hReh : RehLvl1Spec nReh cReh emitReh) (htmp : Function.Injective tmp) (hR : 6 + nReh ≤ m)
    (hx₀ : PhysRehashReady h c.w x₀) (hf₀ : PhysRehashFrame h c.w tmp x₀ z₀)
    (htop_good : (canonicalSchedule h).IsGoodNodeSeed 0 s0'
      (primSetZero (canonicalSchedule h) c.S'))
    (hM₀ : ResampleMem c d' s0' 0 (z₀.addressSpaces .core).mem)
    (hr0 : z₀.regs (tmp ⟨0, by omega⟩) = (canonicalSchedule h).numNodes 1)
    (hr1 : z₀.regs (tmp ⟨1, by omega⟩) = 0)
    (hr2 : z₀.regs (tmp ⟨2, by omega⟩) = 1)
    (hr3 : z₀.regs (tmp ⟨3, by omega⟩) = 3) :
    let P := canonicalSchedule h
    let bR := cReh * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2
    ∃ μ : PMF (GeData r),
      CodeExecDist c.w
        (forRangeCode (tmp ⟨4, by omega⟩) (tmp ⟨0, by omega⟩) (tmp ⟨2, by omega⟩)
          (geMap (emitReh (geSrcS4 tmp (by omega)) (grRegSlice tmp 5 (1 + nReh) (by omega)))))
        z₀ (fun q => (x₀.addressSpaces q).frontier) ((3 + P.numNodes 1 * (bR + 3) : ℕ) : ℝ≥0∞) μ ∧
      μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
        foldStepPMF (resampleRootKern (canonicalSchedule_concentrationReady h) c.S') 0
          (P.numNodes 1) (replaceSeedRow c.st.seeds 0 (fun _ => s0')) ∧
      ∀ z ∈ μ.support, PhysRehashFrame h c.w tmp x₀ z ∧
        ResampleMem c d' s0' (P.numNodes 1) (z.addressSpaces .core).mem := by
  intro P bR
  let hcr := canonicalSchedule_concentrationReady h
  have hN_fit : Fits c.w (P.numNodes 1) := hr0.symm.trans_lt (hf₀.bounded.1 (tmp ⟨0, by omega⟩))
  let I (i : ℕ) (w : GeData r) : Prop :=
    PhysRehashFrame h c.w tmp x₀ w ∧
    w.regs (tmp ⟨0, by omega⟩) = P.numNodes 1 ∧ w.regs (tmp ⟨1, by omega⟩) = 0 ∧
    w.regs (tmp ⟨2, by omega⟩) = 1 ∧ w.regs (tmp ⟨3, by omega⟩) = 3 ∧
    w.regs (tmp ⟨4, by omega⟩) = i ∧ ResampleMem c d' s0' i (w.addressSpaces .core).mem
  obtain ⟨μ, hex, hlaw, hsup⟩ := CodeExecDist.forRange_law (b := bR) (tmp ⟨4, by omega⟩)
    (tmp ⟨0, by omega⟩) (tmp ⟨2, by omega⟩) (I := I) (fun s => coreSeedsOf h c.w (s .core).mem)
    (body := geMap (emitReh (geSrcS4 tmp (by omega)) (grRegSlice tmp 5 (1 + nReh) (by omega))))
    (resampleRootKern hcr c.S') hN_fit (fun q => (hf₀.frontier_eq q).le)
    ⟨hf₀.setReg ⟨4, by omega⟩ (fits_zero _),
      (grSet_regs_ne htmp (show 0 ≠ 4 by decide)).trans hr0,
      (grSet_regs_ne htmp (show 1 ≠ 4 by decide)).trans hr1,
      (grSet_regs_ne htmp (show 2 ≠ 4 by decide)).trans hr2,
      (grSet_regs_ne htmp (show 3 ≠ 4 by decide)).trans hr3,
      by rw [AddressSpace.Data.set_regs, Function.update_self], hM₀⟩
    (fun _ _ _ ⟨_, h0, _, _, _, h4, _⟩ => ⟨h4, h0⟩)
    (fun i hi w ⟨hfw, h0, h1, h2, h3, h4, hMw⟩ => by
      let u₁ : Fin (P.numNodes 1) := ⟨i, hi⟩
      have hw_rdy := hfw.toReady hx₀
      obtain ⟨cnts, vals, hpool, hemp, hroots⟩ := hMw.forest
      obtain ⟨st_u, sl_u, ⟨hca, hsub, hsl, hsem⟩, _⟩ := hroots u₁
      have hload := card_activeAt_one_bounds_of_good (Eq.mpr
        (congrArg (P.IsGoodNodeSeed 0 · (primSetZero P c.S')) hMw.top_eq) htop_good) u₁
      have ctx : RehashLvl1Ctx h c.w 0 c.scheme st_u cnts vals
          (coreSeedsOf h c.w (w.addressSpaces .core).mem) u₁ c.S' c.S' sl_u
          (fun y => (d' y).getD ⟨0, P.val_pos⟩) (fun y => (d' y).getD ⟨0, P.val_pos⟩)
          ⟨1, 3, 0, 0, 0, i, 0⟩ (w.addressSpaces .core).mem :=
        ⟨c.u_fit, c.v_fit, rfl, hMw.meta_rep.ready, hMw.meta_rep.mm_rep, hMw.meta_rep.choose_rep,
          hsub, hpool, hsem, hsl, hca, ⟨(Nat.sub_le _ _).trans hload.1, hload.2⟩,
          fun h13 => absurd h13 (show (3 : ℕ) ≠ 1 by decide),
          Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
      obtain ⟨μc, hexc, hlawc, hsupc⟩ := (hReh (geSrcS4 tmp (by omega))
        (grRegSlice tmp 5 (1 + nReh) (by omega)) (slice_inj htmp (by omega))
        (ge_disj_s4 htmp (by omega) (by omega))).2 (physToCore w) hw_rdy.toCore
        (grEncPrePassArgs_eq (a := ⟨1, 3, 0, 0, 0, i, 0⟩) h2 h3 h1 h1 h1 h4 h1) ctx
      obtain ⟨μ₁, hex₁, hlaw₁, hsup₁⟩ := liftCoreDist (coreSeedsOf h c.w) hw_rdy hexc
        (P := fun _ mem => ResampleMem c d' s0' (i + 1) mem) fun zc hzc =>
          match hsupc zc hzc with
          | ⟨hcf, _, hp⟩ => ⟨hcf, ResampleMem.of_rehash hMw.meta_rep hMw.top_eq hemp hroots hp⟩
      refine ⟨μ₁, hex₁.mono_peak (fun q => (hfw.frontier_eq q).le), ?_, fun y hy => ?_⟩
      · rw [hlaw₁, hlawc hload.1]
        dsimp only [resampleRootKern]
        rw [dite_eq_left hi]
      · obtain ⟨hpf, _, hMy⟩ := hsup₁ y hy
        have hk {b : Fin m} (hb : b.val < 5) : y.regs (tmp b) = w.regs (tmp b) :=
          hpf.regs_eq (tmp b) fun j => (grNe_regSlice htmp (by omega) hb j).symm
        exact ⟨(hk (show 4 < 5 by decide)).trans h4, (hk (show 2 < 5 by decide)).trans h2,
          (hfw.trans hpf fun _ => ⟨_, rfl⟩).setReg ⟨4, by omega⟩ (Nat.lt_of_le_of_lt hi hN_fit),
          (grSet_regs_ne htmp (show 0 ≠ 4 by decide)).trans ((hk (show 0 < 5 by decide)).trans h0),
          (grSet_regs_ne htmp (show 1 ≠ 4 by decide)).trans ((hk (show 1 < 5 by decide)).trans h1),
          (grSet_regs_ne htmp (show 2 ≠ 4 by decide)).trans ((hk (show 2 < 5 by decide)).trans h2),
          (grSet_regs_ne htmp (show 3 ≠ 4 by decide)).trans ((hk (show 3 < 5 by decide)).trans h3),
          by rw [AddressSpace.Data.set_regs, Function.update_self], hMy⟩)
  refine ⟨μ, hex, hlaw.trans (foldRootSubtrees_congr_seed_zero hcr c.S'
      (hM₀.top_eq.trans (replaceSeedRow_seed_self _ (Nat.zero_le _) (fun _ => s0') _).symm)
      (resampleRootKern hcr c.S') (resampleRootKern_apply hcr c.S')),
    fun z hz => match hsup z hz with | ⟨hf, _, _, _, _, _, hM⟩ => ⟨hf, hM⟩⟩

/-- Execute `copySeed0PhysCode` on `physSig`, installing the alternate level-`0` seed into
`CoreRegion.seeds` and updating `GlobalCoreMeta`. -/
private theorem copySeed0Phys_exec {c : GlobalSampleCtx h} {nCopy cCopy : ℕ}
    {emitCopy : ∀ {r' : ℕ}, (Fin 5 → Fin r') → (Fin (0 + nCopy + 1) → Fin r') →
      AddressSpace.Code coreSig .exact r'}
    {tmp : Fin m → Fin r} {x₀ y₂ : AddressSpace.Data PhysPort r}
    (hCopy : Store.Realizes.Spec (k := 5) coreSig .exact copySeed0Store encode encode
      CopySeed0StorePre (fun _ _ => 0) nCopy cCopy emitCopy)
    (htmp : Function.Injective tmp) (hC : 6 + nCopy ≤ m)
    (hx₀ : PhysRehashReady h c.w x₀) (hf₂ : PhysRehashFrame h c.w tmp x₀ y₂)
    (hmeta : GlobalCoreMeta c (coreSeedsOf h c.w (y₂.addressSpaces .core).mem)
      (y₂.addressSpaces .core).mem) :
    let P := canonicalSchedule h
    let pk : PhysPort → ℕ := fun q => (x₀.addressSpaces q).frontier
    ∃ z₂ : AddressSpace.Data PhysPort r,
      CodeExecDist c.w (copySeed0PhysCode emitCopy tmp hC) y₂ pk
        ((10 + cCopy * (48 + 6 * P.nodeHashSeedBits 0 + 1) : ℕ) : ℝ≥0∞) (PMF.pure z₂) ∧
      PhysRehashFrame h c.w tmp x₀ z₂ ∧
      ModifiesStore (topSeedFp P)
        (coreView h c.w 0 (y₂.addressSpaces .core).mem)
        (coreView h c.w 0 (z₂.addressSpaces .core).mem) ∧
      GlobalCoreMeta c
        (replaceSeedRow (coreSeedsOf h c.w (y₂.addressSpaces .core).mem) 0
          (fun _ => altTopSeedOf h c.w (y₂.addressSpaces .core).mem))
        (z₂.addressSpaces .core).mem := by
  intro P pk
  have h05 : 0 + 5 ≤ m := by omega
  have h5C : 5 + (0 + nCopy + 1) ≤ m := by omega
  obtain ⟨z₁, hc1, h1, has1, hout1⟩ := emitCfgWordsPhys_exec geCopySlots
    (grRegSlice tmp 0 5 h05) (hf₂.toReady hx₀) c.u_fit.le c.v_fit.le
    (slice_inj htmp h05) (by decide)
  have hf_z1 := hf₂.trans h1 fun _ => ⟨_, rfl⟩
  have hz₁ := hf_z1.toReady hx₀
  have hmeta1 : GlobalCoreMeta c (coreSeedsOf h c.w (y₂.addressSpaces .core).mem)
      (z₁.addressSpaces .core).mem := by rwa [has1]
  obtain ⟨hcp_p, hcp_s⟩ := copySeed0_storeTriple (s := (physToCore z₁).addressSpaces)
    hz₁.core_width hz₁.toCore.space_le hz₁.core_wf hmeta1
  let ca : CopySeed0Args := ⟨c.w, (canonicalTreeLayout h c.w 0).mm.streamBase,
    descBaseOffOf P, descFieldBits P, altSeedRegionOffOf P⟩
  have hin_c : z₁.regs ∘ grRegSlice tmp 0 5 h05 = encode ca :=
    funext fun i => match i with
      | ⟨0, _⟩ => (hout1 0).trans (encCopySeed0Args_coord_0 ca).symm
      | ⟨1, _⟩ => (hout1 1).trans (encCopySeed0Args_coord_1 ca).symm
      | ⟨2, _⟩ => (hout1 2).trans (encCopySeed0Args_coord_2 ca).symm
      | ⟨3, _⟩ => (hout1 3).trans (encCopySeed0Args_coord_3 ca).symm
      | ⟨4, _⟩ => (hout1 4).trans (encCopySeed0Args_coord_4 ca).symm
  obtain ⟨_, z₂, hc2, h2, _, _, hcm, hmeta2⟩ := runCoreStorePhys
    (src := grRegSlice tmp 0 5 h05) (tmp := grRegSlice tmp 5 (0 + nCopy + 1) h5C)
    (Q := fun (_ : Unit) mem =>
      ModifiesStore (topSeedFp P)
        (coreView h c.w 0 (z₁.addressSpaces .core).mem) (coreView h c.w 0 mem) ∧
      GlobalCoreMeta c
        (replaceSeedRow (coreSeedsOf h c.w (y₂.addressSpaces .core).mem) 0
          (fun _ => altTopSeedOf h c.w (z₁.addressSpaces .core).mem)) mem)
    hCopy (slice_inj htmp h5C)
    (fun i j => grNe_regSlice htmp h5C (show 0 + i.val < 5 by omega) j)
    hz₁ hin_c hcp_p hcp_s
  rw [has1] at hcm hmeta2
  exact ⟨z₂, CodeExecDist.seq_pure_nat
      (CodeExecDist.of_codeExecPeak_eq hc1 fun q => (hf₂.frontier_eq q).le)
      (CodeExecDist.of_codeExecPeak_eq hc2 fun q => (hf_z1.frontier_eq q).le),
    hf_z1.trans h2 fun _ => ⟨_, rfl⟩, hcm, hmeta2⟩

/-- Execute `resampleForestCode` on `physSig` from `ResampleMem` at `i = 0`, resampling all
`P.numNodes 1` level-`1` root subtrees and matching the `resampleRootKern` fold from
`replaceSeedRow c.st.seeds 0 (fun _ => s0')`. -/
private theorem resampleForest_exec {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {s0' : (canonicalSchedule h).NodeSeed 0} {nReh cReh : ℕ} {emitReh : RehLvl1Emit nReh}
    {tmp : Fin m → Fin r} {x₀ z₂ : AddressSpace.Data PhysPort r}
    (hReh : RehLvl1Spec nReh cReh emitReh) (htmp : Function.Injective tmp) (hR : 6 + nReh ≤ m)
    (hx₀ : PhysRehashReady h c.w x₀) (hf_z2 : PhysRehashFrame h c.w tmp x₀ z₂)
    (htop_good : (canonicalSchedule h).IsGoodNodeSeed 0 s0'
      (primSetZero (canonicalSchedule h) c.S'))
    (hM_in : ResampleMem c d' s0' 0 (z₂.addressSpaces .core).mem) :
    let P := canonicalSchedule h
    let bR := cReh * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist c.w (resampleForestCode emitReh tmp hR) z₂
        (fun q => (x₀.addressSpaces q).frontier)
        ((2 + (1 + (1 + (1 + (3 + P.numNodes 1 * (bR + 3))))) : ℕ) : ℝ≥0∞) μ ∧
      μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
        foldStepPMF (resampleRootKern (canonicalSchedule_concentrationReady h) c.S') 0
          (P.numNodes 1) (replaceSeedRow c.st.seeds 0 (fun _ => s0')) ∧
      ∀ z ∈ μ.support, PhysRehashFrame h c.w tmp x₀ z ∧
        ResampleMem c d' s0' (P.numNodes 1) (z.addressSpaces .core).mem := by
  intro P bR
  obtain ⟨z₃, hc3, h3, has3, hout3⟩ := emitCfgWordsPhys_exec (fun _ : Fin 1 => 5)
    (grRegSlice tmp 0 1 (by omega)) (hf_z2.toReady hx₀) c.u_fit.le c.v_fit.le
    (slice_inj htmp (by omega)) (by decide)
  have hf_z3 := hf_z2.trans h3 fun _ => ⟨_, rfl⟩
  have hf1 : Fits c.w 1 := grFits_le_three c (by decide)
  have hf3 : Fits c.w 3 := grFits_le_three c (by decide)
  let z₆ := ((z₃.set (tmp ⟨1, by omega⟩) 0).set (tmp ⟨2, by omega⟩) 1).set (tmp ⟨3, by omega⟩) 3
  have hM0 : ResampleMem c d' s0' 0 (z₆.addressSpaces .core).mem := by
    change ResampleMem c d' s0' 0 (z₃.addressSpaces .core).mem
    rwa [has3]
  obtain ⟨μ, hloop, hlaw, hsup⟩ := ge_s4_loop hReh htmp hR hx₀
    (((hf_z3.setReg ⟨1, by omega⟩ (fits_zero _)).setReg ⟨2, by omega⟩ hf1).setReg
      ⟨3, by omega⟩ hf3) htop_good hM0
    ((grSet_regs_ne htmp (show 0 ≠ 3 by decide)).trans
      ((grSet_regs_ne htmp (show 0 ≠ 2 by decide)).trans
        ((grSet_regs_ne htmp (show 0 ≠ 1 by decide)).trans (hout3 0))))
    ((grSet_regs_ne htmp (show 1 ≠ 3 by decide)).trans
      ((grSet_regs_ne htmp (show 1 ≠ 2 by decide)).trans
        (by rw [AddressSpace.Data.set_regs, Function.update_self])))
    ((grSet_regs_ne htmp (show 2 ≠ 3 by decide)).trans
      (by rw [AddressSpace.Data.set_regs, Function.update_self]))
    (by rw [AddressSpace.Data.set_regs, Function.update_self])
  have hpk3 : ∀ q, (z₃.addressSpaces q).frontier ≤ (x₀.addressSpaces q).frontier :=
    fun q => (hf_z3.frontier_eq q).le
  exact ⟨μ, CodeExecDist.seq_pure_nat
    (CodeExecDist.of_codeExecPeak_eq hc3 fun q => (hf_z2.frontier_eq q).le) <|
    CodeExecDist.seq_pure_nat (CodeExecDist.const_nat (tmp ⟨1, by omega⟩) (fits_zero _) hpk3) <|
    CodeExecDist.seq_pure_nat (CodeExecDist.const_nat (tmp ⟨2, by omega⟩) hf1 hpk3) <|
    CodeExecDist.seq_pure_nat (CodeExecDist.const_nat (tmp ⟨3, by omega⟩) hf3 hpk3) hloop,
    hlaw, hsup⟩

/-- Stage 4 tail expected-step bound and combined four-stage `n ^ 2` bound for
`exists_globalRehash_phys`. -/
private theorem resample_cost_bounds (cCopy cReh : ℕ)
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let Mq := maxLevelStepCost q_min p_max + 1
    let bR := cReh * Mq * P.nFloor 1 ^ 2
    (10 + cCopy * (48 + 6 * P.nodeHashSeedBits 0 + 1)) + (2 + (1 + (1 + (1 +
      (3 + P.numNodes 1 * (bR + 3)))))) ≤ (55 * cCopy + cReh + 21) * Mq * n ^ 2 ∧
    ∀ cS cM : ℕ, cS * (n * n) + (cM * Mq * n ^ 2 + (55 * cCopy + cReh + 21) * Mq * n ^ 2) ≤
      (cS + cM + 55 * cCopy + cReh + 21) * Mq * n ^ 2 := by
  intro P Mq bR
  have hsBits : P.nodeHashSeedBits 0 ≤ n := topSeedBits_le_cap h
  have hNnf : P.numNodes 1 * P.nFloor 1 ≤ n :=
    (P.numNodes_mul_nFloor_le_cap (Nat.one_le_of_lt P.two_le_depth)).trans_eq
      (canonicalSchedule_cap h)
  have hNnf2 : P.numNodes 1 * P.nFloor 1 ^ 2 ≤ n ^ 2 := by
    rw [sq (P.nFloor 1), ← Nat.mul_assoc, sq n]
    exact Nat.mul_le_mul hNnf ((Nat.le_mul_of_pos_left _ (P.numNodes_pos 1)).trans hNnf)
  have h1n : 1 ≤ n := Nat.one_le_of_lt h.two_le_n
  have hn_sq : n ≤ n ^ 2 := (Nat.le_mul_self n).trans_eq (sq n).symm
  have hN1 : P.numNodes 1 ≤ n := canonical_numNodes_le_n h (Nat.one_le_of_lt P.two_le_depth)
  have hMq : n ^ 2 ≤ Mq * n ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcp : cCopy * (48 + 6 * P.nodeHashSeedBits 0 + 1) ≤ 55 * cCopy * (Mq * n ^ 2) :=
    (Nat.mul_le_mul_left cCopy (show 48 + 6 * P.nodeHashSeedBits 0 + 1 ≤ 55 * n ^ 2 by omega)).trans
      ((by ring : cCopy * (55 * n ^ 2) = 55 * cCopy * n ^ 2).le.trans
        (Nat.mul_le_mul_left _ hMq))
  have hrh : P.numNodes 1 * bR ≤ cReh * (Mq * n ^ 2) :=
    (show P.numNodes 1 * bR = cReh * (Mq * (P.numNodes 1 * P.nFloor 1 ^ 2)) by
      dsimp only [bR, Mq]
      ring).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hNnf2))
  have hrhs : (55 * cCopy + cReh + 21) * Mq * n ^ 2 =
      55 * cCopy * (Mq * n ^ 2) + cReh * (Mq * n ^ 2) + 21 * (Mq * n ^ 2) := by ring
  refine ⟨by
      rw [Nat.mul_add (P.numNodes 1) bR 3, hrhs]
      omega,
    fun cS cM => ?_⟩
  have hS_le : cS * (n * n) ≤ cS * Mq * n ^ 2 := by
    rw [← sq n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left cS hMq
  have hBeq : (cS + cM + 55 * cCopy + cReh + 21) * Mq * n ^ 2 =
      cS * Mq * n ^ 2 + (cM * Mq * n ^ 2 + (55 * cCopy + cReh + 21) * Mq * n ^ 2) := by ring
  omega

/-- Combine the Stage 1 `queryGoodOrArb` law on `altTopSeedOf` with the `resampleRootKern` fold
to recover the exact `initIdealTrunc` seed distribution. -/
private theorem resample_compose_init_law {c : GlobalSampleCtx h}
    {μ₁ : PMF (AddressSpace.Data PhysPort r)}
    (halt : μ₁.map (fun z => altTopSeedOf h c.w (z.addressSpaces .core).mem) =
      Cslib.OracleComp.evalWith
        ((canonicalSchedule h).goodSeedLaw (canonicalSchedule_concentrationReady h))
        ((canonicalSchedule h).queryGoodOrArb 0 (Nat.zero_le _)
          (primSetZero (canonicalSchedule h) c.S'))) :
    let P := canonicalSchedule h
    let hcr := canonicalSchedule_concentrationReady h
    μ₁.bind (fun y₁ => foldStepPMF (resampleRootKern hcr c.S') 0 (P.numNodes 1)
        (replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w (y₁.addressSpaces .core).mem))) =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl c.S' >>= fun ts => pure ts.toFull) :=
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let altObs (z : GeData r) := altTopSeedOf h c.w (z.addressSpaces .core).mem
  let rep (g0 : P.NodeSeed 0) := replaceSeedRow c.st.seeds 0 (fun _ => g0)
  let fk := foldStepPMF (resampleRootKern hcr c.S') 0 (P.numNodes 1)
  (PMF.bind_map μ₁ (rep ∘ altObs) fk).symm.trans
    (foldRootSubtrees_eq_initIdealTrunc hcr c.S' c.st.seeds
      ((PMF.map_comp altObs μ₁ rep).symm.trans (congrArg (PMF.map rep) halt))
      (resampleRootKern hcr c.S') (resampleRootKern_apply hcr c.S'))

end TailExec

/-! ## Section 5: Full Global-Rehash Composition and Potential Bound -/

private def geSrcSamp {r : ℕ} (src : Fin 4 → Fin r) : Fin 3 → Fin r
  | ⟨0, _⟩ => src 0 | ⟨1, _⟩ => src 1 | ⟨2, _⟩ => src 2

section Compose

variable {U V n R p_min q_min p_max q_max r m : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem ge_tail_step {c : GlobalSampleCtx h} {insVal mMig nCopy cCopy nReh cReh : ℕ}
    {d' : (canonicalSchedule h).PaddedDict} {sub : Fin mMig → Fin r}
    {emitCopy : ∀ {r' : ℕ}, (Fin 5 → Fin r') → (Fin (0 + nCopy + 1) → Fin r') →
      AddressSpace.Code coreSig .exact r'}
    {emitReh : RehLvl1Emit nReh} {tmp : Fin m → Fin r} {x₀ y₁ y₂ : GeData r}
    (hCopy : Store.Realizes.Spec (k := 5) coreSig .exact copySeed0Store encode encode
      CopySeed0StorePre (fun _ _ => 0) nCopy cCopy emitCopy)
    (hReh : RehLvl1Spec nReh cReh emitReh)
    (htmp : Function.Injective tmp) (hC : 6 + nCopy ≤ m) (hR : 6 + nReh ≤ m)
    (hd' : GlobalRehashDictMode c insVal d') (hx₀ : PhysRehashReady h c.w x₀)
    (hf₂ : PhysRehashFrame h c.w tmp x₀ y₂)
    (htop_good : (canonicalSchedule h).IsGoodNodeSeed 0
      (altTopSeedOf h c.w (y₁.addressSpaces .core).mem) (primSetZero (canonicalSchedule h) c.S'))
    (hmp : MigratePost c d' sub y₁ y₂) :
    let P := canonicalSchedule h
    let s0' := altTopSeedOf h c.w (y₁.addressSpaces .core).mem
    ∃ μ : PMF (GeData r),
      CodeExecDist c.w
        (.seq (copySeed0PhysCode emitCopy tmp hC) (resampleForestCode emitReh tmp hR)) y₂
        (fun q => (x₀.addressSpaces q).frontier)
        (((55 * cCopy + cReh + 21) * (maxLevelStepCost q_min p_max + 1) * n ^ 2 : ℕ) : ℝ≥0∞) μ ∧
      μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
        foldStepPMF (resampleRootKern (canonicalSchedule_concentrationReady h) c.S') 0
          (P.numNodes 1) (replaceSeedRow c.st.seeds 0 (fun _ => s0')) ∧
      ∀ z ∈ μ.support, GlobalRehashPost c d' tmp x₀ z := by
  obtain ⟨z₂, hcp, hf_z2, hcm, hmeta2⟩ :=
    copySeed0Phys_exec hCopy htmp hC hx₀ hf₂ hmp.meta_rep
  obtain ⟨μ, hrs, hlaw, hsup⟩ := resampleForest_exec hReh htmp hR hx₀ hf_z2 htop_good
    (ResampleMem.init hmp hcm hmeta2)
  exact ⟨μ, (CodeExecDist.seq_pure_nat hcp hrs).mono
      (Nat.cast_le.mpr (resample_cost_bounds cCopy cReh h).1),
    hlaw, fun z hz => ⟨(hsup z hz).1, (hsup z hz).2.assemble hd' htop_good⟩⟩

private theorem ge_enc_samp {regs : Fin r → ℕ} {src : Fin 4 → Fin r}
    {op tag idx insVal : ℕ}
    (hin : regs ∘ src = encode (⟨op, tag, idx, insVal⟩ : GlobalRehashArgs)) :
    regs ∘ geSrcSamp src = encode (⟨op, tag, idx⟩ : GlobalSampleArgs) :=
  let ga : GlobalRehashArgs := ⟨op, tag, idx, insVal⟩
  let sa : GlobalSampleArgs := ⟨op, tag, idx⟩
  funext fun i => match i with
    | ⟨0, _⟩ => (congrFun hin 0).trans
        ((encGlobalRehashArgs_coord_0 ga).trans (encGlobalSampleArgs_coord_0 sa).symm)
    | ⟨1, _⟩ => (congrFun hin 1).trans
        ((encGlobalRehashArgs_coord_1 ga).trans (encGlobalSampleArgs_coord_1 sa).symm)
    | ⟨2, _⟩ => (congrFun hin 2).trans
        ((encGlobalRehashArgs_coord_2 ga).trans (encGlobalSampleArgs_coord_2 sa).symm)

private theorem ge_sample_lift {c : GlobalSampleCtx h} {nS : ℕ}
    {code : AddressSpace.Code coreSig .exact r} {sub : Fin nS → Fin r}
    {x : GeData r} {T : ℝ≥0∞} {μc : PMF (AddressSpace.Data CorePort r)}
    (hx : PhysRehashReady h c.w x)
    (hex : CodeExecDist c.w code (physToCore x)
      (fun t => ((physToCore x).addressSpaces t).frontier) T μc)
    (hsup : ∀ z ∈ μc.support,
      let zc := z.addressSpaces .core
      z.Bounded c.w ∧ z.addressSpaces .cfg = (physToCore x).addressSpaces .cfg ∧
      zc.width = c.w ∧ zc.frontier = ((physToCore x).addressSpaces .core).frontier ∧
      (∀ i, (∀ j, sub j ≠ i) → z.regs i = (physToCore x).regs i) ∧
      GlobalSampleMemPost c (x.addressSpaces .core).mem zc.mem) :
    ∃ μ₁ : PMF (GeData r),
      CodeExecDist c.w (geMap code) x (fun q => (x.addressSpaces q).frontier) T μ₁ ∧
      μ₁.map (fun z => altTopSeedOf h c.w (z.addressSpaces .core).mem) =
        μc.map (fun zc => altTopSeedOf h c.w (zc.addressSpaces .core).mem) ∧
      ∀ y₁ ∈ μ₁.support, PhysRehashFrame h c.w sub x y₁ ∧
        (∀ q : PhysPort, q ≠ .core → y₁.addressSpaces q = x.addressSpaces q) ∧
        GlobalSampleMemPost c (x.addressSpaces .core).mem (y₁.addressSpaces .core).mem :=
  let htw : totalSpaceWords h c.w ≤ coreWords h c.w :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  liftCoreDist (altTopSeedOf h c.w) hx hex
    (P := fun _ mem => GlobalSampleMemPost c (x.addressSpaces .core).mem mem) fun zc hzc =>
      match hsup zc hzc with
      | ⟨hbd, hcfg, hwd, hfr, hrg, hsp⟩ =>
        ⟨⟨hbd, hcfg, hwd, hfr, hrg, fun idx hi => hsp.tail_eq idx (htw.trans hi)⟩, hsp⟩

private theorem ge_pot_bound {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {tmp : Fin m → Fin r} {x : GeData r} {μ : PMF (GeData r)} (B K : ℕ)
    (hsup : ∀ z ∈ μ.support, GlobalRehashPost c d' tmp x z) :
    let fe := (canonicalTreeLayout h c.w 0).fe
    (B : ℝ≥0∞) + ∑' z, μ z * ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((K * rootForestPot fe (x.addressSpaces .core).mem + B + K * (10100 * n) : ℕ) : ℝ≥0∞) := by
  intro fe
  have hts : ∑' z, μ z * ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((K * (10100 * n) : ℕ) : ℝ≥0∞) :=
    tsum_mul_le_of_support μ fun z hz => by
      obtain ⟨st', _, _, _, hsr', _, _⟩ := (hsup z hz).state
      obtain ⟨_, hcore, _⟩ := ((treeMemRep_iff_treeStoreRep h c.u_fit.le
        (le_refl (0 + totalSpaceWords h c.w)) c.scheme st'
        (z.addressSpaces .core).mem).mpr hsr').rootRep
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left K (rootForestPot_le hcore))
  refine (add_le_add le_rfl hts).trans ?_
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end Compose

/-- Parameter-free, width-free (`¬ReadsWidth`) seven-port `physSig` emitter for full global rehash
(sampling, gradual migration, bitwise level-`0` seed install, and full-forest level-`1`
resampling). Realizes the exact `initIdealTrunc` seed law (and `stepIdealTrunc` whenever the old
level-`0` seed is bad on `primSetZero P c.S'`), preserves `.cfg`, `.rootPref`, `.bridgeSeed`, and
`.rKeys` verbatim, cell widths and frontiers of all seven `PhysPort`s (including `.core`,
`.overflowCnt`, and `.overflowSlots`), and the `[coreWords h c.w, ∞)` core tail in
`GlobalRehashPost`, and runs in at most `cTot * (maxLevelStepCost q_min p_max + 1) * n ^ 2`
expected steps with a peak-frontier bound equal to the initial frontiers and a universal `∀ K : ℕ`
`rootForestPot` amortized expected-time bound. Source registers in `src` may alias. -/
theorem exists_globalRehash_phys :
    ∃ (nScr cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nScr → Fin r) →
        AddressSpace.Code physSig .exact r),
      ∀ {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict)
          (x : AddressSpace.Data PhysPort r),
          let P := canonicalSchedule h
          let hcr := canonicalSchedule_concentrationReady h
          let fe := (canonicalTreeLayout h c.w 0).fe
          let B : ℕ := cTot * (maxLevelStepCost q_min p_max + 1) * n ^ 2
          GlobalRehashDictMode c insVal d' →
          PhysRehashReady h c.w x →
          x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) →
          TreeStoreRep h c.w c.scheme c.st c.padCard
            (coreView h c.w 0 (x.addressSpaces .core).mem) →
          ∃ (μ : PMF (AddressSpace.Data PhysPort r)) (T : ℝ≥0∞),
            CodeExecDist c.w (emit src tmp) x (fun q => (x.addressSpaces q).frontier) T μ ∧
            μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                (P.initIdealTrunc (P.depth + 1) le_rfl c.S' >>= fun ts => pure ts.toFull) ∧
            (¬P.IsGoodNodeSeed 0 (c.st.seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
                (primSetZero P c.S') →
              μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
                Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
                  (P.stepIdealTrunc (P.depth + 1) le_rfl c.S'
                    (P.truncOfSeeds (P.depth + 1) c.st.seeds) >>= fun res =>
                      pure res.seeds.toFull)) ∧
            (∀ z ∈ μ.support, GlobalRehashPost c d' tmp x z) ∧
            T ≤ (B : ℝ≥0∞) ∧
            ∀ K : ℕ, T + ∑' z, μ z *
                ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
              ((K * rootForestPot fe (x.addressSpaces .core).mem + B +
                K * (10100 * n) : ℕ) : ℝ≥0∞) := by
  obtain ⟨nS, cS, eS, hS⟩ := exists_sampleGlobalSeeds_core
  obtain ⟨nM, cM, eM, hM⟩ := exists_migrateGlobal_phys
  obtain ⟨nC, cC, eC, hC⟩ := realizes_copySeed0Store
  obtain ⟨nR, cR, eR, hR⟩ := exists_rehLvl1
  let nScr := max nS (max nM (max (6 + nC) (6 + nR)))
  let cTot := cS + cM + 55 * cC + cR + 21
  refine ⟨nScr, cTot, fun src tmp =>
    .seq (geMap (eS (geSrcSamp src) (grRegSlice tmp 0 nS (by omega)))) <|
    .seq (eM src (grRegSlice tmp 0 nM (by omega)))
      (.seq (copySeed0PhysCode eC tmp (by omega)) (resampleForestCode eR tmp (by omega))),
    fun {r} src tmp htmp hdisj => ?_⟩
  obtain ⟨hnwS, hrunS⟩ := hS (geSrcSamp src) (grRegSlice tmp 0 nS (by omega))
    (slice_inj htmp (by omega)) (fun i _ => match i with
      | ⟨0, _⟩ => hdisj 0 _ | ⟨1, _⟩ => hdisj 1 _ | ⟨2, _⟩ => hdisj 2 _)
  obtain ⟨hnwM, hrunM⟩ := hM src (grRegSlice tmp 0 nM (by omega))
    (slice_inj htmp (by omega)) (fun i _ => hdisj i _)
  refine ⟨mt (readsWidth_seq ..).mp (not_or.mpr ⟨mt (readsWidth_mapPort ..).mp hnwS,
      mt (readsWidth_seq ..).mp (not_or.mpr ⟨hnwM,
        mt (readsWidth_seq ..).mp (not_or.mpr
          ⟨copySeed0Phys_not_readsWidth hC htmp (by omega),
            resampleForest_not_readsWidth hR htmp (by omega)⟩)⟩)⟩),
    fun {U V n R p_min q_min p_max q_max h} c insVal d' x hd' hx hin hsr => ?_⟩
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let Mq := maxLevelStepCost q_min p_max + 1
  have hmr := (treeMemRep_iff_treeStoreRep h c.u_fit.le (le_refl (0 + totalSpaceWords h c.w))
    c.scheme c.st (x.addressSpaces .core).mem).mpr hsr
  obtain ⟨μ1c, hex1c, hlaw1c, hsup1c⟩ := hrunS c (physToCore x) hx.toCore.bounded hx.cfg
    hx.core_width ((Nat.zero_add _).symm.trans_le hx.toCore.space_le) (ge_enc_samp hin) hmr
  obtain ⟨μ₁, hex₁, hlaw₁, hsup₁⟩ := ge_sample_lift hx hex1c hsup1c
  let obs (z : GeData r) := coreSeedsOf h c.w (z.addressSpaces .core).mem
  let foldOf (y₁ : GeData r) := foldStepPMF (resampleRootKern hcr c.S') 0 (P.numNodes 1)
    (replaceSeedRow c.st.seeds 0 (fun _ => altTopSeedOf h c.w (y₁.addressSpaces .core).mem))
  obtain ⟨μ, hex, hlaw, hsup⟩ := CodeExecDist.seq_const_exists_law (b₂ := cM * Mq * n ^ 2 +
      (55 * cC + cR + 21) * Mq * n ^ 2) obs foldOf
    (Q := GlobalRehashPost c d' tmp x) hex₁ fun y₁ hy₁ => by
      obtain ⟨hf1, _, hsp⟩ := hsup₁ y₁ hy₁
      have hf1' := (PhysRehashFrame.refl tmp hx.bounded).trans hf1 fun _ => ⟨_, rfl⟩
      have hsr1 := (treeMemRep_iff_treeStoreRep h c.u_fit.le
        (le_refl (0 + totalSpaceWords h c.w)) c.scheme c.st
        (y₁.addressSpaces .core).mem).mp hsp.tree_rep
      have hin1 : y₁.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) :=
        funext fun i => (hf1'.regs_eq (src i) fun j => (hdisj i j).symm).trans (congrFun hin i)
      obtain ⟨μ₂, hex₂, hsup₂⟩ := hrunM c insVal d' y₁ hd' (hf1'.toReady hx) hin1 hsr1
        hsp.top_good hsp.bridge_good
      obtain ⟨μ₃, hex₃, hlaw₃, hsup₃⟩ := CodeExecDist.seq_const_exists_law obs
        (fun _ => foldOf y₁)
        (Q := GlobalRehashPost c d' tmp x)
        (hex₂.mono_peak fun q => (hf1'.frontier_eq q).le) fun y₂ hy₂ =>
          ge_tail_step hC hR htmp (by omega) (by omega) hd' hx
            (hf1'.trans (hsup₂ y₂ hy₂).frame fun _ => ⟨_, rfl⟩) hsp.top_good (hsup₂ y₂ hy₂)
      exact ⟨μ₃, hex₃, hlaw₃.trans (PMF.bind_const μ₂ (foldOf y₁)), hsup₃⟩
  have hinit := hlaw.trans (resample_compose_init_law (hlaw₁.trans hlaw1c))
  exact ⟨μ, ((cTot * Mq * n ^ 2 : ℕ) : ℝ≥0∞),
    hex.mono (Nat.cast_le.mpr ((resample_cost_bounds cC cR h).2 cS cM)),
    hinit, fun hbad0 => hinit.trans
      (stepIdealTrunc_toFull_eq_initIdealTrunc_of_root_bad hcr c.S' c.st.seeds hbad0).symm,
    hsup, le_rfl, fun K => ge_pot_bound (cTot * Mq * n ^ 2) K hsup⟩

/-! ## Section 6: Closed and Conditional Witnesses -/

/-- Closed witness at the `depth = 2`, `U = 2 ^ w - 1`, `¬Fits w (U + n)`, `V = 1` boundary checking
`PhysRehashReady` on `decodePhysStore`, `foldRootSubtrees_congr_seed_zero`, and level-`0` coordinate
transport. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let n := 2 ^ L
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    ∃ (h : ValidRegime U 1 n (2 ^ (L - s)) 1 1 2 1) (mem : ℕ → ℕ),
      (canonicalSchedule h).depth = 2 ∧ ¬Fits w (U + n) ∧
      PhysRehashReady h w (⟨fun _ : Fin 4 => 0,
        decodePhysStore h w 0 (fullSpaceWords h w) mem⟩ : AddressSpace.Data PhysPort 4) ∧
      let P := canonicalSchedule h
      let hcr := canonicalSchedule_concentrationReady h
      let s₀ := coreSeedsOf h w (fun _ => 0)
      let s₁ := replaceSeedRow (coreSeedsOf h w (fun _ => 1)) 0
        (fun _ => s₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      let s₂ := replaceSeedRow s₀ 0
        (fun _ => (coreSeedsOf h w (fun _ => 1)).seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      foldStepPMF (resampleRootKern hcr ∅) 0 (P.numNodes 1) s₀ =
        foldStepPMF (resampleRootKern hcr ∅) 0 (P.numNodes 1) s₁ ∧
      ∀ (p : P.PrimId 1) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ P.depth),
        s₀.levelCoordEquiv j h1 hj (liftPrimOne s₀ ⟨0, P.numNodes_pos 1⟩ p) =
          s₂.levelCoordEquiv j h1 hj (liftPrimOne s₂ ⟨0, P.numNodes_pos 1⟩ p) := by
  intro s L n w U
  obtain ⟨h, hd2, hU, hnf⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  have hfs := (fits_fullSpaceWords (w := w) h hU.le Nat.one_le_two_pow).2
  have hpf (i : Fin 6) : Fits w (physPrefixLens h w i) :=
    (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs
  let st : AddressSpaceStore PhysPort := fun p =>
    AddressSpace.ofMem w (physPortWords h w p)
      (if p = .cfg then canonicalCfgWord h w else fun _ => 0)
  have hst_bd : AddressSpaceStore.Bounded st := fun p => ofMem_bounded fun a _ => by
    cases p with
    | cfg => exact canonicalCfgWord_fits h hU.le Nat.one_le_two_pow a
    | _ => exact fits_zero w
  obtain ⟨mem, _, _, _, _, hdec⟩ := exists_pack_decodePhysStore (base := 0) h
    (fun _ => 0) (fun _ => 0) st (fun _ => fits_zero w) hpf (fun _ => rfl) (fun _ => rfl) hst_bd
  rw [Nat.zero_add] at hdec
  let r0 := (coreSeedsOf h w (fun _ => 0)).seed 0 (Nat.zero_le _)
    ⟨0, (canonicalSchedule h).numNodes_pos 0⟩
  refine ⟨h, mem, hd2, hnf, ?_,
    foldRootSubtrees_congr_seed_zero (canonicalSchedule_concentrationReady h) ∅
      (replaceSeedRow_seed_self (coreSeedsOf h w (fun _ => 1)) (Nat.zero_le _) (fun _ => r0)
        ⟨0, (canonicalSchedule h).numNodes_pos 0⟩).symm
      (resampleRootKern _ ∅) (resampleRootKern_apply _ ∅),
    fun p j h1 hj => levelCoordEquiv_of_primCoordAt_one
      (fun _ hi hi1 v => (replaceSeedRow_seed_of_ne _ hi (by omega) _ v).symm)
      ((primCoordAt_one_liftPrimOne _ _ _ p).trans (primCoordAt_one_liftPrimOne _ _ _ p).symm)
      j h1 hj⟩
  rw [hdec]
  exact ⟨⟨fun _ => fits_zero w, hst_bd⟩, ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    rfl, le_rfl, hpf ⟨1, by decide⟩, rfl, le_rfl, hpf ⟨4, by decide⟩,
    rfl, le_rfl, hpf ⟨5, by decide⟩⟩

/-- Witness instantiating `exists_globalRehash_phys` directly and lowering its code to flat memory
via `compilePhysToFlat_not_readsWidth` and `compilePhysToFlat_execDist` (with a conditional
`GlobalRehashPost` and `3 * K * rootForestPot` clause, not a closed inhabitant of
`GlobalSampleCtx`/`TreeStoreRep`). -/
private example :
    ∃ (nScr cTot : ℕ) (code : AddressSpace.Code physSig .exact (4 + nScr)),
      let r_c := 4 + nScr
      let rg := CoreFlatRegs.mkContiguous r_c
      ¬(compilePhysToFlat exactAdditiveSimExact rg code).ReadsWidth ∧
      ∀ {U V n R p_min q_min p_max q_max base L K : ℕ}
        {h : ValidRegime U V n R p_min q_min p_max q_max}
        (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict)
        (x₀ : Cslib.WordRAM.Data (r_c + 2 * 6 + 2 + 1 + 2)),
        let dx := decodePhysData h c.w base L rg x₀
        let fe := (canonicalTreeLayout h c.w 0).fe
        let B := cTot * (maxLevelStepCost q_min p_max + 1) * n ^ 2
        x₀.Bounded c.w → x₀.regs (rg.rm rg.rBase0) = base →
        x₀.regs rg.rLen = L → x₀.regs rg.rW = c.w →
        HasPackHeaderAt base (physPrefixLens h c.w) (AddressSpace.ofMem c.w L x₀.mem) →
        GlobalRehashDictMode c insVal d' → PhysRehashReady h c.w dx →
        dx.regs ∘ Fin.castAdd nScr =
          encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) →
        TreeStoreRep h c.w c.scheme c.st c.padCard
          (coreView h c.w 0 (dx.addressSpaces .core).mem) →
        ∃ (μ : PMF (AddressSpace.Data PhysPort r_c)) (T : ℝ≥0∞)
          (ν : PMF (Cslib.WordRAM.Data (r_c + 2 * 6 + 2 + 1 + 2))),
          ExecCodeDistBounded c.w L (compilePhysToFlat exactAdditiveSimExact rg code) x₀ ν
            (26 + 3 * T) ∧
          RepInv ν μ (decodePhysData h c.w base L rg) (PhysFlatFrame h c.w base L rg x₀) ∧
          (∀ y ∈ μ.support, GlobalRehashPost c d' (Fin.natAdd 4) dx y) ∧
          (26 + 3 * T) + ∑' z, ν z *
              ((3 * K * rootForestPot fe (decodePhysStore h c.w base L z.mem .core).mem : ℕ) :
                ℝ≥0∞) ≤
            ((3 * K * rootForestPot fe (dx.addressSpaces .core).mem + 26 +
              3 * (B + K * (10100 * n)) : ℕ) : ℝ≥0∞) := by
  obtain ⟨nScr, cTot, emit, hE⟩ := exists_globalRehash_phys
  obtain ⟨hnw, hrun⟩ := hE (Fin.castAdd nScr) (Fin.natAdd 4) (Fin.natAdd_injective nScr 4)
    (fun i j he => absurd (congrArg Fin.val he) (show i.val ≠ 4 + j.val by omega))
  let rg := CoreFlatRegs.mkContiguous (4 + nScr)
  refine ⟨nScr, cTot, emit (Fin.castAdd nScr) (Fin.natAdd 4),
    compilePhysToFlat_not_readsWidth exactAdditiveSimExact rg hnw, ?_⟩
  intro U V n R p_min q_min p_max q_max base L K h c insVal d' x₀ dx fe B
    hx₀ hb0 hLen hW hhdr hd' hdx hin hsr
  obtain ⟨μ, T, hcode, _, _, hsup, _, hpot⟩ := hrun c insVal d' dx hd' hdx hin hsr
  obtain ⟨ν, hflat, hrep⟩ := compilePhysToFlat_execDist h exactAdditiveSimExact rg hx₀
    hb0 hLen hW hhdr hcode
  let Φ (q : GeData (4 + nScr)) : ℝ≥0∞ :=
    ((K * rootForestPot fe (q.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
  have hts : (∑' z, ν z *
        ((3 * K * rootForestPot fe (decodePhysStore h c.w base L z.mem .core).mem : ℕ) : ℝ≥0∞)) =
      3 * ∑' y, μ y * Φ y := by
    rw [← hrep.map_eq, tsum_map_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    dsimp only [Φ, decodePhysData]
    rw [Nat.mul_assoc 3, Nat.cast_mul 3, (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
      mul_left_comm (ν z) 3]
  refine ⟨μ, T, ν, hflat, hrep, hsup, ?_⟩
  rw [hts, add_assoc, ← mul_add]
  refine (add_le_add le_rfl (mul_le_mul_right (hpot K) 3)).trans_eq ?_
  rw [← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26), ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
    ← Nat.cast_mul 3, ← Nat.cast_add 26]
  exact congrArg (fun k : ℕ => (k : ℝ≥0∞)) (by
    dsimp only [B, fe]
    ring)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
