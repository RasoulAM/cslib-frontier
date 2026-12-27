/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-3 Subtree Metadata Initialization and Seed Mirroring

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5, with level-3 DFS seed mirroring supporting Section 5.6).
Provides the `TreeMemRep`-free, parameter-free (`¬ReadsWidth`) subtree initialization kernel
`pass3InitSubGenProg` (`30` words) under the weak bounds `U ≤ 2 ^ w` and `V ≤ 2 ^ w`:

* Zeroes leaf spillover headers and mirrors leaf primary hash seeds into `sub3` (when `3 ≤ depth`;
  no-op at `depth = 2`).
* Clears single-copy inner SWAR metadata (`max 2 ℓ₀ ≤ j < depth`, with no separate metadata
  mirroring because level-`3+` inner metadata lives directly inside `sub3`) and mirrors inner
  primary hash seeds into `sub3` for `3 ≤ j < depth`.
* Omits `LeafSpillParams` from `Pass3InitSubArgs` (passing a zero-filled placeholder to
  `mirrorSub3SeedGenProg`) so all `30` encoded words fit in `w` bits even at `V = 2 ^ w`.
* Preserves `rootForestPot` (via `rootForestPot_congr`) and `rootPoolPot` for every count vector
  `cnts`, as well as leaf subset indices, waiting lists, primary and alternate seeds, and all
  regions outside `pass3InitSubFp`.

## Main definitions

* `SubtreeRebuild.Pass3InitSubArgs`, `SubtreeRebuild.encPass3InitSubArgs`,
  `SubtreeRebuild.pass3InitSubCost`, `SubtreeRebuild.pass3InitSubFp`,
  `SubtreeRebuild.pass3InitSubGenProg`, `SubtreeRebuild.Pass3InitSubPre`,
  `SubtreeRebuild.Pass3InitSubPost`: subtree metadata-clear and seed-mirror argument record,
  encoding, cost bound, `CoreRegion` footprint, program, safety domain, and postcondition.

## Main results

* `SubtreeRebuild.realizesBounded_pass3InitSub`, `SubtreeRebuild.pass3InitSub_spec`:
  `RealizesBounded .exact` (`work = 0`) and paired safety plus `Memory.FramedTriple`
  (`cost ≤ pass3InitSubCost P ℓ₀`) certificates for `pass3InitSubGenProg`.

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
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

/-! ## Section 1: Program, Encoding, Footprint, and Realization -/

/-- `30`-word argument record `(ls, ip, lvl0, subRoot)` for `pass3InitSubGenProg`, omitting
`LeafSpillParams` so every encoded word fits in `w` bits even at `V = 2 ^ w`. -/
structure Pass3InitSubArgs where
  /-- Split-leaf header staging and slot-addressing view (`22` words). -/
  ls : LeafStageEnv
  /-- Inner-node `LevelDesc` and payload view (`6` words). -/
  ip : InnerEnvParams
  /-- Root level `ℓ₀` of the rebuilt subtree (`ℓ₀ ≤ depth`). -/
  lvl0 : ℕ
  /-- Root node index `u₀` at level `ℓ₀`. -/
  subRoot : ℕ
  deriving DecidableEq

/-- Faithful `30`-word register encoding of `Pass3InitSubArgs`. -/
word_enc_structure encPass3InitSubArgs : Pass3InitSubArgs where
  ls : encLeafStageEnv, ip : encInnerEnvParams, lvl0 : wordWords, subRoot : wordWords

instance : WordEncoding Pass3InitSubArgs := ⟨30, encPass3InitSubArgs⟩

/-- Worst-case memory-operation cost bound for `pass3InitSubGenProg` on a level-`ℓ₀` subtree. -/
@[expose] def pass3InitSubCost (P : TreeSchedule) (ℓ₀ : ℕ) : ℕ :=
  96 + 58 * subtreeCount P ℓ₀ P.depth +
    ∑ j ∈ Finset.Ico (max 2 ℓ₀) P.depth, (96 + 106 * subtreeCount P ℓ₀ j)

/-- `CoreRegion` write footprint of `pass3InitSubGenProg` on subtree `(ℓ₀, u₀)`: `.sub3Seed` for
every node `2 ≤ j ≤ depth` in the subtree (empty at `j = 2`), `.nodeMeta` for inner nodes
`2 ≤ j < depth`, and `.spillHdr` for leaves `j = depth`. -/
@[expose] def pass3InitSubFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    ∃ j, 2 ≤ j ∧ j ≤ P.depth ∧ ∃ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v ∧
      ∃ f : NodeSlot,
        (f = .sub3Seed ∨ (j < P.depth ∧ f = .nodeMeta) ∨ (j = P.depth ∧ f = .spillHdr)) ∧
        (nodeSpanWith h .seeds j v.val f).port = rg ∧
        i ∈ (nodeSpanWith h .seeds j v.val f).bits, ∅⟩

private structure InitLeafEnv where
  ls : LeafStageEnv
  ip : InnerEnvParams
  baseU : ℕ
  deriving DecidableEq
private word_enc_structure encInitLeafEnv : InitLeafEnv where
  ls : encLeafStageEnv, ip : encInnerEnvParams, baseU : wordWords
private instance : WordEncoding InitLeafEnv := ⟨29, encInitLeafEnv⟩

private def pass3InitLeafStepProg : InitLeafEnv × ℕ → Memory.Prog Unit
  | (e, rel) => do
    let u := e.baseU + rel
    writeBitsAtGenProg (⟨e.ls.mm.streamBase,
      e.ls.leafSpillHdrBaseOff + u * e.ls.leafSpillHdrBits,
      e.ls.leafSpillHdrBits, e.ls.mm.w⟩, 0)
    mirrorSub3SeedGenProg ⟨⟨e.ls, ⟨0, 0, 0, 0, 0⟩, e.ip⟩, e.ls.depth, u⟩

private def Pass3InitLeafStepPre (w : ℕ) : InitLeafEnv × ℕ → Memory.State → Prop
  | (e, rel), s =>
    let u := e.baseU + rel
    let off := e.ls.leafSpillHdrBaseOff + u * e.ls.leafSpillHdrBits
    let acc : BitAccess := ⟨e.ls.mm.streamBase, off, e.ls.leafSpillHdrBits, e.ls.mm.w⟩
    Fits w u ∧ Fits w off ∧ BitAccessPre w acc s ∧
    MirrorSub3SeedPre w ⟨⟨e.ls, ⟨0, 0, 0, 0, 0⟩, e.ip⟩, e.ls.depth, u⟩
      ((Memory.spec 0).clientState s (writeBitsAtGenProg (acc, 0)))

private theorem realizesBounded_pass3InitLeafStep :
    RealizesBounded .exact pass3InitLeafStepProg encode encode
      Pass3InitLeafStepPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen, realizesBounded_mirrorSub3SeedGen]
  all_goals
    rcases d with ⟨e, rel⟩
    obtain ⟨_, _, hwr, hmir⟩ := h
    have _ := Nat.two_pow_pos w
    first | exact hwr | exact hmir | wram_omega

private structure InitInnerNodeEnv where
  ls : LeafStageEnv
  ip : InnerEnvParams
  (level baseU : ℕ)
  deriving DecidableEq
private word_enc_structure encInitInnerNodeEnv : InitInnerNodeEnv where
  ls : encLeafStageEnv, ip : encInnerEnvParams, level : wordWords, baseU : wordWords
private instance : WordEncoding InitInnerNodeEnv := ⟨30, encInitInnerNodeEnv⟩

private def pass3InitInnerNodeStepProg : InitInnerNodeEnv × ℕ → Memory.Prog Unit
  | (e, rel) => do
    let u := e.baseU + rel
    let s3 : Sub3Params := ⟨e.ls.sub3BaseOff, e.ls.sub3TotalBits, e.ls.cumBranchBits3⟩
    let ie ← buildNodeInnerEnvGenProg (((e.ip, s3), e.level), u)
    innerClearMetaGenProg ie
    mirrorSub3SeedGenProg ⟨⟨e.ls, ⟨0, 0, 0, 0, 0⟩, e.ip⟩, e.level, u⟩

private def Pass3InitInnerNodeStepPre (w : ℕ) : InitInnerNodeEnv × ℕ → Memory.State → Prop
  | (e, rel), s =>
    let u := e.baseU + rel
    let s3 : Sub3Params := ⟨e.ls.sub3BaseOff, e.ls.sub3TotalBits, e.ls.cumBranchBits3⟩
    let bp := buildNodeInnerEnvGenProg (((e.ip, s3), e.level), u)
    let ie := (Memory.spec 0).clientResult s bp
    let s₁ := (Memory.spec 0).clientState s bp
    Fits w u ∧ BuildNodeInnerEnvPre w (((e.ip, s3), e.level), u) s ∧
    InnerClearMetaPre w ie s₁ ∧
    MirrorSub3SeedPre w ⟨⟨e.ls, ⟨0, 0, 0, 0, 0⟩, e.ip⟩, e.level, u⟩
      ((Memory.spec 0).clientState s₁ (innerClearMetaGenProg ie))

private theorem realizesBounded_pass3InitInnerNodeStep :
    RealizesBounded .exact pass3InitInnerNodeStepProg encode encode
      Pass3InitInnerNodeStepPre (fun _ _ => 0) := by
  realize [realizesBounded_buildNodeInnerEnvGen, realizesBounded_innerClearMetaGen,
    realizesBounded_mirrorSub3SeedGen]
  all_goals
    rcases d with ⟨e, rel⟩
    obtain ⟨_, hbd, hclr, hmir⟩ := h
    have _ := Nat.two_pow_pos w
    first | exact hbd | exact hclr | exact hmir | wram_omega

private def pass3InitInnerLvlStepProg : Pass3InitSubArgs × ℕ → Memory.Prog ℕ
  | (a, j) => do
    let rng ← readSubtreeRangeCapProg
      ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w, a.lvl0, a.subRoot, j⟩
    forRangeProg pass3InitInnerNodeStepProg ⟨a.ls, a.ip, j, rng.baseU⟩ rng.subCnt
    pure (j + 1)

private def Pass3InitInnerLvlStepPre (w : ℕ) : Pass3InitSubArgs × ℕ → Memory.State → Prop
  | (a, j), s =>
    let ra : SubtreeRangeArgs :=
      ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w, a.lvl0, a.subRoot, j⟩
    let rng := (Memory.spec 0).clientResult s (readSubtreeRangeCapProg ra)
    Fits w (j + 1) ∧ ReadSubtreeRangeCapPre w ra s ∧
    forRangeSafe pass3InitInnerNodeStepProg Pass3InitInnerNodeStepPre w
      ⟨a.ls, a.ip, j, rng.baseU⟩ rng.subCnt
      ((Memory.spec 0).clientState s (readSubtreeRangeCapProg ra))

private theorem realizesBounded_pass3InitInnerLvlStep :
    RealizesBounded .exact pass3InitInnerLvlStepProg encode encode
      Pass3InitInnerLvlStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeProg realizesBounded_pass3InitInnerNodeStep
    fun ⟨e, rel⟩ s => by
      obtain ⟨_, hc, _⟩ := buildNodeInnerEnv_state_and_cost e.ip
        ⟨e.ls.sub3BaseOff, e.ls.sub3TotalBits, e.ls.cumBranchBits3⟩ e.level (e.baseU + rel) s
      dsimp only [pass3InitInnerNodeStepProg]
      rw [memoryCost_bind', hc]
      omega
  realize [realizesBounded_readSubtreeRangeCap, hLoop]
  all_goals
    rcases d with ⟨a, j⟩
    obtain ⟨_, hr, hsafe⟩ := h
    first | exact hr | exact hsafe | wram_omega

private def pass3InitInnerIterProg : (Pass3InitSubArgs × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((a, j₀), fuel) => iterate pass3InitInnerLvlStepProg a fuel j₀

private def pass3InitInnerFromProg : Pass3InitSubArgs × ℕ → Memory.Prog Unit
  | (a, lo) =>
    if lo < a.ls.depth then do
      let _ ← pass3InitInnerIterProg ((a, lo), a.ls.depth - lo)
      pure ()
    else pure ()

private def Pass3InitInnerFromPre (w : ℕ) : Pass3InitSubArgs × ℕ → Memory.State → Prop
  | (a, lo), s =>
    lo < a.ls.depth →
      iterationSafe pass3InitInnerLvlStepProg Pass3InitInnerLvlStepPre w a (a.ls.depth - lo) lo s

private theorem realizesBounded_pass3InitInnerFrom :
    RealizesBounded .exact pass3InitInnerFromProg encode encode
      Pass3InitInnerFromPre (fun _ _ => 0) := by
  have hIter : RealizesBounded .exact pass3InitInnerIterProg encode encode
      (fun w ((a, j₀), fuel) s =>
        iterationSafe pass3InitInnerLvlStepProg Pass3InitInnerLvlStepPre w a fuel j₀ s)
      (fun _ _ => 0) :=
    RealizesBounded.iterate₀ (encode (α := Pass3InitSubArgs)) (encode (α := ℕ))
      realizesBounded_pass3InitInnerLvlStep fun ⟨a, j⟩ s => by
        obtain ⟨_, hc, _⟩ := readSubtreeRangeCap_state_and_cost
          ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w, a.lvl0, a.subRoot, j⟩ s
        dsimp only [pass3InitInnerLvlStepProg]
        rw [memoryCost_bind', hc]
        omega
  realize [hIter]
  all_goals
    rcases d with ⟨a, lo⟩
    first | exact h (by omega) | omega

/-- Non-exposed parameter-free (`¬ReadsWidth`) subtree initialization program: zeroes leaf
spillover headers and mirrors leaf `sub3` seeds (when `3 ≤ depth`), then clears single-copy inner
SWAR metadata and mirrors inner `sub3` seeds across `max 2 a.lvl0 ≤ j < a.ls.depth`. -/
def pass3InitSubGenProg (a : Pass3InitSubArgs) : Memory.Prog Unit := do
  let rng ← readSubtreeRangeCapProg
    ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w, a.lvl0, a.subRoot, a.ls.depth⟩
  forRangeProg pass3InitLeafStepProg ⟨a.ls, a.ip, rng.baseU⟩ rng.subCnt
  if a.lvl0 < 2 then pass3InitInnerFromProg (a, 2)
  else pass3InitInnerFromProg (a, a.lvl0)

/-- Safety domain for `pass3InitSubGenProg`, discharged by `pass3InitSub_spec`. -/
def Pass3InitSubPre (w : ℕ) (a : Pass3InitSubArgs) (s : Memory.State) : Prop :=
  let ra : SubtreeRangeArgs :=
    ⟨a.ip.streamBase, a.ip.descBaseOff, a.ip.descFieldBits, a.ip.w, a.lvl0, a.subRoot, a.ls.depth⟩
  let rng := (Memory.spec 0).clientResult s (readSubtreeRangeCapProg ra)
  let s₁ := (Memory.spec 0).clientState s (readSubtreeRangeCapProg ra)
  let s₂ := (Memory.spec 0).clientState s₁
    (forRangeProg pass3InitLeafStepProg ⟨a.ls, a.ip, rng.baseU⟩ rng.subCnt)
  2 ≤ w ∧ ReadSubtreeRangeCapPre w ra s ∧
  forRangeSafe pass3InitLeafStepProg Pass3InitLeafStepPre w ⟨a.ls, a.ip, rng.baseU⟩ rng.subCnt s₁ ∧
  (a.lvl0 < 2 → Pass3InitInnerFromPre w (a, 2) s₂) ∧
  (¬ a.lvl0 < 2 → Pass3InitInnerFromPre w (a, a.lvl0) s₂)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3InitSubGenProg`. -/
theorem realizesBounded_pass3InitSub :
    RealizesBounded .exact pass3InitSubGenProg encode encode
      Pass3InitSubPre (fun _ _ => 0) := by
  have hLeaf := realizesBounded_forRangeProg realizesBounded_pass3InitLeafStep
    fun ⟨_, _⟩ _ => by
      dsimp only [pass3InitLeafStepProg]
      rw [memoryCost_bind', memoryCost_writeBitsAtGenProg]
      omega
  realize [realizesBounded_readSubtreeRangeCap, hLeaf, realizesBounded_pass3InitInnerFrom]
  all_goals
    obtain ⟨hw2, hr, hlf, hlt2, hge2⟩ := h
    have _ : 2 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw2)
    first | exact hr | exact hlf | exact hlt2 (by omega) | exact hge2 (by omega) | wram_omega

/-! ## Section 2: Postcondition and `coreView` Node-Span Framing -/

/-- Postcondition of `pass3InitSub_spec` on subtree `(ℓ₀, u₀)`. -/
structure Pass3InitSubPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `pass3InitSubFp h ℓ₀ u₀`. -/
  modifies : ModifiesStore (pass3InitSubFp h ℓ₀ u₀)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Every inner node in the subtree holds empty SWAR metadata. -/
  inner_empty :
    let P := canonicalSchedule h
    ∀ j, 2 ≤ j → j < P.depth → ∀ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v →
      InnerTableMetaRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
        (StorageTableMeta.empty (P.idBits j) (P.tableCap j)) t.mem
  /-- Every leaf in the subtree has its spillover-vector header zeroed. -/
  leaf_spill_zero :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv v.val)
        (leafSpillHdrBitsOf P) w t.mem = 0
  /-- Every level-`3+` node in the subtree mirrors its primary hash seed from `s₀.mem`. -/
  sub3_seed_eq :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∀ j, 3 ≤ j → j ≤ P.depth → ∀ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v →
      let cb := cumBranchFrom P 3 j
      readBitsAt sb (sub3NodeOff P (v.val / 2 ^ cb) j (v.val % 2 ^ cb))
          (P.nodeHashSeedBits j) w t.mem =
        readBitsAt sb (seedBaseOffOf P j + v.val * P.nodeHashSeedBits j)
          (P.nodeHashSeedBits j) w s₀.mem
  /-- Total level-1 forest potential is unchanged. -/
  forestPot_eq : rootForestPot (canonicalTreeLayout h w base).fe t.mem =
    rootForestPot (canonicalTreeLayout h w base).fe s₀.mem
  /-- Shared root-pool potential is unchanged for every count vector `cnts`. -/
  poolPot_eq : ∀ cnts,
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts s₀.mem

section InitSub

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev p3i_freg (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w base).mm.streamBase
    ((canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)

private abbrev p3i_singleFp (p : BitSpan CoreRegion) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i => p.port = rg ∧ i ∈ p.bits, ∅⟩

private abbrev p3i_nodeStepFp (h : ValidRegime U V n R p_min q_min p_max q_max)
    (j u : ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    ∃ f : NodeSlot,
      (f = .sub3Seed ∨ (j < (canonicalSchedule h).depth ∧ f = .nodeMeta) ∨
        (j = (canonicalSchedule h).depth ∧ f = .spillHdr)) ∧
      (nodeSpanWith h .seeds j u f).port = rg ∧ i ∈ (nodeSpanWith h .seeds j u f).bits, ∅⟩

private abbrev p3i_seedMirrored (P : TreeSchedule) (w sb j u : ℕ) (m₀ m : ℕ → ℕ) : Prop :=
  let cb := cumBranchFrom P 3 j
  readBitsAt sb (sub3NodeOff P (u / 2 ^ cb) j (u % 2 ^ cb)) (P.nodeHashSeedBits j) w m =
    readBitsAt sb (seedBaseOffOf P j + u * P.nodeHashSeedBits j) (P.nodeHashSeedBits j) w m₀

private abbrev p3i_innerEmpty (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j u : ℕ) (m : ℕ → ℕ) : Prop :=
  InnerTableMetaRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u)
    (StorageTableMeta.empty ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)) m

private abbrev p3i_spillZero (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base u : ℕ) (m : ℕ → ℕ) : Prop :=
  readBitsAt (canonicalTreeLayout h w base).mm.streamBase
    (leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u)
    (leafSpillHdrBitsOf (canonicalSchedule h)) w m = 0

private abbrev p3i_descRep (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (m : ℕ → ℕ) : Prop :=
  LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
    (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap m

private theorem p3i_depth_fit {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hctx : CanonicalPreForestCtx h w) : Fits w (canonicalSchedule h).depth := by
  let P := canonicalSchedule h
  have hpos : 0 < 24 * descFieldBits P := Nat.mul_pos (by decide) hctx.fb_pos
  have hle : P.depth + 1 ≤ forestBitOffOf P :=
    ((Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_left _ _)).trans hctx.desc_le_fbo
  exact (Nat.lt_succ_self _).trans (hle.trans_lt hctx.fit_fbo)

private theorem p3i_read_eq {w base off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ} (r : CoreRegion)
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hkw : k ≤ w) (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m :=
  readBitsAt_eq_of_coreModifies (tot := layoutTotalBits h) h r hmod hkw hlo hhi
    (hhi.trans (coreStreamCut_le_layoutTotalBits h _))
    (canonical_streamBase_add_eq (w := w) (base := base) h).le hout

private theorem p3i_span_read_eq {w base ℓ u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes ℓ) (f : NodeSlot)
    (hout : ∀ j ∈ (nodeSpanWith h .seeds ℓ u f).bits,
      j ∉ F.bits (nodeSpanWith h .seeds ℓ u f).port) :
    let p := nodeSpanWith h .seeds ℓ u f
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    readBitsAt sb (coreStreamCut h p.port.toFin.val + p.off) p.len w s'.mem =
      readBitsAt sb (coreStreamCut h p.port.toFin.val + p.off) p.len w s.mem := by
  intro p _
  have hfit := nodeSpanWith_fit h (.inl rfl) h2 hℓ hu f
  exact readBitsAt_eq_of_coreModifies_of_fits (tot := layoutTotalBits h) h p.port hmod
    (hwf.mem_fits _) (hwf'.mem_fits _) (Nat.le_add_right _ _) hfit
    (hfit.trans (coreStreamCut_le_layoutTotalBits h _))
    (canonical_streamBase_add_eq (w := w) (base := base) h).le
    fun j hj => hout _ ⟨show p.off ≤ _ by omega, show _ < p.off + p.len by omega⟩

private theorem p3i_initFp_port_empty (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {rg : CoreRegion}
    (hrg : rg = .tabs ∨ rg = .seeds ∨ rg = .rootMeta ∨ rg = .rootPoolDir) (i : ℕ) :
    i ∉ (pass3InitSubFp h ℓ₀ u₀).bits rg := by
  rintro ⟨j, _, _, v, _, f, hf, hp, _⟩
  have hne : (nodeSpanWith h .seeds j v.val f).port ≠ rg := by
    rcases hf with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hrg with rfl | rfl | rfl | rfl <;>
      dsimp only [nodeSpanWith] <;> split_ifs <;> dsimp only <;> decide
  exact hne hp

private theorem p3i_initFp_keep_desc {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {m₀ m : ℕ → ℕ}
    (hfb_w : descFieldBits (canonicalSchedule h) ≤ w)
    (hmod : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w base m₀) (coreView h w base m))
    (hdesc : p3i_descRep h w base m₀) : p3i_descRep h w base m := by
  obtain ⟨hd_lo, hd_hi⟩ := desc_in_tabs (canonicalSchedule h)
  exact hdesc.congr fun off hlo hhi =>
    p3i_read_eq h .tabs hmod hfb_w (hd_lo.trans hlo) (hhi.trans hd_hi)
      fun _ _ => p3i_initFp_port_empty h (.inl rfl) _

private theorem p3i_nodeStep_widen {w base ℓ₀ j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {v : Fin ((canonicalSchedule h).numNodes j)}
    {m₁ m₂ : ℕ → ℕ} (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    (hm : ModifiesStore (p3i_nodeStepFp h j v.val) (coreView h w base m₁) (coreView h w base m₂)) :
    ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w base m₁) (coreView h w base m₂) :=
  hm.mono (fun _ _ ⟨f, hf, hp, hi⟩ => ⟨j, h2, hjd, v, hin, f, hf, hp, hi⟩) subset_rfl

private theorem p3i_nodeStep_keep_span {w base j u j' u' : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hm : ModifiesStore (p3i_nodeStepFp h j u) (coreView h w base s.mem) (coreView h w base s'.mem))
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j)
    (h2' : 2 ≤ j') (hjd' : j' ≤ (canonicalSchedule h).depth)
    (hu' : u' < (canonicalSchedule h).numNodes j') (f' : NodeSlot) (hne : j' ≠ j ∨ u' ≠ u) :
    let p := nodeSpanWith h .seeds j' u' f'
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    readBitsAt sb (coreStreamCut h p.port.toFin.val + p.off) p.len w s'.mem =
      readBitsAt sb (coreStreamCut h p.port.toFin.val + p.off) p.len w s.mem :=
  p3i_span_read_eq h hwf hwf' hm h2' hjd' hu' f' fun _ hi' ⟨_, _, hp, hi⟩ =>
    Set.disjoint_left.mp
      (nodeSpanWith_disjoint h (.inl rfl) h2 hjd h2' hjd' hu hu'
        (fun heq => by
          rcases Prod.mk.inj heq with ⟨rfl, h2e⟩
          rcases Prod.mk.inj h2e with ⟨rfl, _⟩
          exact hne.elim (fun hx => hx rfl) (fun hx => hx rfl)) hp) hi hi'

private theorem p3i_nodeStep_keep_preds {w base j u : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {m₀ : ℕ → ℕ} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hm : ModifiesStore (p3i_nodeStepFp h j u) (coreView h w base s.mem) (coreView h w base s'.mem))
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    (∀ u' < P.numNodes P.depth, (P.depth ≠ j ∨ u' ≠ u) →
      p3i_spillZero h w base u' s.mem → p3i_spillZero h w base u' s'.mem) ∧
    (∀ j' u', 3 ≤ j' → j' ≤ P.depth → u' < P.numNodes j' → (j' ≠ j ∨ u' ≠ u) →
      p3i_seedMirrored P w sb j' u' m₀ s.mem → p3i_seedMirrored P w sb j' u' m₀ s'.mem) ∧
    (∀ j' u', 2 ≤ j' → j' < P.depth → u' < P.numNodes j' → (j' ≠ j ∨ u' ≠ u) →
      p3i_innerEmpty h w base j' u' s.mem → p3i_innerEmpty h w base j' u' s'.mem) := by
  intro P sb
  refine ⟨fun u' hu' hne hz => ?_, fun j' u' h3' hjd' hu' hne hsm => ?_,
    fun j' u' h2' hlt' hu' hne hie => ?_⟩
  · have hr := p3i_nodeStep_keep_span hwf hwf' hm h2 hjd hu P.two_le_depth le_rfl hu' .spillHdr hne
    dsimp only [nodeSpanWith] at hr
    rw [ite_eq_right (Nat.lt_irrefl _)] at hr
    exact hr.trans hz
  · have hr := p3i_nodeStep_keep_span hwf hwf' hm h2 hjd hu (by omega) hjd' hu' .sub3Seed hne
    dsimp only [nodeSpanWith] at hr
    rw [ite_eq_left h3'] at hr
    exact hr.trans hsm
  · have hr := p3i_nodeStep_keep_span hwf hwf' hm h2 hjd hu h2' hlt'.le hu' .nodeMeta hne
    obtain ⟨ho, hl⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w sb hlt' u'
    dsimp only at hr
    rw [ho, hl] at hr
    exact hie.congr le_rfl rfl rfl hr

private theorem p3i_single_mod {w base j u : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s s' : Memory.State}
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) (f : NodeSlot)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies (p3i_freg h w base) s s')
    (hdisj : let p := nodeSpanWith h .seeds j u f
      ∀ o, (o + 1 ≤ coreStreamCut h p.port.toFin.val + p.off ∨
          coreStreamCut h p.port.toFin.val + p.off + p.len ≤ o) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s'.mem =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s.mem) :
    ModifiesStore (p3i_singleFp (nodeSpanWith h .seeds j u f))
      (coreView h w base s.mem) (coreView h w base s'.mem) :=
  coreModifies_of_stream_bits h (p3i_singleFp (nodeSpanWith h .seeds j u f)) hmod hfr
    fun o _ hcb => hdisj o (hcb (nodeSpanWith h .seeds j u f).port (Nat.le_add_right _ _)
      (nodeSpanWith_fit h (.inl rfl) h2 hjd hu f) fun _ h1 h2 => ⟨rfl, by omega, by omega⟩)

private theorem p3i_mirror_tail {w base ℓ₀ j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ s₁ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hdesc₀ : p3i_descRep h w base s₀.mem)
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) {f : NodeSlot} (hf_ne : f ≠ .sub3Seed)
    (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : ModifiesStore (pass3InitSubFp h ℓ₀ u₀)
      (coreView h w base s₀.mem) (coreView h w base s₁.mem)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ma : MirrorSub3Args := ⟨⟨tl.leafStageEnv, ⟨0, 0, 0, 0, 0⟩, innerParamsOf tl⟩, j, v.val⟩
    let p := nodeSpanWith h .seeds j v.val f
    MirrorSub3SeedPre w ma s₁ ∧
    Memory.FramedTriple w s₁ (mirrorSub3SeedGenProg ma) 54 (p3i_freg h w base) fun _ s₂ =>
      s₂.frontier = s₀.frontier ∧ Memory.WellFormed w s₂ ∧
      ModifiesStore (p3i_nodeStepFp h j v.val)
        (coreView h w base s₁.mem) (coreView h w base s₂.mem) ∧
      readBitsAt tl.mm.streamBase (coreStreamCut h p.port.toFin.val + p.off) p.len w s₂.mem =
        readBitsAt tl.mm.streamBase (coreStreamCut h p.port.toFin.val + p.off) p.len w s₁.mem ∧
      (3 ≤ j → p3i_seedMirrored P w tl.mm.streamBase j v.val s₀.mem s₂.mem) := by
  intro P tl ma p
  have hctx := canonical_preForest_ctx h hU
  have hfr₁' : base + totalSpaceWords h w ≤ s₁.frontier := hfr₀.trans_eq hfr₁.symm
  have hdesc₁ := p3i_initFp_keep_desc hctx.fb_le_w hmod₁ hdesc₀
  obtain ⟨hmir_p, hmir_raw⟩ := mirrorSub3Seed_raw_spec (base := base) ⟨0, 0, 0, 0, 0⟩ hU
    (canonical_forest_frontier hfr₁') hwf₁ hjd v (fun _ => hdesc₁ j hjd)
  refine ⟨hmir_p, hmir_raw.weaken subset_rfl fun _ s₂ hp₂ hm₂ => ?_⟩
  have hcm := p3i_single_mod h2 hjd v.isLt .sub3Seed hfr₁' hm₂ fun o ho => by
    by_cases hlt3 : j < 3
    · exact hp₂.outside_eq o 1 (.inl hlt3)
    · dsimp only [nodeSpanWith] at ho
      rw [ite_eq_left (Nat.le_of_not_lt hlt3)] at ho
      exact hp₂.outside_eq o 1 (.inr ho)
  refine ⟨hp₂.frontier_eq.trans hfr₁, hp₂.wf,
    hcm.mono (fun _ _ ⟨hp, hi⟩ => ⟨.sub3Seed, .inl rfl, hp, hi⟩) subset_rfl,
    p3i_span_read_eq h hwf₁ hp₂.wf hcm h2 hjd v.isLt f fun _ hi' ⟨hp, hi⟩ =>
      Set.disjoint_left.mp (nodeSpanWith_disjoint h (.inl rfl) h2 hjd h2 hjd v.isLt v.isLt
        (fun heq => by
          rcases Prod.mk.inj heq with ⟨_, h2e⟩
          rcases Prod.mk.inj h2e with ⟨_, rfl⟩
          exact hf_ne rfl) hp) hi hi',
    fun h3 => (hp₂.copied h3).trans ?_⟩
  have hsd := p3i_span_read_eq h hwf₀ hwf₁ hmod₁ h2 hjd v.isLt .seed
    fun _ _ => p3i_initFp_port_empty h (.inr (.inl rfl)) _
  dsimp only [nodeSpanWith, CoreRegion.toFin, coreStreamCut] at hsd
  rwa [← Nat.add_assoc] at hsd

/-! ## Section 3: Step, Loop, and Top-Level Specifications -/

private theorem pass3InitLeafStep_spec {w base ℓ₀ r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hdesc₀ : p3i_descRep h w base s₀.mem)
    (hr : r < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hmod_t : ModifiesStore (pass3InitSubFp h ℓ₀ u₀)
      (coreView h w base s₀.mem) (coreView h w base t.mem)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let bU := subtreeBase P ℓ₀ u₀.val P.depth
    let u := bU + r
    Pass3InitLeafStepPre w (⟨tl.leafStageEnv, innerParamsOf tl, bU⟩, r) t ∧
    Memory.FramedTriple w t (pass3InitLeafStepProg (⟨tl.leafStageEnv, innerParamsOf tl, bU⟩, r)) 58
      (p3i_freg h w base) fun _ t' =>
        t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        ModifiesStore (p3i_nodeStepFp h P.depth u)
          (coreView h w base t.mem) (coreView h w base t'.mem) ∧
        p3i_spillZero h w base u t'.mem ∧
        (3 ≤ P.depth → p3i_seedMirrored P w tl.mm.streamBase P.depth u s₀.mem t'.mem) := by
  intro P tl bU u
  have hctx := canonical_preForest_ctx h hU
  obtain ⟨hu_lt, hu_in⟩ := inSubtree_of_rel hℓ₀ u₀ hr
  let v : Fin (P.numNodes P.depth) := ⟨u, hu_lt⟩
  have hfr_t' : base + totalSpaceWords h w ≤ t.frontier := hfr₀.trans_eq hfr_t.symm
  have hfr_f := canonical_forest_frontier hfr_t'
  obtain ⟨hsp_w, _, hsp_end, _, _⟩ := canonical_leaf_stage_bounds (base := base) h hU t v
  have hsp_lt : leafSpillHdrBitOff tl.leafStageEnv u < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt hsp_end
  let acc : BitAccess :=
    ⟨tl.mm.streamBase, leafSpillHdrBitOff tl.leafStageEnv u, tl.dl.leafSpillHdrBits, w⟩
  obtain ⟨_, s₁, _, hst₁, hw₁, hm₁, hs₁_eq⟩ :=
    (writeBitsAtGenProg_framedTriple (a := acc) (val := 0) rfl hsp_w hsp_lt hwf_t hfr_f).exists_eq
  have hfr₁ : s₁.frontier = s₀.frontier := (congrArg Memory.State.frontier hs₁_eq).trans hfr_t
  have hwf₁ : Memory.WellFormed w s₁ := hs₁_eq ▸ hwf_t.writeBitsAt hsp_w 0
  have hcm₁ : ModifiesStore (p3i_nodeStepFp h P.depth u)
      (coreView h w base t.mem) (coreView h w base s₁.mem) :=
    (p3i_single_mod P.two_le_depth le_rfl hu_lt .spillHdr hfr_t' hm₁ fun o ho => by
      dsimp only [nodeSpanWith] at ho
      rw [ite_eq_right (Nat.lt_irrefl _)] at ho
      rw [hs₁_eq]
      exact readBitsAt_writeBitsAt_of_disjoint hctx.w_pos ho.symm t.mem 0).mono
      (fun _ _ ⟨hp, hi⟩ => ⟨.spillHdr, .inr (.inr ⟨rfl, rfl⟩), hp, hi⟩) subset_rfl
  obtain ⟨hmir_p, hmir_ft⟩ := p3i_mirror_tail hU hfr₀ hwf₀ hdesc₀ P.two_le_depth le_rfl v
    (f := .spillHdr) (by decide) hfr₁ hwf₁
    (hmod_t.trans (p3i_nodeStep_widen P.two_le_depth le_rfl hu_in hcm₁))
  refine ⟨⟨hu_lt.trans (hctx.numNodes_fit P.depth le_rfl), hsp_lt.trans hctx.fit_fbo,
    ⟨forestBitOffOf P, rfl, hctx.w_pos, hsp_w, hsp_lt, hfr_f⟩, ?_⟩, ?_⟩
  · change MirrorSub3SeedPre w _ ((Memory.spec 0).clientState t (writeBitsAtGenProg (acc, 0)))
    rw [hst₁]
    exact hmir_p
  · dsimp only [pass3InitLeafStepProg]
    refine hw₁.call_eq (c₂ := 54) subset_rfl (hmir_ft.mono le_rfl
      fun _ _ ⟨hfr₂, hwf₂, hcm₂, hk, hsm⟩ => ⟨hfr₂, hwf₂, hcm₁.trans hcm₂, ?_, hsm⟩)
    dsimp only [nodeSpanWith] at hk
    rw [ite_eq_right (Nat.lt_irrefl _)] at hk
    refine hk.trans ?_
    rw [hs₁_eq]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)

private theorem pass3InitInnerNodeStep_spec {w base ℓ₀ j r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hdesc₀ : p3i_descRep h w base s₀.mem)
    (h0j : ℓ₀ ≤ j) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hr : r < subtreeCount (canonicalSchedule h) ℓ₀ j)
    (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hmod_t : ModifiesStore (pass3InitSubFp h ℓ₀ u₀)
      (coreView h w base s₀.mem) (coreView h w base t.mem)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let bU := subtreeBase P ℓ₀ u₀.val j
    let u := bU + r
    Pass3InitInnerNodeStepPre w (⟨tl.leafStageEnv, innerParamsOf tl, j, bU⟩, r) t ∧
    Memory.FramedTriple w t
      (pass3InitInnerNodeStepProg (⟨tl.leafStageEnv, innerParamsOf tl, j, bU⟩, r)) 106
      (p3i_freg h w base) fun _ t' =>
        t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        ModifiesStore (p3i_nodeStepFp h j u)
          (coreView h w base t.mem) (coreView h w base t'.mem) ∧
        p3i_innerEmpty h w base j u t'.mem ∧
        (3 ≤ j → p3i_seedMirrored P w tl.mm.streamBase j u s₀.mem t'.mem) := by
  intro P tl bU u
  have hctx := canonical_preForest_ctx h hU
  obtain ⟨hu_lt, hu_in⟩ := inSubtree_of_rel h0j u₀ hr
  let v : Fin (P.numNodes j) := ⟨u, hu_lt⟩
  let ie := nodeInnerTableEnv h w tl.mm.streamBase j u
  have hfr_t' : base + totalSpaceWords h w ≤ t.frontier := hfr₀.trans_eq hfr_t.symm
  have hfr_f := canonical_forest_frontier hfr_t'
  obtain ⟨hbd_p, hbd_raw, hm_wth, _⟩ := buildNodeInnerEnv_raw_spec hU hV hfr_f
    (p3i_initFp_keep_desc hctx.fb_le_w hmod_t hdesc₀) h2 hlt v
  obtain ⟨r_ie, s_b, hb_res, hb_st, hb_ft, _, hr_ie, hs_b⟩ := hbd_raw.exists_eq
  let bp := buildNodeInnerEnvGenProg (((innerParamsOf tl, sub3ParamsOf tl), j), u)
  have hbr : (Memory.spec 0).clientResult t bp = ie := hb_res.trans hr_ie
  have hbs : (Memory.spec 0).clientState t bp = t := hb_st.trans hs_b
  have hsw := (canonical_swar_width_bounds h hU h2 hlt.le).two_table_keys_le_w
  have hid_w : P.idBits j + 4 ≤ w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (P.tableCap j + 1))).trans hsw
  have hm2_w : 2 * P.tableCap j * (P.idBits j + 4) ≤ w :=
    (Nat.mul_le_mul_right _ (by omega : 2 * P.tableCap j ≤ 2 * (P.tableCap j + 1))).trans hsw
  have hm_w : P.tableCap j * (P.idBits j + 4) ≤ w :=
    (Nat.mul_le_mul_right _ (by omega : P.tableCap j ≤ 2 * (P.tableCap j + 1))).trans hsw
  have hcap_le : P.tableCap j ≤ 2 ^ (P.idBits j + 4) :=
    ((P.tableCap_le_nLow h2 hlt.le).trans (P.nLow_le (by omega) hlt.le).2).trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ 4))
  have hm_lt : ie.metaBitOff < forestBitOffOf P :=
    ((Nat.le_add_right _ _).trans_lt hm_wth).trans hctx.wth_lt_fbo
  obtain ⟨_, s₁, _, hst₁, hc₁, hm₁, ⟨hfr₁, hrep₁, hdis₁⟩, hwf₁⟩ :=
    ((innerClearMeta_framedTriple (e := ie) rfl hwf_t hcap_le hid_w hm2_w hm_lt hfr_f).wellFormed
      hwf_t).exists_eq
  obtain ⟨ho, hl⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w tl.mm.streamBase hlt u
  have hcm₁ : ModifiesStore (p3i_nodeStepFp h j u)
      (coreView h w base t.mem) (coreView h w base s₁.mem) :=
    (p3i_single_mod h2 hlt.le hu_lt .nodeMeta hfr_t' hm₁ fun o hsep => by
      rw [ho, hl] at hsep
      exact hdis₁ o 1 hsep).mono
      (fun _ _ ⟨hp, hi⟩ => ⟨.nodeMeta, .inr (.inl ⟨hlt, rfl⟩), hp, hi⟩) subset_rfl
  obtain ⟨hmir_p, hmir_ft⟩ := p3i_mirror_tail hU hfr₀ hwf₀ hdesc₀ h2 hlt.le v
    (f := .nodeMeta) (by decide) (hfr₁.trans hfr_t) hwf₁
    (hmod_t.trans (p3i_nodeStep_widen h2 hlt.le hu_in hcm₁))
  refine ⟨⟨hu_lt.trans (hctx.numNodes_fit j hlt.le), hbd_p, ?_, ?_⟩, ?_⟩
  · change InnerClearMetaPre w
      ((Memory.spec 0).clientResult t bp) ((Memory.spec 0).clientState t bp)
    rw [hbr, hbs]
    exact ⟨forestBitOffOf P, rfl, hm_w, hid_w, hm_lt, hfr_f⟩
  · change MirrorSub3SeedPre w _ ((Memory.spec 0).clientState ((Memory.spec 0).clientState t bp)
      (innerClearMetaGenProg ((Memory.spec 0).clientResult t bp)))
    rw [hbr, hbs, hst₁]
    exact hmir_p
  · dsimp only [pass3InitInnerNodeStepProg]
    refine hb_ft.call_eq (c₂ := 58) (Set.empty_subset _) ?_
    rw [hr_ie, hs_b]
    refine hc₁.call_eq (c₂ := 54) subset_rfl (hmir_ft.mono le_rfl
      fun _ _ ⟨hfr₂, hwf₂, hcm₂, hk, hsm⟩ => ⟨hfr₂, hwf₂, hcm₁.trans hcm₂, ?_, hsm⟩)
    dsimp only [v] at hk
    rw [ho, hl] at hk
    exact hrep₁.congr le_rfl rfl rfl hk

private structure InitInnerInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (s₀ : Memory.State) (jHi : ℕ) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w base s₀.mem) (coreView h w base t.mem)
  leaf_done : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
      p3i_spillZero h w base v.val t.mem ∧
      (3 ≤ (canonicalSchedule h).depth →
        p3i_seedMirrored (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
          (canonicalSchedule h).depth v.val s₀.mem t.mem)
  inner_done : ∀ j, max 2 ℓ₀ ≤ j → j < jHi → ∀ v : Fin ((canonicalSchedule h).numNodes j),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      p3i_innerEmpty h w base j v.val t.mem ∧
      (3 ≤ j → p3i_seedMirrored (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase j v.val s₀.mem t.mem)

private theorem pass3InitLeafLoop_spec {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hdesc₀ : p3i_descRep h w base s₀.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let bU := subtreeBase P ℓ₀ u₀.val P.depth
    let cnt := subtreeCount P ℓ₀ P.depth
    forRangeSafe pass3InitLeafStepProg Pass3InitLeafStepPre w
      ⟨tl.leafStageEnv, innerParamsOf tl, bU⟩ cnt s₀ ∧
    Memory.FramedTriple w s₀
      (forRangeProg pass3InitLeafStepProg ⟨tl.leafStageEnv, innerParamsOf tl, bU⟩ cnt) (58 * cnt)
      (p3i_freg h w base) fun () t => InitInnerInv h w base ℓ₀ u₀ s₀ (max 2 ℓ₀) t := by
  intro P tl bU cnt
  refine forRangeProg_framed
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w base s₀.mem) (coreView h w base t.mem) ∧
      ∀ r < k, p3i_spillZero h w base (bU + r) t.mem ∧
        (3 ≤ P.depth → p3i_seedMirrored P w tl.mm.streamBase P.depth (bU + r) s₀.mem t.mem))
    ⟨rfl, hwf₀, ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩,
      fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    (fun k hk t ⟨hfr_t, hwf_t, hmod_t, hprev⟩ _ => ?_)
    (fun t ⟨hfr_t, hwf_t, hmod_t, hall⟩ _ => ⟨hfr_t, hwf_t, hmod_t, fun v hv => ?_,
      fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩)
  · obtain ⟨hu_lt, hu_in⟩ := inSubtree_of_rel hℓ₀ u₀ hk
    obtain ⟨hp, hft⟩ := pass3InitLeafStep_spec hU hfr₀ hwf₀ hℓ₀ hdesc₀ hk hfr_t hwf_t hmod_t
    refine ⟨hp, hft.mono le_rfl fun _ t' ⟨hfr', hwf', hcm, hz, hsm⟩ =>
      ⟨hfr', hwf', hmod_t.trans (p3i_nodeStep_widen P.two_le_depth le_rfl hu_in hcm),
        fun r hr => ?_⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hlt
    · exact ⟨hz, hsm⟩
    · obtain ⟨hr_lt, _⟩ := inSubtree_of_rel hℓ₀ u₀ (hlt.trans hk)
      obtain ⟨ksp, ksd, _⟩ :=
        p3i_nodeStep_keep_preds (m₀ := s₀.mem) hwf_t hwf' hcm P.two_le_depth le_rfl hu_lt
      obtain ⟨hz0, hsm0⟩ := hprev r hlt
      exact ⟨ksp _ hr_lt (.inr (show bU + r ≠ bU + k by omega)) hz0,
        fun h3 => ksd _ _ h3 le_rfl hr_lt (.inr (show bU + r ≠ bU + k by omega)) (hsm0 h3)⟩
  · obtain ⟨_, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp hv
    have hres := hall (v.val - bU) (Nat.sub_lt_left_of_lt_add hlo hhi)
    rwa [Nat.add_sub_of_le hlo] at hres

private theorem pass3InitInnerLvlStep_spec {w base ℓ₀ j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hdesc₀ : p3i_descRep h w base s₀.mem)
    (hlo : max 2 ℓ₀ ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hi : InitInnerInv h w base ℓ₀ u₀ s₀ j t) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3InitSubArgs := ⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, u₀.val⟩
    Pass3InitInnerLvlStepPre w (arg, j) t ∧
    Memory.FramedTriple w t (pass3InitInnerLvlStepProg (arg, j))
      (96 + 106 * subtreeCount P ℓ₀ j) (p3i_freg h w base)
      fun j' t' => j' = j + 1 ∧ InitInnerInv h w base ℓ₀ u₀ s₀ (j + 1) t' := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h hU
  have h2 : 2 ≤ j := (le_max_left _ _).trans hlo
  have h0j : ℓ₀ ≤ j := (le_max_right _ _).trans hlo
  let ra : SubtreeRangeArgs :=
    ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ₀, u₀.val, j⟩
  obtain ⟨hr_p, hr_raw⟩ := readSubtreeRangeCap_spec (a := ra) rfl hctx.fb_le_w
    (p3i_initFp_keep_desc hctx.fb_le_w hi.mod hdesc₀) hctx.desc_le_fbo hctx.fit_fbo
    (canonical_forest_frontier (hfr₀.trans_eq hi.fr.symm)) h0j hlt.le u₀.isLt
  obtain ⟨rng, s_r, hr_res, hr_st, hr_ft, _, hr_eq, hs_r⟩ := hr_raw.exists_eq
  let bU := subtreeBase P ℓ₀ u₀.val j
  obtain ⟨hsafe, hlp_ft⟩ := forRangeProg_framed
    (body := pass3InitInnerNodeStepProg) (bodySafe := Pass3InitInnerNodeStepPre)
    (env := ⟨tl.leafStageEnv, innerParamsOf tl, j, bU⟩) (n := subtreeCount P ℓ₀ j)
    (fun k s => InitInnerInv h w base ℓ₀ u₀ s₀ j s ∧
      ∀ r < k, p3i_innerEmpty h w base j (bU + r) s.mem ∧
        (3 ≤ j → p3i_seedMirrored P w tl.mm.streamBase j (bU + r) s₀.mem s.mem))
    ⟨hi, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    (fun k hk s ⟨hs, hprev⟩ _ => by
      obtain ⟨hu_lt, hu_in⟩ := inSubtree_of_rel h0j u₀ hk
      obtain ⟨hp, hft⟩ := pass3InitInnerNodeStep_spec hU hV hfr₀ hwf₀ hdesc₀ h0j h2 hlt hk
        hs.fr hs.wf hs.mod
      refine ⟨hp, hft.mono le_rfl fun _ s' ⟨hfr', hwf', hcm, hie, hsm⟩ => ?_⟩
      obtain ⟨ksp, ksd, kin⟩ :=
        p3i_nodeStep_keep_preds (m₀ := s₀.mem) hs.wf hwf' hcm h2 hlt.le hu_lt
      refine ⟨⟨hfr', hwf', hs.mod.trans (p3i_nodeStep_widen h2 hlt.le hu_in hcm),
        fun v hv => ⟨ksp _ v.isLt (.inl hlt.ne') (hs.leaf_done v hv).1,
          fun h3 => ksd _ _ h3 le_rfl v.isLt (.inl hlt.ne') ((hs.leaf_done v hv).2 h3)⟩,
        fun j' hj1 hj2 v hv =>
          ⟨kin _ _ ((le_max_left _ _).trans hj1) (hj2.trans hlt) v.isLt (.inl hj2.ne)
              (hs.inner_done j' hj1 hj2 v hv).1,
            fun h3 => ksd _ _ h3 (hj2.trans hlt).le v.isLt (.inl hj2.ne)
              ((hs.inner_done j' hj1 hj2 v hv).2 h3)⟩⟩, fun r hr => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrl
      · exact ⟨hie, hsm⟩
      · obtain ⟨hr_lt, _⟩ := inSubtree_of_rel h0j u₀ (hrl.trans hk)
        exact ⟨kin _ _ h2 hlt hr_lt (.inr (show bU + r ≠ bU + k by omega)) (hprev r hrl).1,
          fun h3 => ksd _ _ h3 hlt.le hr_lt (.inr (show bU + r ≠ bU + k by omega))
            ((hprev r hrl).2 h3)⟩)
    (fun s ⟨hs, hall⟩ _ =>
      (⟨hs.fr, hs.wf, hs.mod, hs.leaf_done, fun j' hj1 hj2 v hv => by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj2) with rfl | hjl
        · obtain ⟨_, hvl, hvh⟩ := (inSubtree_iff_range P u₀ v).mp hv
          have hres := hall (v.val - bU) (Nat.sub_lt_left_of_lt_add hvl hvh)
          rwa [Nat.add_sub_of_le hvl] at hres
        · exact hs.inner_done j' hj1 hjl v hv⟩ : InitInnerInv h w base ℓ₀ u₀ s₀ (j + 1) s))
  refine ⟨⟨(Nat.succ_le_of_lt hlt).trans_lt (p3i_depth_fit h hctx), hr_p, ?_⟩, ?_⟩
  · change forRangeSafe pass3InitInnerNodeStepProg Pass3InitInnerNodeStepPre w
      ⟨tl.leafStageEnv, innerParamsOf tl, j,
        ((Memory.spec 0).clientResult t (readSubtreeRangeCapProg ra)).baseU⟩
      ((Memory.spec 0).clientResult t (readSubtreeRangeCapProg ra)).subCnt
      ((Memory.spec 0).clientState t (readSubtreeRangeCapProg ra))
    rw [hr_res, hr_st, hr_eq, hs_r]
    exact hsafe
  · dsimp only [pass3InitInnerLvlStepProg]
    refine hr_ft.call_eq (c₂ := 106 * subtreeCount P ℓ₀ j) (Set.empty_subset _) ?_
    rw [hr_eq, hs_r]
    exact hlp_ft.call (c₂ := 0) subset_rfl fun _ _ hs _ => Memory.FramedTriple.pure ⟨rfl, hs⟩

private theorem pass3InitInnerFrom_spec {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ s₁ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr₀ : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hdesc₀ : p3i_descRep h w base s₀.mem)
    (hi₁ : InitInnerInv h w base ℓ₀ u₀ s₀ (max 2 ℓ₀) s₁) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3InitSubArgs := ⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, u₀.val⟩
    let lo := max 2 ℓ₀
    Pass3InitInnerFromPre w (arg, lo) s₁ ∧
    Memory.FramedTriple w s₁ (pass3InitInnerFromProg (arg, lo))
      (∑ j ∈ Finset.Ico lo P.depth, (96 + 106 * subtreeCount P ℓ₀ j))
      (p3i_freg h w base) fun _ t => InitInnerInv h w base ℓ₀ u₀ s₀ P.depth t := by
  intro P tl arg lo
  by_cases hlt : lo < P.depth
  · obtain ⟨hsafe, hiter⟩ := Memory.FramedTriple.iterate_sum
      (body := pass3InitInnerLvlStepProg) (safe := Pass3InitInnerLvlStepPre)
      (d := arg) (n := P.depth - lo) (a₀ := lo)
      (fun k => 96 + 106 * subtreeCount P ℓ₀ (lo + k))
      (fun k j t => j = lo + k ∧ InitInnerInv h w base ℓ₀ u₀ s₀ (lo + k) t)
      ⟨rfl, hi₁⟩
      (fun k hk j t ⟨hj, hi⟩ _ => by
        subst hj
        obtain ⟨hp, hft⟩ := pass3InitInnerLvlStep_spec hU hV hfr₀ hwf₀ hdesc₀
          (Nat.le_add_right _ _) (show lo + k < P.depth by omega) hi
        exact ⟨hp, hft.mono le_rfl fun j' t' ⟨hj', hi'⟩ =>
          ⟨by omega, (Nat.add_assoc lo k 1) ▸ hi'⟩⟩)
      fun _ _ ⟨_, hi⟩ _ => (Nat.add_sub_of_le hlt.le) ▸ hi
    refine ⟨fun _ => hsafe, ?_⟩
    dsimp only [pass3InitInnerFromProg, pass3InitInnerIterProg]
    rw [show arg.ls.depth = P.depth from rfl, ite_eq_left hlt, Finset.sum_Ico_eq_sum_range]
    exact hiter.call (c₂ := 0) subset_rfl fun _ _ hf _ => Memory.FramedTriple.pure hf
  · have heq : lo = P.depth := le_antisymm (max_le P.two_le_depth hℓ₀) (Nat.le_of_not_lt hlt)
    refine ⟨fun hx => absurd hx hlt, ?_⟩
    dsimp only [pass3InitInnerFromProg]
    rw [show arg.ls.depth = P.depth from rfl, ite_eq_right hlt]
    exact Memory.FramedTriple.pure (heq ▸ hi₁)

private theorem p3i_inv_to_post {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hpb_w : (canonicalTreeLayout h w base).fe.ptrBits ≤ w)
    (hf : InitInnerInv h w base ℓ₀ u₀ s₀ (canonicalSchedule h).depth t) :
    Pass3InitSubPost h w base ℓ₀ u₀ s₀ t := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h2n⟩ := rootOff_le fe
  refine ⟨hf.fr, hf.wf, hf.mod,
    fun j h2 hlt v hv =>
      (hf.inner_done j (max_le h2 ((inSubtree_iff_range P u₀ v).mp hv).1) hlt v hv).1,
    fun v hv => (hf.leaf_done v hv).1,
    fun j h3 hjd v hv => ?_,
    rootForestPot_congr h hU le_rfl
      (hf.mod.toBits_eq (Set.notMem_empty _) (p3i_initFp_port_empty h (.inr (.inr (.inl rfl)))))
      (hf.mod.toBits_eq (Set.notMem_empty _) (p3i_initFp_port_empty h (.inr (.inr (.inr rfl))))),
    fun _ => Finset.sum_congr rfl fun u hu => congrArg (rootSlabPot _ _) <|
      p3i_read_eq h .rootPoolDir hf.mod hpb_w (Nat.le_add_right _ _)
        (show rootPoolOff fe + (2 + u) * fe.ptrBits + fe.ptrBits ≤ rootPoolValOff fe from
          (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
            (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
              ((Nat.add_lt_add_left (Finset.mem_range.mp hu) 2).trans_le h2n)) _))
        fun _ _ => p3i_initFp_port_empty h (.inr (.inr (.inr rfl))) _⟩
  rcases Nat.eq_or_lt_of_le hjd with rfl | hlt
  · exact (hf.leaf_done v hv).2 h3
  · exact (hf.inner_done j
      (max_le (by omega) ((inSubtree_iff_range P u₀ v).mp hv).1) hlt v hv).2 h3

/-- Paired safety and `Memory.FramedTriple` specification (`cost ≤ pass3InitSubCost P ℓ₀`) for
`pass3InitSubGenProg` on subtree `(ℓ₀, u₀)` (`ℓ₀ ≤ depth`, `U ≤ 2 ^ w`, `V ≤ 2 ^ w`). -/
theorem pass3InitSub_spec {w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier) (hwf : Memory.WellFormed w s₀)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3InitSubArgs := ⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, u₀.val⟩
    Pass3InitSubPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3InitSubGenProg arg) (pass3InitSubCost P ℓ₀)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => Pass3InitSubPost h w base ℓ₀ u₀ s₀ t := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h hU
  have hv₀ := canonical_rootForestEnvValid (base := base) h hU hV hfr
  let ra : SubtreeRangeArgs :=
    ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ₀, u₀.val, P.depth⟩
  obtain ⟨hr_p, hr_raw⟩ := readSubtreeRangeCap_spec (a := ra) rfl hctx.fb_le_w hdesc
    hctx.desc_le_fbo hctx.fit_fbo (canonical_forest_frontier hfr) hℓ₀ le_rfl u₀.isLt
  obtain ⟨rng, s_r, hr_res, hr_st, hr_ft, _, hr_eq, hs_r⟩ := hr_raw.exists_eq
  obtain ⟨hlf_s, hlf_raw⟩ := pass3InitLeafLoop_spec hU hfr hwf hℓ₀ hdesc
  obtain ⟨_, s₁, _, hst₁, hlf_ft, _, hi₁⟩ := hlf_raw.exists_eq
  obtain ⟨hin_p, hin_ft⟩ := pass3InitInnerFrom_spec hU hV hfr hwf hℓ₀ hdesc hi₁
  let rp := readSubtreeRangeCapProg ra
  let s₂ := (Memory.spec 0).clientState ((Memory.spec 0).clientState s₀ rp)
    (forRangeProg pass3InitLeafStepProg
      ⟨tl.leafStageEnv, innerParamsOf tl, ((Memory.spec 0).clientResult s₀ rp).baseU⟩
      ((Memory.spec 0).clientResult s₀ rp).subCnt)
  have hfrom (lo : ℕ) (hlo : max 2 ℓ₀ = lo) : Pass3InitInnerFromPre w (arg, lo) s₂ := by
    dsimp only [s₂, rp]
    rw [hr_res, hr_st, hr_eq, hs_r]
    dsimp only [ra]
    rw [hst₁, ← hlo]
    exact hin_p
  refine ⟨⟨hctx.two_le_w, hr_p, ?_,
    fun hlt2 => hfrom 2 (max_eq_left hlt2.le),
    fun hge2 => hfrom ℓ₀ (max_eq_right (Nat.le_of_not_lt hge2))⟩, ?_⟩
  · change forRangeSafe pass3InitLeafStepProg Pass3InitLeafStepPre w
      ⟨tl.leafStageEnv, innerParamsOf tl, ((Memory.spec 0).clientResult s₀ rp).baseU⟩
      ((Memory.spec 0).clientResult s₀ rp).subCnt ((Memory.spec 0).clientState s₀ rp)
    dsimp only [rp]
    rw [hr_res, hr_st, hr_eq, hs_r]
    exact hlf_s
  · dsimp only [pass3InitSubGenProg, pass3InitSubCost]
    rw [Nat.add_assoc]
    refine hr_ft.call_eq (Set.empty_subset _) ?_
    rw [hr_eq, hs_r]
    refine hlf_ft.call_eq subset_rfl ?_
    by_cases hlt2 : ℓ₀ < 2
    · rw [show arg.lvl0 = ℓ₀ from rfl, ite_eq_left hlt2]
      rw [max_eq_left hlt2.le] at hin_ft ⊢
      exact hin_ft.mono le_rfl fun _ _ hf => p3i_inv_to_post hU hv₀.ptrBits_le hf
    · rw [show arg.lvl0 = ℓ₀ from rfl, ite_eq_right hlt2]
      rw [max_eq_right (Nat.le_of_not_lt hlt2)] at hin_ft ⊢
      exact hin_ft.mono le_rfl fun _ _ hf => p3i_inv_to_post hU hv₀.ptrBits_le hf

end InitSub

/-! ## Section 4: Closed Unconditional Non-Vacuity Witness (`U = V = 2 ^ w`, `4 ≤ depth`) -/

section Witness

private theorem p3i_initSubArgs_fits {U V n R p_min q_min p_max q_max w ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h3d : 3 ≤ (canonicalSchedule h).depth)
    (hfr : 0 + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let tl := canonicalTreeLayout h w 0
    ∀ i : Fin 30,
      Fits w (encode (⟨tl.leafStageEnv, innerParamsOf tl, ℓ₀, 0⟩ : Pass3InitSubArgs) i) := by
  intro tl
  let P := canonicalSchedule h
  have hctx := canonical_preForest_ctx h hU
  have hv := canonical_rootForestEnvValid (base := 0) h hU hV hfr
  have hmm := canonicalMinimapEnv_valid h hU tl.mm.streamBase
  have hrl := canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  obtain ⟨_, hpl, hsl⟩ := valStore_subregion_le h
  obtain ⟨htot_w, _⟩ := canonical_sub3_width_bounds h hU h3d
  have htot_w' : sub3TotalBits P (leafSubBitsOf P) ≤ w := htot_w
  obtain ⟨hsp_w, _, _, htab_lt, _⟩ :=
    canonical_leaf_stage_bounds (base := 0) h hU s ⟨0, P.numNodes_pos P.depth⟩
  have hw_fit : Fits w w := Nat.lt_two_pow_self
  have hsb_fit : Fits w tl.mm.streamBase :=
    (((Nat.le_add_right _ _).trans_eq (canonical_streamBase_add_eq (w := w) (base := 0) h)).trans
      hfr).trans_lt hwf.frontier_fits
  have h2u : 2 * leafU P < 2 ^ w :=
    (two_mul_two_pow_idBits_lt_univ h (by omega) le_rfl).trans_le hU
  have hn_u : leafN P ≤ leafU P := hmm.nLeaf_le_uLeaf
  have hsr : leafSpillRadix P ≤ 2 * leafN P := Spillover.spillUniv_le_two_mul hmm.nLeaf_pos
  have hd_fit := p3i_depth_fit h hctx
  have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) (j := P.depth) h3d le_rfl
    (Nat.two_pow_pos (cumBranchFrom P 3 P.depth))
  have hns_eq : tl.wl.idSeedBitsDepth = P.nodeHashSeedBits P.depth := by
    dsimp only [tl, canonicalTreeLayout, TreeSchedule.nodeHashSeedBits, P]
    rw [ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
  have hns_le : P.nodeHashSeedBits P.depth ≤ sub3NodeBits P (leafSubBitsOf P) P.depth :=
    Nat.le_add_right _ _
  have hrel_fit : Fits w tl.dl.sub3RelOffDepth := by
    dsimp only [tl, canonicalTreeLayout]
    rw [ite_eq_left h3d]
    exact (show sub3RelOff P (leafSubBitsOf P) P.depth ≤ w by omega).trans_lt hw_fit
  have hls_fit : Fits w (leafSlotsBaseOffOf h) := (hsl.trans (Nat.sub_le _ 1)).trans_lt hfit_tb
  have htab_fit : Fits w (tl.mm.mmTabBitOff + (tl.mm.nLeaf + 1) * tl.mm.hdrBits) :=
    htab_lt.trans hctx.fit_fbo
  exact encPass3InitSubArgs_fits
    (encLeafStageEnv_fits
      (encMinimapEnv_fits hw_fit hsb_fit (show leafU P < 2 ^ w by omega)
        (show leafN P < 2 ^ w by omega) (show leafSpillRadix P < 2 ^ w by omega)
        (hmm.hdrBits_le_w.trans_lt hw_fit) (hmm.subEntryBits_le_w.trans_lt hw_fit)
        ((Nat.le_add_right _ _).trans_lt htab_fit) htab_fit)
      hd_fit (hrl.subBits_le_w.trans_lt hw_fit) (hctx.l2_lt_fbo.trans hctx.fit_fbo)
      ((coreStreamCut_mono h (by decide : 8 ≤ 23)).trans_lt hctx.fit_fbo)
      (htot_w'.trans_lt hw_fit) hrel_fit
      (((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hctx.numNodes_fit 3 h3d)).trans hw_fit)
      (((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
        (hctx.numNodes_fit P.depth le_rfl)).trans hw_fit)
      ((hns_eq.le.trans (by omega : P.nodeHashSeedBits P.depth ≤ w)).trans_lt hw_fit)
      ((coreStreamCut_mono h (by decide : 10 ≤ 23)).trans_lt hctx.fit_fbo)
      (hsp_w.trans_lt hw_fit) (hctx.wth_lt_fbo.trans hctx.fit_fbo) hls_fit)
    (encInnerEnvParams_fits hsb_fit hw_fit
      (((Nat.le_add_right _ _).trans hctx.desc_le_fbo).trans_lt hctx.fit_fbo)
      (hctx.fb_le_w.trans_lt hw_fit) (hpl.trans_lt hls_fit) (hv.valBits_le.trans_lt hw_fit))
    (hℓ₀.trans_lt hd_fit) (Nat.two_pow_pos w)

/-- Closed, unconditional witness at the weak boundary `U = V = 2 ^ w` with `4 ≤ depth` checking
`Fits w` on all `30` encoded words of `Pass3InitSubArgs` and exercising `pass3InitSub_spec` at
`ℓ₀ = 1` and `ℓ₀ = 3`. -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s₀ : Memory.State),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let Rf := p3i_freg h w 0
      let ia (ℓ : ℕ) : Pass3InitSubArgs := ⟨tl.leafStageEnv, innerParamsOf tl, ℓ, 0⟩
      U = 2 ^ w ∧ 4 ≤ P.depth ∧
      (∀ i : Fin 30, Fits w (encode (ia 1) i)) ∧ (∀ i : Fin 30, Fits w (encode (ia 3) i)) ∧
      (Pass3InitSubPre w (ia 1) s₀ ∧ Memory.FramedTriple w s₀ (pass3InitSubGenProg (ia 1))
        (pass3InitSubCost P 1) Rf
        (fun _ t => Pass3InitSubPost h w 0 1 ⟨0, P.numNodes_pos 1⟩ s₀ t)) ∧
      (Pass3InitSubPre w (ia 3) s₀ ∧ Memory.FramedTriple w s₀ (pass3InitSubGenProg (ia 3))
        (pass3InitSubCost P 3) Rf
        (fun _ t => Pass3InitSubPost h w 0 3 ⟨0, P.numNodes_pos 3⟩ s₀ t)) := by
  obtain ⟨L, h, s₀, hd4, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  let P := canonicalSchedule h
  have h3d : 3 ≤ (canonicalSchedule h).depth := by omega
  exact ⟨2 ^ (2 * L), 2 ^ L, 2 * L, h, s₀, rfl, hd4,
    p3i_initSubArgs_fits le_rfl le_rfl h3d hfr₀ hwf₀ (by omega),
    p3i_initSubArgs_fits le_rfl le_rfl h3d hfr₀ hwf₀ h3d,
    pass3InitSub_spec le_rfl le_rfl hfr₀ hwf₀ hdesc₀ (by omega) ⟨0, P.numNodes_pos 1⟩,
    pass3InitSub_spec le_rfl le_rfl hfr₀ hwf₀ hdesc₀ h3d ⟨0, P.numNodes_pos 3⟩⟩

end Witness

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
