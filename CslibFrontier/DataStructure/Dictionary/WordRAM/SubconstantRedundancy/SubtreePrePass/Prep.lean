/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.InsertWalk
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Drain
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestLeaf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Subtree Pre-Pass: Types, Framing, Path Staging, and Read-Only Deletion Probe

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the shared parameter records, `CoreRegion` footprint,
bitstream-slice frame, parameterized forest potential, and `TreeMemRep`-free preparatory Word-RAM
subroutines used by `SubtreePrePass.ExecSteps` and the unified subtree pre-pass:

1. **Records and key predicates**: `PrePassEnv` (`70` words, with `PrePassEnv.ofLayout`),
   `PrePassArgs` (`7` words), `PrePassInput` (`77` words), `PrePassOut` (`6` words),
   `PrePassPaddedKey` (real `keyTag = 0` and sentinel `keyTag = 1`, requiring strict `Fits w U`
   without requiring `Fits w (U + n)`), and `PrePassLvl1Key` (adding `keyTag = 2` for a level-`1`
   primitive coordinate `(subRoot, keyA, keyB)` so keys with `U + n ≤ x < paddedUniv` remain
   encodable under weak `U ≤ 2 ^ w`).
2. **Footprint, bit frame, and potential**: `prePassLeafValBits` (with `valPoolBitOff` fixed at
   `w = 0, base = 0`), `prePassFp`, `PathOnlyFrame`, `PrePassBitFrame` (with `trans`,
   `to_coreModifies`, and `prePassFp_preserves_pool`), `prePassForestPot` (definitionally equal to
   `rootForestPot` at `rootCountsOf fe mem`), `prePass_rootPoolPot_congr`,
   `prePassForestPot_congr`, and `prePass_readDesc_canonical`.
3. **Routing and path staging**: `routeToCoordOneProg` (`cost ≤ 96 + maxEdgeCost P`, calling
   `Ops.routeKeyToCoordOne_raw_spec` for `keyTag ∈ {0, 1}` and
   `SubtreeHarvest.coordToPrimAt_seeds_spec` via the Feistel involution for `keyTag = 2`),
   `recordPathFromCoordOneProg` (`cost ≤ 8 + (maxEdgeCost P + 104) * (depth - 1)`, writing
   `workPath[1..depth, 0..1]` and returning the level-`ℓ₀` coordinate in registers), and
   `recordAncNodesProg` (`cost ≤ 48 + 52 * ℓ₀`, writing `workPath[1..ℓ₀, 0]` from
   `LevelDescTableRep` alone and returning `rootU1`).
4. **Read-only level-`1` deletion-value probe**: `probeDelValLvl1Prog` (`0` writes, frame `∅`,
   `cost ≤ 284 + 58 * (depth - 2)`, no `workTmpHdrOffOf` write), probing the level-`1` root
   (arbitrary `cnts` on `[0, 2 * numNodes 1)`), inner levels `2 ≤ j < depth`, and (when not yet
   found) the leaf via `readLeafHdrProg` and `leaf_read_unpack_spec`.

## Main definitions

* `SubtreePrePass.PrePassEnv`, `SubtreePrePass.encPrePassEnv`,
  `SubtreePrePass.PrePassEnv.ofLayout`: `70`-word static environment, encoding, and `TreeLayout`
  projection.
* `SubtreePrePass.PrePassArgs`, `SubtreePrePass.encPrePassArgs`, `SubtreePrePass.PrePassInput`,
  `SubtreePrePass.encPrePassInput`, `SubtreePrePass.PrePassOut`, `SubtreePrePass.encPrePassOut`:
  `7`-word arguments, `77`-word input, `6`-word output, and their faithful register encodings.
* `SubtreePrePass.PrePassPaddedKey`, `SubtreePrePass.PrePassLvl1Key`: padded-key and level-`1`
  (including primitive-coordinate `keyTag = 2`) input-key predicates.
* `SubtreePrePass.prePassLeafValBits`, `SubtreePrePass.prePassFp`, `SubtreePrePass.PathOnlyFrame`,
  `SubtreePrePass.PrePassBitFrame`, `SubtreePrePass.prePassForestPot`: leaf `.valStore` slice,
  non-resizing `CoreRegion` footprint, `workPath`-only and full pre-pass bitstream frames, and
  count-parameterized forest potential.
* `SubtreePrePass.routeToCoordOneProg`, `SubtreePrePass.RouteToCoordOnePre`,
  `SubtreePrePass.recordPathFromCoordOneProg`, `SubtreePrePass.RecordPathFromCoordOnePre`,
  `SubtreePrePass.recordAncNodesProg`, `SubtreePrePass.RecordAncNodesPre`: non-exposed routing and
  path-staging programs and their non-exposed safety domains.
* `SubtreePrePass.ProbeDelValArgs`, `SubtreePrePass.encProbeDelValArgs`,
  `SubtreePrePass.probeDelValLvl1Prog`, `SubtreePrePass.ProbeDelValLvl1Pre`,
  `SubtreePrePass.ProbeDelValCtx`: `73`-word argument, encoding, non-exposed read-only probe
  program, non-exposed safety domain, and bundled context.

## Main results

* `PrePassBitFrame.trans`, `PrePassBitFrame.to_coreModifies`, `PrePassBitFrame.of_path`,
  `PrePassBitFrame.of_items`, `PrePassBitFrame.of_drain`, `PrePassBitFrame.of_leaf`,
  `prePassFp_preserves_pool`: frame composition, `CoreRegion` lifting, and `SharedRootPoolRep`
  preservation when `¬ (2 ≤ ℓ₀ ∧ op = 1)`.
* `prePass_rootPoolPot_congr`, `prePassForestPot_congr`, `prePass_readDesc_canonical`: potential
  congruence and canonical `readDescCbbCapProg` specification.
* `realizesBounded_routeToCoordOne`, `routeToCoordOne_spec`,
  `realizesBounded_recordPathFromCoordOne`, `recordPathFromCoordOne_spec`,
  `realizesBounded_recordAncNodes`, `recordAncNodes_spec`: `RealizesBounded .exact` (`work = 0`)
  certificates and canonical `Memory.FramedTriple` specifications for routing and path staging.
* `realizesBounded_probeDelValLvl1`, `probeDelValLvl1_spec`: `RealizesBounded .exact` (`work = 0`)
  certificate and read-only canonical `Memory.FramedTriple` for `probeDelValLvl1Prog`.

## Implementation notes

* `probeDelValLvl1Prog` executes the first `readWorkPathNarrowProg` unconditionally in its inner
  loop body (cost `2`) to satisfy the `1 ≤ memoryCost` premise of
  `realizesBounded_forRangeFoldProg`, guards `poolReadValGenProg` by `lk.1 = 1`, and guards the
  leaf lookup by `r1.1 = 0`.
* `PrePassEnv.ofLayout` stores `tl.dl.univ = U` in word `0`, so instantiating any
  `RealizesBounded` certificate carrying `PrePassEnv` on a `w`-bounded register state requires
  strict `Fits w U` even though the `Memory.Prog` specs for `keyTag = 2` and `recordAncNodesProg`
  hold under weak `U ≤ 2 ^ w`.
* `SubtreePrePass.ExecSteps` exercises `recordAncNodes_spec`, `prePassFp`, and `prePassForestPot`
  in its closing witness.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream ClmulTabProg DeleteOps DfsCoordSpec DfsLevelDesc InnerStorageTable
open InnerStorageWait Layout LeafMinimap LeafMinimapReplace LeafSpillover Ops PathCheck
open PrimStepCoordProg RootBTree RootPool RootStorage RouterEvalProg SubtreeHarvest SubtreeRebuild
open SubtreeSample SubtreeSpace UpdateOps
open Cslib.DataStructure.StateTransitionSpec (clientResult_pure clientState_pure)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

private abbrev ppRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev ppSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-! ## Section 1: Parameter Records, Encodings, and Key Predicates -/

/-- `70`-word static layout environment for the subtree pre-pass (`QueryEnv` [60] +
`MinimapReplaceLayout` [5] + 5 workspace/table scalars). -/
structure PrePassEnv where
  /-- External query environment (`60` words; word `0` stores `univ = U`). -/
  qe : QueryEnv
  /-- Leaf minimap transition/relocation table layout (`5` words, for `deletePrefixAtGenProg`). -/
  mmRep : MinimapReplaceLayout
  /-- Base bit offset of the external strict-ancestor slot table (`workRootOverflowSlotsOff`). -/
  extTabBitOff : ℕ
  /-- Entry capacity of the external strict-ancestor slot table (`workMaxItems`). -/
  extTabCap : ℕ
  /-- Base bit offset of the packed subtree item buffer (`workSubtreeItemsOff`). -/
  itemsBitOff : ℕ
  /-- Base bit offset of the staged path-descriptor stack (`workPathOff`). -/
  workPathOff : ℕ
  /-- Base bit offset of the persistent Pascal binomial table (`chooseTabOffOf P`). -/
  chooseOff : ℕ
  deriving DecidableEq

/-- Faithful `70`-word register encoding of `PrePassEnv`. -/
word_enc_structure encPrePassEnv : PrePassEnv where
  qe : encQueryEnv, mmRep : encMinimapReplaceLayout, extTabBitOff : wordWords,
  extTabCap : wordWords, itemsBitOff : wordWords, workPathOff : wordWords, chooseOff : wordWords
instance : WordEncoding PrePassEnv := ⟨70, encPrePassEnv⟩

/-- Project the `70`-word `PrePassEnv` from `tl : TreeLayout` and `chooseOff`. -/
@[expose] def PrePassEnv.ofLayout (tl : TreeLayout) (chooseOff : ℕ) : PrePassEnv :=
  ⟨queryEnvOf tl, tl.mmRep, tl.wl.workRootOverflowSlotsOff, tl.wl.workMaxItems,
    tl.wl.workSubtreeItemsOff, tl.wl.workPathOff, chooseOff⟩

/-- `7`-word per-call runtime arguments for the subtree pre-pass. -/
structure PrePassArgs where
  /-- Rebuilt subtree root level (`1 ≤ lvl0 ≤ depth`). -/
  lvl0 : ℕ
  /-- Operation mode (`1` = insert, `2` = delete, `3` = noop/resample). -/
  opMode : ℕ
  /-- Key encoding tag (`0` = real, `1` = sentinel, `2` = level-`1` primitive coordinate). -/
  keyTag : ℕ
  /-- Real/sentinel key index (`keyTag ∈ {0, 1}`) or `primXL` (`keyTag = 2`). -/
  keyA : ℕ
  /-- Level-`1` `primXR` coordinate (`keyTag = 2`; unused otherwise). -/
  keyB : ℕ
  /-- Subtree root node index (`opMode = 3` or `keyTag = 2`; unused otherwise). -/
  subRoot : ℕ
  /-- Inserted dictionary value (`opMode = 1`; unused otherwise). -/
  insVal : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `PrePassArgs`. -/
word_enc_structure encPrePassArgs : PrePassArgs where
  lvl0 : wordWords, opMode : wordWords, keyTag : wordWords, keyA : wordWords,
  keyB : wordWords, subRoot : wordWords, insVal : wordWords
instance : WordEncoding PrePassArgs := ⟨7, encPrePassArgs⟩

/-- `77`-word combined input `(env, args)` for the subtree pre-pass. -/
structure PrePassInput where
  /-- Static `70`-word layout environment. -/
  env : PrePassEnv
  /-- Per-call `7`-word runtime arguments. -/
  args : PrePassArgs
  deriving DecidableEq

/-- Faithful `77`-word register encoding of `PrePassInput`. -/
word_enc_structure encPrePassInput : PrePassInput where
  env : encPrePassEnv, args : encPrePassArgs
instance : WordEncoding PrePassInput := ⟨77, encPrePassInput⟩

/-- `6`-word result returned by the subtree pre-pass. -/
structure PrePassOut where
  /-- Enclosing level-`1` root index `u₁.val`. -/
  rootU1 : ℕ
  /-- Rebuilt subtree root index `u₀.val`. -/
  subRoot : ℕ
  /-- Total number of items emitted into `canonicalItemBuf`. -/
  len : ℕ
  /-- Number of populated external strict-ancestor entries (`0` at `ℓ₀ = 1`). -/
  extLen : ℕ
  /-- Low `valLowBitsOf h` bits of the sole `oldCode = 0` fresh item (`0` if none). -/
  freshValLow : ℕ
  /-- Deleted key's full value when `ℓ₀ = 1` and `opMode = 2` (`0` otherwise). -/
  delVal : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `PrePassOut`. -/
word_enc_structure encPrePassOut : PrePassOut where
  rootU1 : wordWords, subRoot : wordWords, len : wordWords,
  extLen : wordWords, freshValLow : wordWords, delVal : wordWords
instance : WordEncoding PrePassOut := ⟨6, encPrePassOut⟩

/-- Real (`keyTag = 0`, `keyA < U`) or sentinel (`keyTag = 1`, `keyA < n`, `x = U + keyA`) key
encoding under strict `Fits w U` (no `Fits w (U + n)` required). -/
@[expose] def PrePassPaddedKey (U n w : ℕ) (a : PrePassArgs) (x : ℕ) : Prop :=
  Fits w U ∧
    ((a.keyTag = 0 ∧ a.keyA < U ∧ x = a.keyA) ∨ (a.keyTag = 1 ∧ a.keyA < n ∧ x = U + a.keyA))

/-- Level-`1` key encoding: either `PrePassPaddedKey` (`keyTag ∈ {0, 1}`) or a direct level-`1`
primitive coordinate `(subRoot, keyA, keyB)` (`keyTag = 2`), covering `U + n ≤ x < paddedUniv`. -/
@[expose] def PrePassLvl1Key {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (a : PrePassArgs)
    (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  let h1d := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  PrePassPaddedKey U n w a x.val ∨
    (a.keyTag = 2 ∧ a.subRoot = (seeds.nodeAt 1 h1d x).val ∧
      a.keyA = primXL (seeds.primCoordAt 1 h1d x).2 ∧
      a.keyB = primXR (seeds.primCoordAt 1 h1d x).2)

/-! ## Section 2: Footprint, Bitstream Frame, Potential, and Shared Helpers -/

section FrameAndPot
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Relative `.valStore` bit interval of subtree `(ℓ₀, u₀)`'s contiguous leaf spillover slots,
indexed from `valPoolBitOff` at `w = 0, base = 0` (independent of `w` and `base`). -/
@[expose] def prePassLeafValBits (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ₀ u₀ : ℕ) : Set ℕ :=
  let P := canonicalSchedule h
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let vp := (rootPoolEnv (canonicalTreeLayout h 0 0).fe).valPoolBitOff
  let lo := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀ P.depth * stride
  Set.Ico (lo - vp) (lo + subtreeCount P ℓ₀ P.depth * stride - vp)

/-- Non-resizing `CoreRegion` footprint of the pre-pass relative to its post-prefix base state
(`s₀` except at `2 ≤ ℓ₀, op = 2`, where it is the post-`deletePrefixAtGenProg` state). -/
@[expose] def prePassFp (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ op : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : StoreFootprint CoreRegion where
  bits
    | .scratch | .path | .items => Set.univ
    | .wait => if 2 ≤ ℓ₀ then
        Set.ofPred fun b => ∃ (m : ℕ) (_ : 2 ≤ m) (hm : m ≤ ℓ₀),
          b ∈ (nodeSpanWith h .seeds m ((canonicalSchedule h).ancestorAt hm u₀).val .wait).bits
      else ∅
    | .rootOverflowSlots => if 2 ≤ ℓ₀ then Set.univ else ∅
    | .rootPoolDir => if 2 ≤ ℓ₀ ∧ op = 1 then Set.univ else ∅
    | .valStore => (if 2 ≤ ℓ₀ ∧ op = 1 then (rootPoolValSpan h).bits else ∅) ∪
        prePassLeafValBits h ℓ₀ u₀.val
    | _ => ∅
  resize := ∅

/-- Unbounded bitstream-slice agreement outside the `workPath` stack
`[workPathOffOf P, workRadixArrOffOf P)`. -/
@[expose] def PathOnlyFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∀ off wd, (off + wd ≤ workPathOffOf P ∨ workRadixArrOffOf P ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀

/-- Unbounded bitstream-slice agreement outside the regions touched by the subtree pre-pass
relative to its post-prefix base state: ancestor waiting lists `2 ≤ m ≤ ℓ₀`, `.path`, `.items`,
`.rootOverflowSlots` (when `2 ≤ ℓ₀`), the shared root pool `[rootPoolOff, payloadBaseOffOf)` (when
`2 ≤ ℓ₀ ∧ op = 1`), and subtree `(ℓ₀, u₀)`'s leaf spillover-slot range. -/
@[expose] def PrePassBitFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ op : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let sb := tl.mm.streamBase
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀.val P.depth * stride
  ∀ off wd,
    (∀ (m : ℕ) (_ : 2 ≤ m) (hm : m ≤ ℓ₀),
      let wem := nodeWaitEnv P w sb m (P.ancestorAt hm u₀).val
      off + wd ≤ wem.waitBitOff ∨ wem.waitBitOff + waitSliceBits wem ≤ off) →
    (off + wd ≤ workPathOffOf P ∨ workRadixArrOffOf P ≤ off) →
    (off + wd ≤ workSubtreeItemsOffOf P ∨ workBucketCntOffOf P ≤ off) →
    (¬ 2 ≤ ℓ₀ ∨ off + wd ≤ workRootOverflowSlotsOffOf P ∨ workRKeysOffOf P ≤ off) →
    (¬ (2 ≤ ℓ₀ ∧ op = 1) ∨ off + wd ≤ rootPoolOff tl.fe ∨ payloadBaseOffOf h ≤ off) →
    (off + wd ≤ loL ∨ loL + subtreeCount P ℓ₀ P.depth * stride ≤ off) →
    readBitsAt sb off wd w mem = readBitsAt sb off wd w mem₀

/-- Amortized level-`1` forest potential evaluated at an explicit pool-count vector `counts`
(definitionally equal to `rootForestPot fe mem` when `counts = rootCountsOf fe mem`). -/
@[expose] def prePassForestPot (fe : RootForestEnv) (counts mem : ℕ → ℕ) : ℕ :=
  100 * rootPoolPot (rootPoolEnv fe) counts mem +
    2500 * ∑ u ∈ Finset.range fe.numRoots, readRootInsCount fe mem u

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Compose two consecutive `PrePassBitFrame`s. -/
theorem PrePassBitFrame.trans {w base ℓ₀ op : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {m₀ m₁ m₂ : ℕ → ℕ} (h1 : PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₁)
    (h2 : PrePassBitFrame h w base ℓ₀ op u₀ m₁ m₂) :
    PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₂ :=
  fun o wd hw hp hi he hpl hl =>
    (h2 o wd hw hp hi he hpl hl).trans (h1 o wd hw hp hi he hpl hl)

/-- Embed `PathOnlyFrame` into `PrePassBitFrame`. -/
theorem PrePassBitFrame.of_path {w base ℓ₀ op : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {m₀ m₁ : ℕ → ℕ} (hf : PathOnlyFrame h w base m₀ m₁) :
    PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₁ :=
  fun o wd _ hp _ _ _ _ => hf o wd hp

/-- Embed an in-capacity `ItemWindowFrame` into `PrePassBitFrame`. -/
theorem PrePassBitFrame.of_items {w base ℓ₀ op e₀ e₁ : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {m₀ m₁ : ℕ → ℕ}
    (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hf : ItemWindowFrame h w base e₀ e₁ m₀ m₁) :
    PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₁ :=
  fun o wd _ _ hi _ _ _ => hf o wd
    (hi.imp (·.trans (Nat.le_add_right _ _))
      (((canonical_harvestItemBounds h w base).slot_le_bucket he₁).trans ·))

/-- Embed an in-capacity `DrainRootFrame` (`2 ≤ ℓ₀`) into `PrePassBitFrame`. -/
theorem PrePassBitFrame.of_drain {w base ℓ₀ op accLen wLen : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {m₀ m₁ : ℕ → ℕ}
    (h2 : 2 ≤ ℓ₀) (hcap : accLen + wLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hf : DrainRootFrame h w base ℓ₀ accLen wLen u₀ m₀ m₁) :
    PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₁ := by
  have he_end : workRootOverflowSlotsOffOf (canonicalSchedule h) +
      wLen * (4 * descFieldBits (canonicalSchedule h)) ≤
      workRKeysOffOf (canonicalSchedule h) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hcap)) _).trans
      (canonical_extTab_end_le_workRKeys h)
  exact fun o wd hw _ hi he _ _ => hf o wd hw
    (hi.imp (·.trans (Nat.le_add_right _ _))
      (((canonical_harvestItemBounds h w base).slot_le_bucket hcap).trans ·))
    ((he.resolve_left (not_not.mpr h2)).imp id (he_end.trans ·))

/-- Embed an in-capacity `LeafHarvestFrame` into `PrePassBitFrame`. -/
theorem PrePassBitFrame.of_leaf {w base ℓ₀ op sv e₀ e₁ : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {m₀ m₁ : ℕ → ℕ}
    (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hf : LeafHarvestFrame h w base ℓ₀ u₀.val sv e₀ e₁ m₀ m₁) :
    PrePassBitFrame h w base ℓ₀ op u₀ m₀ m₁ :=
  fun o wd _ _ hi _ _ hl => hf o wd
    (hi.imp (·.trans (Nat.le_add_right _ _))
      (((canonical_harvestItemBounds h w base).slot_le_bucket he₁).trans ·)) (Or.inr hl)

/-- Lift `PrePassBitFrame` and `Memory.Modifies (subtreeStepModSet h w base)` into
`ModifiesStore (prePassFp h ℓ₀ op u₀)` on `coreLayout` for any `fr ≤ s₀.frontier`. -/
theorem PrePassBitFrame.to_coreModifies {w fr base ℓ₀ op : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ s' : Memory.State}
    (hbf : PrePassBitFrame h w base ℓ₀ op u₀ s₀.mem s'.mem)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hmod : Memory.Modifies (subtreeStepModSet h w base) s₀ s') (hfr : fr ≤ s₀.frontier) :
    ModifiesStore (prePassFp h ℓ₀ op u₀)
      ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀.val P.depth * stride
  let hiL := loL + subtreeCount P ℓ₀ P.depth * stride
  let vp := (rootPoolEnv (canonicalTreeLayout h 0 0).fe).valPoolBitOff
  obtain ⟨hvp_p, hp_sl, hsl_tb⟩ := valStore_subregion_le h
  have hvp_eq : vp + P.rootValPoolCap * Nat.clog 2 P.valBound = payloadBaseOffOf h :=
    rootPoolVal_add_eq h
  have hlo_ge : vp ≤ loL := hvp_p.trans (hp_sl.trans (Nat.le_add_right _ _))
  have hmul := Nat.mul_le_mul_right stride (subtreeBase_add_count_le P (j := P.depth) hℓ₀ u₀)
  simp only [Nat.add_mul] at hmul
  have hlt_tb : leafSlotsBaseOffOf h + P.numNodes P.depth * stride < layoutTotalBits h :=
    (canonical_prePassWorkOrder h).leafSlots_lt_tb
  refine coreModifies_of_scratch_stream_bits h (prePassFp h ℓ₀ op u₀)
    (fun _ => trivial) hmod hfr fun o _ hout => hbf o 1 ?_
      (hout .path le_rfl le_rfl fun _ _ _ => trivial)
      (hout .items le_rfl le_rfl fun _ _ _ => trivial) ?_ ?_ ?_
  · intro m h2m hm
    obtain ⟨hwl, hwh⟩ := waitSlice_bounds_canonical P w sb m h2m (hm.trans hℓ₀)
      (P.ancestorAt hm u₀)
    refine hout .wait hwl hwh fun j h1 h2 => ?_
    dsimp only [prePassFp]
    rw [ite_eq_left (h2m.trans hm), Set.mem_ofPred_eq]
    refine ⟨m, h2m, hm, ?_⟩
    change waitRegionOffOf P + ∑ i ∈ Finset.range m, levelWaitSliceBits P i +
      (P.ancestorAt hm u₀).val * nodeWaitSliceBits P m ≤ waitRegionOffOf P + j at h1
    change waitRegionOffOf P + j < waitRegionOffOf P +
      ∑ i ∈ Finset.range m, levelWaitSliceBits P i +
      (P.ancestorAt hm u₀).val * nodeWaitSliceBits P m + nodeWaitSliceBits P m at h2
    simp only [BitSpan.bits, nodeSpanWith, Set.mem_Ico, P] at h1 h2 ⊢
    omega
  · by_cases h2 : 2 ≤ ℓ₀
    · exact Or.inr (hout .rootOverflowSlots le_rfl le_rfl fun _ _ _ => by
        simp only [prePassFp, ite_eq_left h2, Set.mem_univ])
    · exact Or.inl h2
  · by_cases hp : 2 ≤ ℓ₀ ∧ op = 1
    · refine Or.inr ?_
      have hd := hout .rootPoolDir le_rfl le_rfl fun _ _ _ => by
        simp only [prePassFp, ite_eq_left hp, Set.mem_univ]
      have hv := hout .valStore le_rfl (hp_sl.trans hsl_tb) fun j _ h2 => by
        change vp + j < payloadBaseOffOf h at h2
        refine Or.inl ?_
        rw [ite_eq_left hp]
        simp only [BitSpan.bits, rootPoolValSpan, Set.mem_Ico, P] at hvp_eq ⊢
        omega
      change o + 1 ≤ rootPoolOff (canonicalTreeLayout h w base).fe ∨ vp ≤ o at hd
      change o + 1 ≤ vp ∨ payloadBaseOffOf h ≤ o at hv
      omega
    · exact Or.inl hp
  · refine hout .valStore hlo_ge (by omega : hiL ≤ layoutTotalBits h - 1) fun j h1 h2 => Or.inr ?_
    change loL ≤ vp + j at h1
    change vp + j < hiL at h2
    exact (show loL - vp ≤ j ∧ j < hiL - vp by omega)

/-- `prePassFp` preserves `SharedRootPoolRep` (arbitrary `cnts` on `[0, 2 * numNodes 1)`) whenever
`¬ (2 ≤ ℓ₀ ∧ op = 1)`. -/
theorem prePassFp_preserves_pool {w ℓ₀ op : ℕ} (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} (hnp : ¬ (2 ≤ ℓ₀ ∧ op = 1))
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {r r' : AddressSpaceStore CoreRegion}
    (hmod : ModifiesStore (prePassFp h ℓ₀ op u₀) r r')
    (hpool : SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r)) :
    SharedRootPoolRep h w cnts vals (r' .rootPoolDir) ((rootPoolValSpan h).get r') := by
  have hdp := (leafHarvest_valBits_disjoint h (w := 0) (base := 0) hℓ₀ u₀ 1).1
  rw [ite_eq_right Nat.one_ne_zero] at hdp
  have hdisj : Disjoint (rootPoolValSpan h).bits
      ((prePassFp h ℓ₀ op u₀).bits (rootPoolValSpan h).port) := by
    change Disjoint (rootPoolValSpan h).bits
      ((if 2 ≤ ℓ₀ ∧ op = 1 then (rootPoolValSpan h).bits else ∅) ∪
        prePassLeafValBits h ℓ₀ u₀.val)
    rw [ite_eq_right hnp, Set.empty_union]
    exact hdp
  dsimp only [SharedRootPoolRep] at hpool ⊢
  rwa [hmod.toBits_eq (t := .rootPoolDir) (Set.notMem_empty _) (fun i hi => by
      simp only [prePassFp, ite_eq_right hnp, Set.mem_empty_iff_false] at hi),
    BitSpan.get_eq_of_disjoint (rootPoolValSpan h) hmod (Set.notMem_empty _) hdisj]

/-- `rootPoolPot (rootPoolEnv fe) counts` depends only on `fe.ptrBits`-wide reads inside
`[rootPoolOff fe, rootPoolValOff fe)`. -/
theorem prePass_rootPoolPot_congr {fe : RootForestEnv} (counts : ℕ → ℕ) {mem mem' : ℕ → ℕ}
    (hdir : ∀ off, rootPoolOff fe ≤ off → off + fe.ptrBits ≤ rootPoolValOff fe →
      readBitsAt fe.streamBase off fe.ptrBits fe.w mem' =
        readBitsAt fe.streamBase off fe.ptrBits fe.w mem) :
    rootPoolPot (rootPoolEnv fe) counts mem' = rootPoolPot (rootPoolEnv fe) counts mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h2nr⟩ := rootOff_le fe
  exact Finset.sum_congr rfl fun _ hu => congrArg (rootSlabPot _ _) <|
    hdir _ (Nat.le_add_right _ _) ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (mul_add_le_of_lt ((Nat.add_lt_add_left (Finset.mem_range.mp hu) 2).trans_le h2nr)) _))

/-- `prePassForestPot fe counts` depends only on `[fe.forestBitOff, rootPoolOff fe)` and
`[rootPoolOff fe, rootPoolValOff fe)`. -/
theorem prePassForestPot_congr {fe : RootForestEnv} (counts : ℕ → ℕ) {mem mem' : ℕ → ℕ}
    (hmeta : ∀ off wd, fe.forestBitOff ≤ off → off + wd ≤ rootPoolOff fe →
      readBitsAt fe.streamBase off wd fe.w mem' = readBitsAt fe.streamBase off wd fe.w mem)
    (hdir : ∀ off, rootPoolOff fe ≤ off → off + fe.ptrBits ≤ rootPoolValOff fe →
      readBitsAt fe.streamBase off fe.ptrBits fe.w mem' =
        readBitsAt fe.streamBase off fe.ptrBits fe.w mem) :
    prePassForestPot fe counts mem' = prePassForestPot fe counts mem := by
  obtain ⟨_, hhdr, _, _⟩ := pool_write_frame rfl hmeta
  exact congrArg₂ (fun a b => 100 * a + 2500 * b) (prePass_rootPoolPot_congr counts hdir)
    (Finset.sum_congr rfl fun u hu => (hhdr u (Finset.mem_range.mp hu)).2)

/-- Canonical `readDescCbbCap_spec` for any `ℓ ≤ P.depth` under `U ≤ 2 ^ w` and
`LevelDescTableRep`. -/
theorem prePass_readDesc_canonical {w base ℓ : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let loc : LevelDescLoc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ⟩
    LevelDescAccessPre w loc s ∧
    Memory.FramedTriple w s (readDescCbbCapProg loc) 48 ∅ fun r t =>
      r = ⟨P.cumBranchBits ℓ, if 1 ≤ ℓ then P.tableCap ℓ else 0,
        if 1 ≤ ℓ then P.idBits ℓ else 0⟩ ∧ t = s := by
  have pf := canonical_preForest_ctx h hU
  exact readDescCbbCap_spec rfl pf.fb_le_w hdesc pf.desc_le_fbo pf.fit_fbo
    (canonical_forest_frontier hfr) hℓ

end FrameAndPot

/-! ## Section 3: Routing and Path Staging -/

/-- Non-exposed level-`1` coordinate router: applies `coordToPrimAtGenProg` (via the level-`1`
Feistel involution) when `a.keyTag = 2`, and `routeKeyToCoordOneGenProg` otherwise
(`cost ≤ 96 + maxEdgeCost P`). -/
def routeToCoordOneProg : RouteZeroEnv × PrePassArgs → Memory.Prog LevelCoordWord
  | (rz, a) =>
    if a.keyTag = 2 then do
      let pc ← coordToPrimAtGenProg ⟨rz.de, 1, ⟨a.subRoot, a.keyA, a.keyB⟩⟩
      pure ⟨a.subRoot, pc.primL, pc.primR⟩
    else
      routeKeyToCoordOneGenProg (rz, (a.keyTag, a.keyA))

/-- Non-exposed safety domain for `routeToCoordOneProg`, discharged by `routeToCoordOne_spec`. -/
def RouteToCoordOnePre (w : ℕ) : RouteZeroEnv × PrePassArgs → Memory.State → Prop
  | (rz, a), s =>
    2 ≤ w ∧
    (a.keyTag = 2 → CoordToPrimAtPre w ⟨rz.de, 1, ⟨a.subRoot, a.keyA, a.keyB⟩⟩ s) ∧
    (a.keyTag ≠ 2 → RouteKeyToCoordOnePre w (rz, (a.keyTag, a.keyA)) s)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `routeToCoordOneProg`. -/
theorem realizesBounded_routeToCoordOne :
    RealizesBounded .exact routeToCoordOneProg encode encode RouteToCoordOnePre (fun _ _ => 0) := by
  realize [realizesBounded_coordToPrimAtGen, realizesBounded_routeKeyToCoordOneGen]
  all_goals
    rcases d with ⟨rz, a⟩
    obtain ⟨hw2, hcp, hrz⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hcp (by assumption) | exact hrz (by assumption) | wram_omega

private def writePathPairProg : NodeSubEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (ns, (m, (u, idV))) => do
    writeWorkPathFieldGenProg (⟨ns, m, 0⟩, u)
    writeWorkPathFieldGenProg (⟨ns, m, 1⟩, idV)

private def WritePathPairPre (w : ℕ) : NodeSubEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (ns, (m, (u, _))), s =>
    2 ≤ w ∧ WorkPathFieldPre w ⟨ns, m, 0⟩ s ∧
    WorkPathFieldPre w ⟨ns, m, 1⟩ (ppSt s (writeWorkPathFieldGenProg (⟨ns, m, 0⟩, u)))

private theorem realizesBounded_writePathPair :
    RealizesBounded .exact writePathPairProg encode encode WritePathPairPre (fun _ _ => 0) := by
  realize [realizesBounded_writeWorkPathFieldGen]
  all_goals
    rcases d with ⟨ns, m, u, idV⟩
    obtain ⟨hw2, h0, h1⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact h0 | exact h1 | wram_omega

private def recordPathStepProg :
    ((SubQueryEnv × ℕ) × ℕ) × (LevelCoordWord × LevelCoordWord) →
      Memory.Prog (LevelCoordWord × LevelCoordWord)
  | (((sub, lvl0), k), (cur, saved)) => do
    let m := k + 1
    let m1 := m + 1
    let cn ← stepGlobalCoordFwdGenProg ⟨sub.descEnv, m, cur⟩
    writePathPairProg (sub.ns, (m1, (cn.node, cn.id)))
    if m1 = lvl0 then pure (cn, cn) else pure (cn, saved)

private def RecordPathStepPre (w : ℕ) :
    ((SubQueryEnv × ℕ) × ℕ) × (LevelCoordWord × LevelCoordWord) → Memory.State → Prop
  | (((sub, _), k), (cur, _)), s =>
    let pS := stepGlobalCoordFwdGenProg ⟨sub.descEnv, k + 1, cur⟩
    Fits w (k + 1 + 1) ∧ StepGlobalCoordFwdPre w ⟨sub.descEnv, k + 1, cur⟩ s ∧
    WritePathPairPre w (sub.ns, (k + 1 + 1, ((ppRes s pS).node, (ppRes s pS).id))) (ppSt s pS)

private theorem realizesBounded_recordPathStep :
    RealizesBounded .exact recordPathStepProg encode encode RecordPathStepPre (fun _ _ => 0) := by
  realize [realizesBounded_stepGlobalCoordFwdGen, realizesBounded_writePathPair]
  all_goals
    rcases d with ⟨⟨⟨sub, lvl0⟩, k⟩, ⟨cur, saved⟩⟩
    obtain ⟨hfit, hst, hwp⟩ := h
    first | exact hst | exact hwp | wram_omega

/-- Non-exposed `TreeMemRep`-free path recorder: given `c1` at level `1`, writes
`workPath[1..depth, 0..1]` and returns the level-`lvl0` `LevelCoordWord` in registers
(`cost ≤ 8 + (maxEdgeCost P + 104) * (depth - 1)`). -/
def recordPathFromCoordOneProg :
    (SubQueryEnv × ℕ) × LevelCoordWord → Memory.Prog LevelCoordWord
  | ((sub, lvl0), c1) => do
    writePathPairProg (sub.ns, (1, (c1.node, c1.id)))
    let out ← forRangeFoldProg recordPathStepProg (sub, lvl0) (sub.ns.ls.depth - 1) (c1, c1)
    pure out.2

/-- Non-exposed safety domain for `recordPathFromCoordOneProg`, discharged by
`recordPathFromCoordOne_spec`. -/
def RecordPathFromCoordOnePre (w : ℕ) :
    (SubQueryEnv × ℕ) × LevelCoordWord → Memory.State → Prop
  | ((sub, lvl0), c1), s =>
    2 ≤ w ∧ 1 ≤ sub.ns.ls.depth ∧
    WritePathPairPre w (sub.ns, (1, (c1.node, c1.id))) s ∧
    forRangeFoldSafe recordPathStepProg RecordPathStepPre w (sub, lvl0) (sub.ns.ls.depth - 1)
      (c1, c1) (ppSt s (writePathPairProg (sub.ns, (1, (c1.node, c1.id)))))

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `recordPathFromCoordOneProg`. -/
theorem realizesBounded_recordPathFromCoordOne :
    RealizesBounded .exact recordPathFromCoordOneProg encode encode
      RecordPathFromCoordOnePre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_recordPathStep
    fun ⟨⟨⟨sub, _⟩, k⟩, ⟨cur, _⟩⟩ s =>
      one_le_memoryCost_bind_left (memoryCost_stepGlobalCoordFwd_pos ⟨sub.descEnv, k + 1, cur⟩ s)
  realize [realizesBounded_writePathPair, hLoop]
  all_goals
    rcases d with ⟨⟨sub, lvl0⟩, c1⟩
    obtain ⟨hw2, hd1, hwp, hsafe⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hd1 | exact hwp | exact hsafe | wram_omega

private def recordAncStepProg : ((NodeSubEnv × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | (((ns, (subRoot, cbb0)), k), acc) => do
    let m := k + 1
    let dm ← readDescCbbCapProg
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, m⟩
    let uM := subRoot >>> (cbb0 - dm.cumBranchBits)
    writeWorkPathFieldGenProg (⟨ns, m, 0⟩, uM)
    if m = 1 then pure uM else pure acc

private def RecordAncStepPre (w : ℕ) :
    ((NodeSubEnv × (ℕ × ℕ)) × ℕ) × ℕ → Memory.State → Prop
  | (((ns, (_, cbb0)), k), _), s =>
    let loc : LevelDescLoc :=
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, k + 1⟩
    let pD := readDescCbbCapProg loc
    Fits w (k + 1) ∧ LevelDescAccessPre w loc s ∧ (ppRes s pD).cumBranchBits ≤ cbb0 ∧
    WorkPathFieldPre w ⟨ns, k + 1, 0⟩ (ppSt s pD)

private theorem realizesBounded_recordAncStep :
    RealizesBounded .exact recordAncStepProg encode encode RecordAncStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readDescCbbCap, realizesBounded_writeWorkPathFieldGen]
  all_goals
    rcases d with ⟨⟨⟨ns, subRoot, cbb0⟩, k⟩, acc⟩
    obtain ⟨hfit, hd, hcbb, hwp⟩ := h
    first | exact hd | exact hwp | exact hcbb | wram_omega

/-- Non-exposed ancestor-node recorder for `opMode = 3`: writes
`workPath[m, 0] := subRoot >>> (cbb(lvl0) - cbb(m))` for `1 ≤ m ≤ lvl0` and returns the level-`1`
ancestor index (`cost ≤ 48 + 52 * lvl0`). -/
def recordAncNodesProg : NodeSubEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (ns, (lvl0, subRoot)) => do
    let d0 ← readDescCbbCapProg
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, lvl0⟩
    forRangeFoldProg recordAncStepProg (ns, (subRoot, d0.cumBranchBits)) lvl0 0

/-- Non-exposed safety domain for `recordAncNodesProg`, discharged by `recordAncNodes_spec`. -/
def RecordAncNodesPre (w : ℕ) : NodeSubEnv × (ℕ × ℕ) → Memory.State → Prop
  | (ns, (lvl0, subRoot)), s =>
    let loc : LevelDescLoc :=
      ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, lvl0⟩
    let p0 := readDescCbbCapProg loc
    LevelDescAccessPre w loc s ∧
    forRangeFoldSafe recordAncStepProg RecordAncStepPre w
      (ns, (subRoot, (ppRes s p0).cumBranchBits)) lvl0 0 (ppSt s p0)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `recordAncNodesProg`. -/
theorem realizesBounded_recordAncNodes :
    RealizesBounded .exact recordAncNodesProg encode encode RecordAncNodesPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_recordAncStep
    fun ⟨⟨⟨ns, _, _⟩, k⟩, _⟩ s => one_le_memoryCost_bind_left (by
      obtain ⟨_, hc, _⟩ := readDescCbbCap_state_and_cost
        ⟨ns.ip.streamBase, ns.ip.descBaseOff, ns.ip.descFieldBits, ns.ip.w, k + 1⟩ s
      omega)
  realize [realizesBounded_readDescCbbCap, hLoop]
  all_goals
    rcases d with ⟨ns, lvl0, subRoot⟩
    obtain ⟨hd0, hsafe⟩ := h
    first | exact hd0 | exact hsafe

private theorem primOne_inv_eq {P : TreeSchedule} (seeds : P.SeedAssignment)
    (x : Fin P.paddedUniv) {pL : Fin (2 ^ P.idBits 1)} {pR : Fin (P.idCompRightUniv 1)}
    (hp : (seeds.primCoordAt 1 (Nat.one_le_of_lt P.two_le_depth) x).2 = (pL, pR)) :
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let x' := (seeds.levelCoordEquiv 1 le_rfl h1d).symm ⟨seeds.nodeAt 1 h1d x, pL, pR⟩
    let c₁ := seeds.levelCoordEquiv 1 le_rfl h1d x
    primXL (seeds.primCoordAt 1 h1d x').2 = c₁.id.val ∧
    primXR (seeds.primCoordAt 1 h1d x').2 = c₁.quot.val := by
  intro h1d x' c₁
  let u₁ := seeds.nodeAt 1 h1d x
  let f (u : Fin (P.numNodes 1)) := FeistelPerm.idCompressorRound (P.idBits 1)
    (P.idCompRightUniv 1) (P.idSeedOfNodeSeed (seeds.seed 1 h1d u))
  have hlc (y : Fin P.paddedUniv) :
      seeds.levelCoordEquiv 1 le_rfl h1d y =
        ⟨(seeds.primCoordAt 1 h1d y).1,
          (FeistelPerm.feistelPair (f (seeds.primCoordAt 1 h1d y).1)
            (seeds.primCoordAt 1 h1d y).2).1,
          (FeistelPerm.feistelPair (f (seeds.primCoordAt 1 h1d y).1)
            (seeds.primCoordAt 1 h1d y).2).2⟩ := by
    rw [seeds.levelCoordEquiv_one, seeds.levelOneCoordEquiv_apply,
      ← seeds.primCoordAt_one h1d y, seeds.primOneToCoordOneEquiv_apply]
  have h1 := (hlc x').symm.trans (Equiv.apply_symm_apply _ _)
  have hu' : (seeds.primCoordAt 1 h1d x').1 = u₁ := congrArg TreeSchedule.LevelCoord.node h1
  have hfp : FeistelPerm.feistelPair (f u₁) (seeds.primCoordAt 1 h1d x').2 = (pL, pR) := by
    rw [← hu']
    exact Prod.ext (congrArg TreeSchedule.LevelCoord.id h1)
      (congrArg TreeSchedule.LevelCoord.quot h1)
  have hinv : (seeds.primCoordAt 1 h1d x').2 = FeistelPerm.feistelPair (f u₁) (pL, pR) := by
    rw [← hfp, FeistelPerm.feistelPair_feistelPair]
  have hcx := hlc x
  rw [hp] at hcx
  have hcid : c₁.id = (FeistelPerm.feistelPair (f u₁) (pL, pR)).1 :=
    congrArg TreeSchedule.LevelCoord.id hcx
  have hcq : c₁.quot = (FeistelPerm.feistelPair (f u₁) (pL, pR)).2 :=
    congrArg TreeSchedule.LevelCoord.quot hcx
  exact ⟨(congrArg (fun q => q.1.val) hinv).trans (congrArg Fin.val hcid.symm),
    (congrArg (fun q => q.2.val) hinv).trans (congrArg Fin.val hcq.symm)⟩

private noncomputable def ppCoordAt {P : TreeSchedule} (seeds : P.SeedAssignment)
    (x : Fin P.paddedUniv) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ P.depth) : LevelCoordWord :=
  let c := seeds.levelCoordEquiv m h1 hm x
  ⟨c.node.val, c.id.val, c.quot.val⟩

private theorem ppCoordAt_congr {P : TreeSchedule} (seeds : P.SeedAssignment)
    (x : Fin P.paddedUniv) {m₁ m₂ : ℕ} (he : m₁ = m₂) (h1 : 1 ≤ m₁) (hm : m₁ ≤ P.depth)
    (h1' : 1 ≤ m₂) (hm' : m₂ ≤ P.depth) :
    ppCoordAt seeds x m₁ h1 hm = ppCoordAt seeds x m₂ h1' hm' := by
  subst he
  rfl

section PathSpecs
variable {U V n R p_min q_min p_max q_max w base : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Canonical `TreeMemRep`-free specification for `routeToCoordOneProg` under `PrePassLvl1Key`
(`cost ≤ 96 + maxEdgeCost P`, scratch-only frame, preserving every bitstream slice). -/
theorem routeToCoordOne_spec {seeds : (canonicalSchedule h).SeedAssignment}
    {a : PrePassArgs} {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem) (x : Fin (canonicalSchedule h).paddedUniv)
    (hkey : PrePassLvl1Key h w seeds a x) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c₁ := seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    RouteToCoordOnePre w (routeZeroEnvOf tl, a) s ∧
    Memory.FramedTriple w s (routeToCoordOneProg (routeZeroEnvOf tl, a))
      (96 + maxEdgeCost P) (Set.Ico base (base + scratchWords P w)) fun res s' =>
        SeedsCoordPost h w base seeds s ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩ res s' ∧
        ∀ off wd, readBitsAt tl.mm.streamBase off wd w s'.mem =
          readBitsAt tl.mm.streamBase off wd w s.mem := by
  intro P tl c₁
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hw2 := (canonical_preForest_ctx h hU).two_le_w
  have he0 := edgeCost_le_maxEdgeCost P (Nat.zero_lt_two.trans_le P.two_le_depth)
  rcases hkey with ⟨hfitU, hpk⟩ | ⟨htag, hsr, hkA, hkB⟩
  · have hne : a.keyTag ≠ 2 := by rcases hpk with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
    have hs0 : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
        extractNodeSeed P 0 tl.mm.streamBase (seedBaseOffOf P 0) P.cap w s.mem := by
      rw [← hsd.seeds_eq]
      dsimp only [extractAllSeeds, seedNodeBitOff, seedLevelBaseOff]
      rw [ite_eq_left rfl, Nat.zero_mul, Nat.add_zero]
    have hs1 : ∀ u : Fin (P.numNodes 1), seeds.seed 1 h1d u =
        extractNodeSeed P 1 tl.mm.streamBase
          (seedBaseOffOf P 1 + u.val * P.nodeHashSeedBits 1) P.cap w s.mem := fun _ => by
      rw [← hsd.seeds_eq]
      rfl
    obtain ⟨hp, hft⟩ := routeKeyToCoordOne_raw_spec hfitU hfr hwf hsd.clmulRep hsd.descRep
      hs0 hs1 x hpk
    obtain ⟨_, s₁, _, hs₁, heq, _, hres, hfr', hwf', hrdy', _, _⟩ := hft.exists_eq
    have hsw := (clientState_width w _ s).trans hs₁
    have hbits := readBitsAt_eq_of_below_stream (sb := tl.mm.streamBase) hft
      (Nat.le_add_right _ _) ((congrArg Memory.State.frontier hsw).trans hfr')
    rw [hsw] at hbits
    refine ⟨⟨hw2, fun h2 => absurd h2 hne, fun _ => hp⟩, ?_⟩
    dsimp only [routeToCoordOneProg]
    rw [ite_eq_right hne]
    exact heq.mono (Nat.add_le_add_left he0 96) fun _ _ ⟨hr, ht⟩ =>
      hr ▸ ht ▸ ⟨⟨hres, hfr', hwf', hsd.congr hrdy'.htab fun o wd _ => hbits o wd⟩, hbits⟩
  · rcases hp : (seeds.primCoordAt 1 h1d x).2 with ⟨pL, pR⟩
    let x' := (seeds.levelCoordEquiv 1 le_rfl h1d).symm ⟨seeds.nodeAt 1 h1d x, pL, pR⟩
    obtain ⟨hxl, hxr⟩ := primOne_inv_eq seeds x hp
    obtain ⟨hcp_p, hcp_ft⟩ := coordToPrimAt_seeds_spec hU hfr hwf hsd le_rfl h1d x'
    have hx' : seeds.levelCoordEquiv 1 le_rfl h1d x' = ⟨seeds.nodeAt 1 h1d x, pL, pR⟩ :=
      Equiv.apply_symm_apply _ _
    rw [hx'] at hcp_p hcp_ft
    obtain ⟨r₁, s₁, _, hs₁, hcp_eq, _, hpost⟩ := hcp_ft.exists_eq
    have hsw := (clientState_width w _ s).trans hs₁
    have hbits := readBitsAt_eq_of_below_stream (sb := tl.mm.streamBase) hcp_ft
      (Nat.le_add_right _ _) ((congrArg Memory.State.frontier hsw).trans hpost.frontier_eq)
    rw [hsw] at hbits
    have hkA' : a.keyA = pL.val := by rwa [hp] at hkA
    have hkB' : a.keyB = pR.val := by rwa [hp] at hkB
    refine ⟨⟨hw2, fun _ => by
        dsimp only [routeZeroEnvOf]
        rwa [hsr, hkA', hkB'], fun hn => absurd htag hn⟩, ?_⟩
    dsimp only [routeToCoordOneProg, routeZeroEnvOf]
    rw [ite_eq_left htag, hsr, hkA', hkB']
    refine .mono ?_
      (show 96 + idCompressorCostBound P (0 + 1) P.cap + 0 ≤ 96 + maxEdgeCost P by omega)
      fun _ _ q => q
    refine hcp_eq.call_eq (c₂ := 0) subset_rfl (.pure ⟨⟨?_, hpost.frontier_eq, hpost.wf,
      hpost.ready⟩, hbits⟩)
    rw [hpost.result_eq]
    dsimp only [c₁]
    rw [hxl, hxr, seeds.levelCoordEquiv_node le_rfl h1d x]

private theorem writePathField_raw {m fld val : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hm : m ≤ (canonicalSchedule h).depth) (hfld : fld < 4)
    (hval : val < 2 ^ descFieldBits (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ns := nodeSubEnvOf tl
    let S := Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
    let prog := writeWorkPathFieldGenProg (⟨ns, m, fld⟩, val)
    WorkPathFieldPre w ⟨ns, m, fld⟩ s ∧
    ∃ s', ppSt s prog = s' ∧
      Memory.FramedTriple w s prog 4 S (fun r t => r = () ∧ t = s') ∧
      Memory.Modifies S s s' ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      readBitsAt tl.mm.streamBase (workPathBitOff ns m fld) (descFieldBits P) w s'.mem = val ∧
      (∀ j f, f < 4 → (m ≠ j ∨ fld ≠ f) →
        readBitsAt tl.mm.streamBase (workPathBitOff ns j f) (descFieldBits P) w s'.mem =
          readBitsAt tl.mm.streamBase (workPathBitOff ns j f) (descFieldBits P) w s.mem) ∧
      PathOnlyFrame h w base s.mem s'.mem := by
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hlo, hhi, _⟩ := workPathBitOff_bounds h w base hm hfld
  obtain ⟨hpre, hft⟩ := writeWorkPathField_spec hU hfr hwf hm hfld val
  obtain ⟨⟨⟩, s', _, hs', heq, hmod, rfl⟩ := hft.exists_eq
  exact ⟨hpre, _, hs', heq, hmod, rfl, hwf.writeBitsAt hfbw val,
    readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ hf hne => readBitsAt_writeBitsAt_of_disjoint (hfb1.trans hfbw)
      (workPathBitOff_disjoint (nodeSubEnvOf (canonicalTreeLayout h w base)) hfld hf hne) _ _,
    fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint (hfb1.trans hfbw)
      (hd.symm.imp hhi.trans (·.trans hlo)) _ _⟩

private theorem writePathPair_spec {m : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {s : Memory.State} (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hsd : SeedsAndDescReady h w base seeds s.mem)
    (x : Fin (canonicalSchedule h).paddedUniv) (h1 : 1 ≤ m) (hm : m ≤ (canonicalSchedule h).depth)
    (hpath : InsPathOk h w base seeds x (m - 1) s.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cm := seeds.levelCoordEquiv m h1 hm x
    let arg := (nodeSubEnvOf tl, (m, (cm.node.val, cm.id.val)))
    WritePathPairPre w arg s ∧
    Memory.FramedTriple w s (writePathPairProg arg) 8
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        SeedsAndDescReady h w base seeds t.mem ∧ InsPathOk h w base seeds x m t.mem ∧
        PathOnlyFrame h w base s.mem t.mem := by
  intro P tl cm arg
  have hfr_f := canonical_forest_frontier hfr
  obtain ⟨hid_lt, _, hu_lt⟩ := canonical_coord_lt_descFieldBits h h1 hm cm
  obtain ⟨hp0, s₁, hs₁, heq0, hmod0, hfr0, hwf0, hrd0, hd0, hpf0⟩ :=
    writePathField_raw hU hfr_f hwf hm (fld := 0) (by decide) hu_lt
  obtain ⟨hp1, s₂, _, heq1, hmod1, hfr1, hwf1, hrd1, hd1, hpf1⟩ :=
    writePathField_raw hU (hfr_f.trans_eq hfr0.symm) hwf0 hm (fld := 1) (by decide) hid_lt
  have hpf : PathOnlyFrame h w base s.mem s₂.mem := fun o wd hd =>
    (hpf1 o wd hd).trans (hpf0 o wd hd)
  have halt : altSeedRegionOffOf P ≤ workPathOffOf P :=
    (canonical_harvestItemBounds h w base).alt_le_wth.trans (Nat.le_add_right _ _)
  have hsd' := hsd.congr (clmul_of_stream_modifies hU hfr hsd.clmulRep (hmod0.trans hmod1))
    fun o wd hu => hpf o wd (Or.inl (hu.trans halt))
  refine ⟨⟨(canonical_preForest_ctx h hU).two_le_w, hp0, ?_⟩, ?_⟩
  · rw [hs₁]
    exact hp1
  · refine heq0.call_eq (c₂ := 4) subset_rfl ?_
    refine heq1.call_eq_tail subset_rfl ?_
    refine ⟨hfr1.trans hfr0, hwf1, hsd', fun j h1j hj hjm => ?_, hpf⟩
    rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
    · obtain ⟨hu, hi⟩ := hpath j h1j hj (by omega)
      exact ⟨(hd1 j 0 (by decide) (Or.inl hlt.ne')).trans
          ((hd0 j 0 (by decide) (Or.inl hlt.ne')).trans hu),
        (hd1 j 1 (by decide) (Or.inl hlt.ne')).trans
          ((hd0 j 1 (by decide) (Or.inl hlt.ne')).trans hi)⟩
    · exact ⟨(hd1 _ 0 (by decide) (Or.inr Nat.one_ne_zero)).trans
        (hrd0.trans (congrArg Fin.val (seeds.levelCoordEquiv_node h1 hm x))), hrd1⟩

private def recPathInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment) (x : Fin (canonicalSchedule h).paddedUniv)
    (s₀ : Memory.State) (k : ℕ) (acc : LevelCoordWord × LevelCoordWord) (t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧ SeedsAndDescReady h w base seeds t.mem ∧
  (∀ hk : k + 1 ≤ (canonicalSchedule h).depth,
    acc.1 = ppCoordAt seeds x (k + 1) (Nat.succ_pos k) hk) ∧
  (ℓ₀ ≤ k + 1 → acc.2 = ppCoordAt seeds x ℓ₀ h1₀ hℓ₀) ∧
  InsPathOk h w base seeds x (k + 1) t.mem ∧ PathOnlyFrame h w base s₀.mem t.mem

private theorem recordPathStep_spec {ℓ₀ k : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {s₀ t : Memory.State} {cur saved : LevelCoordWord} (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier) (h1₀ : 1 ≤ ℓ₀)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (x : Fin (canonicalSchedule h).paddedUniv)
    (hk : k < (canonicalSchedule h).depth - 1)
    (hI : recPathInv h w base ℓ₀ h1₀ hℓ₀ seeds x s₀ k (cur, saved) t) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := (((subQueryEnvOf tl, ℓ₀), k), (cur, saved))
    RecordPathStepPre w inp t ∧
    Memory.FramedTriple w t (recordPathStepProg inp) (maxEdgeCost P + 104) (queryModSet h w base)
      (recPathInv h w base ℓ₀ h1₀ hℓ₀ seeds x s₀ (k + 1)) := by
  intro P tl inp
  obtain ⟨hfr_t, hwf_t, hsd_t, hcur, hsav, hpath, hpf⟩ := hI
  have hm : k + 1 < P.depth := Nat.add_lt_of_lt_sub hk
  have h1m : 1 ≤ k + 1 := Nat.succ_pos k
  have hfr' := hfr.trans_eq hfr_t.symm
  let cm := seeds.levelCoordEquiv (k + 1) h1m hm.le x
  obtain ⟨hst_p, hst_ft⟩ := stepGlobalCoordFwd_seeds_spec hU hfr' hwf_t hsd_t h1m hm cm
  have hnext : seeds.stepCoordEquiv h1m hm cm =
      seeds.levelCoordEquiv (k + 1 + 1) (Nat.succ_pos _) hm x := by
    rw [seeds.levelCoordEquiv_succ h1m hm, Equiv.trans_apply]
  obtain ⟨r₁, s₁, hr₁, hs₁, hst_eq, _, hpost⟩ := hst_ft.exists_eq
  have hsw := (clientState_width w _ t).trans hs₁
  have hbits := readBitsAt_eq_of_below_stream (sb := tl.mm.streamBase) hst_ft
    (Nat.le_add_right _ _) ((congrArg Memory.State.frontier hsw).trans hpost.frontier_eq)
  rw [hsw] at hbits
  have hr₁_eq : r₁ = ppCoordAt seeds x (k + 1 + 1) (Nat.succ_pos _) hm := by
    rw [hpost.result_eq, hnext]
    rfl
  have hpath₁ : InsPathOk h w base seeds x (k + 1 + 1 - 1) s₁.mem := fun j h1j hj hjm =>
    let ⟨hu, hi⟩ := hpath j h1j hj (by omega)
    ⟨(hbits _ _).trans hu, (hbits _ _).trans hi⟩
  obtain ⟨hwp_p, hwp_ft⟩ := writePathPair_spec hU (hfr'.trans_eq hpost.frontier_eq.symm)
    hpost.wf hpost.ready x (Nat.succ_pos (k + 1)) hm hpath₁
  have hcur_eq : cur = ⟨cm.node.val, cm.id.val, cm.quot.val⟩ := hcur hm.le
  obtain ⟨_, _, hfd, _, _⟩ := canonical_rootCount_bounds (base := 0) h hU ⟨0, P.numNodes_pos 1⟩
  have hfit : Fits w (k + 1 + 1) := (show k + 1 + 1 ≤ P.depth + 1 by omega).trans_lt hfd
  have he := edgeCost_le_maxEdgeCost P hm
  refine ⟨⟨hfit, ?_, ?_⟩, ?_⟩
  · rw [hcur_eq]
    exact hst_p
  · dsimp only [inp, subQueryEnvOf, ppRes, ppSt]
    rw [hcur_eq, show (⟨nodeSubEnvOf tl, dfsExtraOf tl⟩ : SubQueryEnv).descEnv = descEnvOf tl
      from rfl, hr₁, hs₁, hr₁_eq]
    exact hwp_p
  · dsimp only [recordPathStepProg, inp, subQueryEnvOf]
    rw [hcur_eq]
    refine .mono ?_
      (show 96 + (routerRoundCostBound P (k + 1) P.cap +
        idCompressorCostBound P (k + 1 + 1) P.cap) + (8 + 0) ≤ maxEdgeCost P + 104 by omega)
      fun _ _ q => q
    refine hst_eq.call_eq (c₂ := 8 + 0) Set.subset_union_left ?_
    rw [hr₁_eq]
    refine hwp_ft.call (c₂ := 0) Set.subset_union_right
      fun _ s₂ ⟨hfr₂, hwf₂, hsd₂, hp₂, hpf₂⟩ _ => ?_
    have hpf' : PathOnlyFrame h w base s₀.mem s₂.mem := fun o wd hd =>
      (hpf₂ o wd hd).trans ((hbits o wd).trans (hpf o wd hd))
    by_cases heq : k + 1 + 1 = ℓ₀
    · rw [ite_eq_left heq]
      exact .pure ⟨hfr₂.trans (hpost.frontier_eq.trans hfr_t), hwf₂, hsd₂, fun _ => rfl,
        fun _ => ppCoordAt_congr seeds x heq _ _ _ _, hp₂, hpf'⟩
    · rw [ite_eq_right heq]
      exact .pure ⟨hfr₂.trans (hpost.frontier_eq.trans hfr_t), hwf₂, hsd₂, fun _ => rfl,
        fun hle => hsav (by omega), hp₂, hpf'⟩

/-- Canonical `TreeMemRep`-free specification for `recordPathFromCoordOneProg` (`1 ≤ ℓ₀ ≤ depth`,
`cost ≤ 8 + (maxEdgeCost P + 104) * (depth - 1)`, frame `Ops.queryModSet`). -/
theorem recordPathFromCoordOne_spec {ℓ₀ : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {s : Memory.State} (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (x : Fin (canonicalSchedule h).paddedUniv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let c₁ := seeds.levelCoordEquiv 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x
    let c₀ := seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x
    let arg := ((subQueryEnvOf tl, ℓ₀), (⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩ : LevelCoordWord))
    RecordPathFromCoordOnePre w arg s ∧
    Memory.FramedTriple w s (recordPathFromCoordOneProg arg)
      (8 + (maxEdgeCost P + 104) * (P.depth - 1)) (queryModSet h w base) fun res s' =>
        SeedsCoordPost h w base seeds s ⟨c₀.node.val, c₀.id.val, c₀.quot.val⟩ res s' ∧
        InsPathOk h w base seeds x P.depth s'.mem ∧ PathOnlyFrame h w base s.mem s'.mem := by
  intro P tl c₁ c₀ arg
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hwp_p, hwp_ft⟩ := writePathPair_spec hU hfr hwf hsd x le_rfl h1d
    (InsPathOk.zero h seeds x s.mem)
  obtain ⟨⟨⟩, s₁, _, hs₁, hwp_eq, _, hfr₁, hwf₁, hsd₁, hp₁, hpf₁⟩ := hwp_ft.exists_eq
  let w₁ : LevelCoordWord := ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := recordPathStepProg)
    (bodySafe := RecordPathStepPre) (env := (subQueryEnvOf tl, ℓ₀)) (n := P.depth - 1)
    (init := (w₁, w₁)) (s := s₁)
    (Q := fun out s' => SeedsCoordPost h w base seeds s ⟨c₀.node.val, c₀.id.val, c₀.quot.val⟩
      out.2 s' ∧ InsPathOk h w base seeds x P.depth s'.mem ∧ PathOnlyFrame h w base s.mem s'.mem)
    (recPathInv h w base ℓ₀ h1₀ hℓ₀ seeds x s)
    ⟨hfr₁, hwf₁, hsd₁, fun _ => rfl,
      fun hle => ppCoordAt_congr seeds x (by omega) le_rfl h1d h1₀ hℓ₀, hp₁, hpf₁⟩
    (fun k hk ⟨cur, saved⟩ t hI _ => recordPathStep_spec hU hfr h1₀ hℓ₀ x hk hI)
    (fun _ _ ⟨hfr', hwf', hsd', _, hsav, hp', hpf'⟩ _ =>
      ⟨⟨hsav (hℓ₀.trans_eq (Nat.sub_add_cancel h1d).symm), hfr', hwf', hsd'⟩,
        fun j h1j hj hjm => hp' j h1j hj (hjm.trans_eq (Nat.sub_add_cancel h1d).symm), hpf'⟩)
  refine ⟨⟨(canonical_preForest_ctx h hU).two_le_w, h1d, hwp_p, ?_⟩,
    hwp_eq.call_eq Set.subset_union_right (hloop.call (c₂ := 0) subset_rfl fun out _ hq _ =>
      .pure (a := out.2) hq)⟩
  dsimp only [arg, subQueryEnvOf, ppSt]
  rw [hs₁]
  exact hsafe

private def recAncInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (s₀ : Memory.State) (k acc : ℕ) (t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  (1 ≤ k → acc = (P.ancestorAt h1₀ u₀).val) ∧
  (∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀, m ≤ k →
    readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0) (descFieldBits P) w t.mem =
      (P.ancestorAt hm u₀).val) ∧
  PathOnlyFrame h w base s₀.mem t.mem

private theorem recordAncStep_spec {ℓ₀ k acc : ℕ} {s₀ t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (hk : k < ℓ₀)
    (hI : recAncInv h w base ℓ₀ h1₀ u₀ s₀ k acc t) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := (((nodeSubEnvOf tl, (u₀.val, P.cumBranchBits ℓ₀)), k), acc)
    RecordAncStepPre w inp t ∧
    Memory.FramedTriple w t (recordAncStepProg inp) 52
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (recAncInv h w base ℓ₀ h1₀ u₀ s₀ (k + 1)) := by
  intro P tl inp
  obtain ⟨hfr_t, hwf_t, hacc, hwp, hpf⟩ := hI
  have hm : k + 1 ≤ ℓ₀ := hk
  have hmd : k + 1 ≤ P.depth := hm.trans hℓ₀
  have hfr' := hfr.trans_eq hfr_t.symm
  obtain ⟨hds, hsa, _, _⟩ := seedRegion_le_waitRegion P
  have hd_wp : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ workPathOffOf P :=
    hds.trans (hsa.trans
      ((canonical_harvestItemBounds h w base).alt_le_wth.trans (Nat.le_add_right _ _)))
  have hdesc_t := hdesc.congr fun o _ hu => hpf o _ (Or.inl (hu.trans hd_wp))
  obtain ⟨hd_p, hd_ft⟩ := prePass_readDesc_canonical hU hfr' hdesc_t hmd
  obtain ⟨_, _, hr_d, hs_d, hd_eq, _, rfl, rfl⟩ := hd_ft.exists_eq
  let uM := P.ancestorAt hm u₀
  have hsh : u₀.val >>> (P.cumBranchBits ℓ₀ - P.cumBranchBits (k + 1)) = uM.val := by
    rw [Nat.shiftRight_eq_div_pow, ← P.ancestorAt_val hm u₀]
  obtain ⟨_, _, hu_lt⟩ := canonical_coord_lt_descFieldBits h (Nat.succ_pos k) hmd
    ⟨uM, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.quotUniv_pos (k + 1)⟩⟩
  obtain ⟨hw_p, s₁, _, hw_eq, _, hfr₁, hwf₁, hrd₁, hdisj₁, hpf₁⟩ :=
    writePathField_raw hU (canonical_forest_frontier hfr') hwf_t hmd (fld := 0) (by decide) hu_lt
  obtain ⟨_, _, hfd, _, _⟩ := canonical_rootCount_bounds (base := 0) h hU ⟨0, P.numNodes_pos 1⟩
  have hfit : Fits w (k + 1) := (hmd.trans (Nat.le_succ _)).trans_lt hfd
  refine ⟨⟨hfit, hd_p, ?_⟩, ?_⟩
  · dsimp only [inp, nodeSubEnvOf, innerParamsOf, ppRes, ppSt]
    rw [show tl.mm.w = w from rfl, hr_d, hs_d]
    exact ⟨P.cumBranchBits_mono hm, hw_p⟩
  · dsimp only [recordAncStepProg, inp, nodeSubEnvOf, innerParamsOf]
    refine hd_eq.call_eq (c₂ := 4) (Set.empty_subset _) ?_
    dsimp only
    rw [hsh]
    refine hw_eq.call_eq (c₂ := 0) subset_rfl ?_
    have hwp' : ∀ m, 1 ≤ m → ∀ hm' : m ≤ ℓ₀, m ≤ k + 1 →
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0) (descFieldBits P) w
          s₁.mem = (P.ancestorAt hm' u₀).val := fun m h1m hm' hmk => by
      rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
      · exact (hdisj₁ m 0 (by decide) (Or.inl hlt.ne')).trans (hwp m h1m hm' (by omega))
      · exact hrd₁
    have hpf' : PathOnlyFrame h w base s₀.mem s₁.mem := fun o wd hd =>
      (hpf₁ o wd hd).trans (hpf o wd hd)
    by_cases hk1 : k + 1 = 1
    · rw [ite_eq_left hk1]
      have hk0 : k = 0 := by omega
      subst hk0
      exact .pure ⟨hfr₁.trans hfr_t, hwf₁, fun _ => rfl, hwp', hpf'⟩
    · rw [ite_eq_right hk1]
      exact .pure ⟨hfr₁.trans hfr_t, hwf₁, fun _ => hacc (by omega), hwp', hpf'⟩

/-- Canonical `LevelDescTableRep`-only specification for `recordAncNodesProg` (`1 ≤ ℓ₀ ≤ depth`,
`cost ≤ 48 + 52 * ℓ₀`, pre-forest bitstream frame, no `ClmulTabRep` or `V` bound required). -/
theorem recordAncNodes_spec {ℓ₀ : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg := (nodeSubEnvOf tl, (ℓ₀, u₀.val))
    RecordAncNodesPre w arg s ∧
    Memory.FramedTriple w s (recordAncNodesProg arg) (48 + 52 * ℓ₀)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun res s' =>
        res = (P.ancestorAt h1₀ u₀).val ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        (∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀,
          readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0) (descFieldBits P) w
            s'.mem = (P.ancestorAt hm u₀).val) ∧
        PathOnlyFrame h w base s.mem s'.mem := by
  intro P tl arg
  obtain ⟨hd_p, hd_ft⟩ := prePass_readDesc_canonical hU hfr hdesc hℓ₀
  obtain ⟨_, _, hr_d, hs_d, hd_eq, _, rfl, ht_d⟩ := hd_ft.exists_eq
  rw [ht_d] at hs_d hd_eq
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := recordAncStepProg)
    (bodySafe := RecordAncStepPre) (env := (nodeSubEnvOf tl, (u₀.val, P.cumBranchBits ℓ₀)))
    (n := ℓ₀) (init := 0) (s := s)
    (Q := fun res s' => res = (P.ancestorAt h1₀ u₀).val ∧ s'.frontier = s.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ m, 1 ≤ m → ∀ hm : m ≤ ℓ₀,
        readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) m 0) (descFieldBits P) w
          s'.mem = (P.ancestorAt hm u₀).val) ∧
      PathOnlyFrame h w base s.mem s'.mem)
    (recAncInv h w base ℓ₀ h1₀ u₀ s)
    ⟨rfl, hwf, fun h1 => absurd h1 (by decide), fun _ h1 _ h0 => by omega, fun _ _ _ => rfl⟩
    (fun k hk acc t hI _ => recordAncStep_spec hU hfr hdesc h1₀ hℓ₀ u₀ hk hI)
    (fun _ _ ⟨hfr', hwf', hacc, hwp, hpf⟩ _ =>
      ⟨hacc h1₀, hfr', hwf', fun m h1m hm => hwp m h1m hm hm, hpf⟩)
  refine ⟨⟨hd_p, ?_⟩, hd_eq.call_eq (Set.empty_subset _) hloop⟩
  dsimp only [arg, nodeSubEnvOf, innerParamsOf, ppRes, ppSt]
  rw [show tl.mm.w = w from rfl, hr_d, hs_d]
  exact hsafe

end PathSpecs

/-! ## Section 4: Read-Only Level-`1` Deletion-Value Probe (`probeDelValLvl1Prog`) -/

/-- `73`-word argument record for `probeDelValLvl1Prog` (`QueryCoordOneEnv` [58] + `RootPoolEnv`
[10] + 5 scalars). -/
structure ProbeDelValArgs where
  /-- Level-`1` coordinate query environment (`queryCoordOneEnvOf tl`). -/
  co : QueryCoordOneEnv
  /-- Shared root value-pool environment (`rootPoolEnv tl.fe`, supplied by `dec.pool`). -/
  pe : RootPoolEnv
  /-- Base bit offset of the staged `workPath` stack (`workPathOffOf P`). -/
  wpOff : ℕ
  /-- Level-`1` root node index `u₁.val`. -/
  u1 : ℕ
  /-- Level-`1` ID of the deletion target `z`. -/
  delId1 : ℕ
  /-- Leaf node index of the deletion target `z`. -/
  delLeaf : ℕ
  /-- Leaf-level ID of the deletion target `z`. -/
  delId : ℕ
  deriving DecidableEq

/-- Faithful `73`-word register encoding of `ProbeDelValArgs`. -/
word_enc_structure encProbeDelValArgs : ProbeDelValArgs where
  co : encQueryCoordOneEnv, pe : encRootPoolEnv, wpOff : wordWords, u1 : wordWords,
  delId1 : wordWords, delLeaf : wordWords, delId : wordWords
instance : WordEncoding ProbeDelValArgs := ⟨73, encProbeDelValArgs⟩

private def probeRootProg (a : ProbeDelValArgs) : Memory.Prog (ℕ × ℕ) := do
  let se ← mkRootSliceEnvGenProg (a.co.fe, a.u1)
  let lk ← btreeLookupGenProg (se, a.delId1)
  if lk.1 = 1 then do
    let v ← poolReadValGenProg (a.pe, (a.u1, lk.2))
    pure (1, v)
  else pure (0, 0)

private def ProbeRootPre (w : ℕ) (a : ProbeDelValArgs) (s : Memory.State) : Prop :=
  let pS := mkRootSliceEnvGenProg (a.co.fe, a.u1)
  let s₁ := ppSt s pS
  let pB := btreeLookupGenProg (ppRes s pS, a.delId1)
  2 ≤ w ∧ MkRootSliceEnvPre w (a.co.fe, a.u1) s ∧ BTreeQueryPre w (ppRes s pS, a.delId1) s₁ ∧
  ((ppRes s₁ pB).1 = 1 → PoolPointPre w (a.pe, (a.u1, (ppRes s₁ pB).2)) (ppSt s₁ pB))

private theorem realizesBounded_probeRoot :
    RealizesBounded .exact probeRootProg encode encode ProbeRootPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootSliceEnvGen, realizesBounded_btreeLookupGen,
    realizesBounded_poolReadValGen]
  all_goals
    obtain ⟨hw2, hse, hbt, hpv⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hse | exact hbt | exact hpv (by assumption) | wram_omega

private def probeInnerStepProg : ((NodeSubEnv × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((ns, wpOff), k), (found, acc)) => do
    let j := k + 2
    let wp : BitAccess := ⟨ns.ip.streamBase, wpOff, ns.ip.descFieldBits, ns.ip.w⟩
    let uJ ← readWorkPathNarrowProg (wp, (j, 0))
    if found = 0 then do
      let idJ ← readWorkPathNarrowProg (wp, (j, 1))
      let ie ← buildNodeInnerEnvGenProg (((ns.ip, sub3ParamsOfSub ns), j), uJ)
      let (hit, qv) ← innerQueryGenProg (ie, idJ)
      if hit = 1 then pure (1, qv.2) else pure (0, acc)
    else pure (found, acc)

private def ProbeInnerStepPre (w : ℕ) :
    ((NodeSubEnv × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((ns, wpOff), k), (found, _)), s =>
    let j := k + 2
    let wp : BitAccess := ⟨ns.ip.streamBase, wpOff, ns.ip.descFieldBits, ns.ip.w⟩
    let pU := readWorkPathNarrowProg (wp, (j, 0))
    let s₁ := ppSt s pU
    let pI := readWorkPathNarrowProg (wp, (j, 1))
    let s₂ := ppSt s₁ pI
    let pE := buildNodeInnerEnvGenProg (((ns.ip, sub3ParamsOfSub ns), j), ppRes s pU)
    Fits w j ∧ ReadWorkPathNarrowPre w wp j 0 s ∧
    (found = 0 →
      ReadWorkPathNarrowPre w wp j 1 s₁ ∧
      BuildNodeInnerEnvPre w (((ns.ip, sub3ParamsOfSub ns), j), ppRes s pU) s₂ ∧
      InnerQueryPre w (ppRes s₂ pE, ppRes s₁ pI) (ppSt s₂ pE))

private theorem realizesBounded_probeInnerStep :
    RealizesBounded .exact probeInnerStepProg encode encode ProbeInnerStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readWorkPathNarrow, realizesBounded_buildNodeInnerEnvGen,
    realizesBounded_innerQueryGen]
  all_goals
    rcases d with ⟨⟨⟨ns, wpOff⟩, k⟩, ⟨found, acc⟩⟩
    obtain ⟨hfit, hu, hrest⟩ := h
    first
    | exact hu | wram_omega
    | (obtain ⟨hi, he, hq⟩ := hrest (by assumption)
       first | exact hi | exact he | exact hq)

private def probeLeafProg (a : ProbeDelValArgs) : Memory.Prog ℕ := do
  let ls := a.co.sub.ns.ls
  let sp := a.co.sub.ns.sp
  let sh ← readLeafHdrProg (ls, a.delLeaf)
  let lkp ← minimapLookupHeaderGenProg (ls.mm, (sh.2, a.delId))
  let sOff := ls.leafSlotsBaseOff + (a.delLeaf * ls.mm.nLeaf + lkp.slot) * sp.memBits
  let ml ← readLeafSlotGenProg ⟨ls.mm.streamBase, sOff, sp.memBits, ls.mm.w⟩
  let qv ← unpackLeafSpilloverGenProg (sp, ⟨lkp.spill, ml.1, ml.2⟩)
  pure qv.2

private def ProbeLeafPre (w : ℕ) (a : ProbeDelValArgs) (s : Memory.State) : Prop :=
  let ls := a.co.sub.ns.ls
  let sp := a.co.sub.ns.sp
  let pH := readLeafHdrProg (ls, a.delLeaf)
  let s₁ := ppSt s pH
  let pLk := minimapLookupHeaderGenProg (ls.mm, ((ppRes s pH).2, a.delId))
  let lkp := ppRes s₁ pLk
  let s₂ := ppSt s₁ pLk
  let lin := a.delLeaf * ls.mm.nLeaf + lkp.slot
  let sOff := ls.leafSlotsBaseOff + lin * sp.memBits
  let pSl := readLeafSlotGenProg ⟨ls.mm.streamBase, sOff, sp.memBits, ls.mm.w⟩
  let ml := ppRes s₂ pSl
  ReadLeafHdrPre w (ls, a.delLeaf) s ∧
  MinimapLookupHeaderPre w (ls.mm, ((ppRes s pH).2, a.delId)) s₁ ∧
  Fits w lin ∧ Fits w sOff ∧
  LeafSlotPre w ⟨ls.mm.streamBase, sOff, sp.memBits, ls.mm.w⟩ s₂ ∧
  UnpackLeafSpilloverPre w (sp, ⟨lkp.spill, ml.1, ml.2⟩) (ppSt s₂ pSl)

private theorem realizesBounded_probeLeaf :
    RealizesBounded .exact probeLeafProg encode encode ProbeLeafPre (fun _ _ => 0) := by
  realize [realizesBounded_readLeafHdr, realizesBounded_minimapLookupHeaderGen,
    realizesBounded_readLeafSlotGen, realizesBounded_unpackLeafSpilloverGen]
  all_goals
    obtain ⟨hh, hlk, hfl, hfs, hsl, hun⟩ := h
    dsimp only [ppRes, ppSt] at hfl hfs
    first | exact hh | exact hlk | exact hsl | exact hun | wram_omega

/-- Non-exposed zero-write level-`1` deletion-value probe (`cost ≤ 284 + 58 * (depth - 2)`, frame
`∅`, no `workTmpHdrOffOf` write): searches root `a.u1`, inner levels `2 ≤ j < depth` along
`workPath`, and (only when `found = 0`) leaf `a.delLeaf`. -/
def probeDelValLvl1Prog (a : ProbeDelValArgs) : Memory.Prog ℕ := do
  let r0 ← probeRootProg a
  let r1 ← forRangeFoldProg probeInnerStepProg (a.co.sub.ns, a.wpOff)
    (a.co.sub.ns.ls.depth - 2) r0
  if r1.1 = 0 then probeLeafProg a else pure r1.2

/-- Non-exposed safety domain for `probeDelValLvl1Prog`, discharged by `probeDelValLvl1_spec`. -/
def ProbeDelValLvl1Pre (w : ℕ) (a : ProbeDelValArgs) (s : Memory.State) : Prop :=
  let p0 := probeRootProg a
  let s₁ := ppSt s p0
  let p1 := forRangeFoldProg probeInnerStepProg (a.co.sub.ns, a.wpOff)
    (a.co.sub.ns.ls.depth - 2) (ppRes s p0)
  2 ≤ w ∧ 2 ≤ a.co.sub.ns.ls.depth ∧ ProbeRootPre w a s ∧
  forRangeFoldSafe probeInnerStepProg ProbeInnerStepPre w (a.co.sub.ns, a.wpOff)
    (a.co.sub.ns.ls.depth - 2) (ppRes s p0) s₁ ∧
  ((ppRes s₁ p1).1 = 0 → ProbeLeafPre w a (ppSt s₁ p1))

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `probeDelValLvl1Prog`. -/
theorem realizesBounded_probeDelValLvl1 :
    RealizesBounded .exact probeDelValLvl1Prog encode encode
      ProbeDelValLvl1Pre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_probeInnerStep
    fun ⟨⟨⟨ns, wpOff⟩, k⟩, ⟨_, _⟩⟩ s => one_le_memoryCost_bind_left (by
      obtain ⟨_, hc, _⟩ := readWorkPathNarrow_state_and_cost
        ⟨ns.ip.streamBase, wpOff, ns.ip.descFieldBits, ns.ip.w⟩ (k + 2) 0 s
      omega)
  realize [realizesBounded_probeRoot, hLoop, realizesBounded_probeLeaf]
  all_goals
    obtain ⟨_, hd2, hr, hsafe, hlf⟩ := h
    first | exact hr | exact hsafe | exact hlf (by assumption) | exact hd2

private theorem query_eq_none_of_sl_ne {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S_dom : Finset (Fin P.paddedUniv)} {sl : Fin P.paddedUniv → ℕ}
    {valOf : Fin P.paddedUniv → Fin P.valBound} {j cap : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth}
    {v : Fin (P.numNodes j)} {tbl : StorageTable (P.idBits j) cap (P.quotUniv j) P.valBound}
    {z : Fin P.paddedUniv}
    (hsem : NodeStoreSem seeds S_dom sl valOf h1j hjd v tbl.tableMeta.dom tbl.query)
    (hinj : Set.InjOn (seeds.idAt j h1j hjd) (seeds.activeAt S_dom j hjd v))
    (hza : z ∈ seeds.activeAt S_dom j hjd v) (hne : sl z ≠ j) :
    tbl.query (seeds.idAt j h1j hjd z) = none :=
  Option.not_isSome_iff_eq_none.mp fun his => by
    obtain ⟨x, hxa, hxs, hxi⟩ := hsem.exists_of_mem_dom ((tbl.isSome_query_iff _).mp his)
    exact hne (hinj hxa hza hxi ▸ hxs)

section ProbeSpec
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Bundled canonical preconditions for `probeDelValLvl1_spec`, scoped to `RootSubtreeRep` on
`mem_base` and `RootPoolRep` on `s.mem` with arbitrary `cnts` on `[0, 2 * numNodes 1)`. -/
structure ProbeDelValCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base tc : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (cnts row mem_base : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (z : Fin (canonicalSchedule h).paddedUniv) (s : Memory.State) : Prop where
  /-- Key universe fits weakly in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-universe bound required by `unpackLeafSpillover_framedTriple`. -/
  v_lt : V < 2 ^ w
  /-- Full canonical layout lies below `s.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s.frontier
  /-- Canonical `LevelDesc` table holds in `s.mem`. -/
  desc_rep : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
    (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem
  /-- Shared leaf minimap lookup tables hold in `mem_base`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme mem_base
  /-- Level-`1` root-subtree representation on `coreView h w base mem_base`. -/
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ tc
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w base mem_base)) row
  /-- Shared doubled root value pool representation on `s.mem` (arbitrary `cnts`). -/
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals s.mem
  /-- Active dense count `tc` fits in pool bucket `cnts u₁.val`. -/
  tc_le_cnt : tc ≤ cnts u₁.val
  /-- Pool bucket `u₁.val` agrees with `row` on `[0, tc)`. -/
  row_eq : ∀ i < tc, vals u₁.val i = row i
  /-- `s.mem` agrees with `mem_base` outside `[workPathOffOf P, workRadixArrOffOf P)`. -/
  path_frame : PathOnlyFrame h w base mem_base s.mem
  /-- Full path `(nodeAt j z, idAt j z)` is staged in `workPath` for `1 ≤ j ≤ depth`. -/
  path_ok : InsPathOk h w base seeds z (canonicalSchedule h).depth s.mem
  /-- Semantic agreement of root table `u₁`. -/
  root_sem : NodeStoreSem seeds S_dom sl valOf le_rfl
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
    (st.roots u₁).table.tableMeta.dom (st.roots u₁).table.query
  /-- Semantic agreement of every inner table in `P.InSubtree 1 u₁`. -/
  inner_sem : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree 1 u₁ j v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt h2j) hlt.le v
      (st.inner j h2j hlt v).table.tableMeta.dom (st.inner j h2j hlt v).table.query
  /-- Semantic agreement of every leaf in `P.InSubtree 1 u₁`. -/
  leaf_sem : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree 1 u₁ (canonicalSchedule h).depth v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl v (st.leaves v).dom ((st.leaves v).query scheme)
  /-- Target key `z` is active at root `u₁`. -/
  z_act : z ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  /-- Target key `z`'s storage level lies in `[1, depth]`. -/
  sl_bounds : 1 ≤ sl z ∧ sl z ≤ (canonicalSchedule h).depth
  /-- Per-level ID injectivity on all active keys along `z`'s path (`1 ≤ j < depth`). -/
  id_inj : ∀ (j : ℕ) (h1j : 1 ≤ j) (hjd : j < (canonicalSchedule h).depth),
    Set.InjOn (seeds.idAt j h1j hjd.le)
      (seeds.activeAt S_dom j hjd.le (seeds.nodeAt j hjd.le z))

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base tc : ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {cnts row mem_base : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {z : Fin (canonicalSchedule h).paddedUniv} {s : Memory.State}

private noncomputable abbrev ProbeDelValCtx.pArgs
    (_ : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf z s) :
    ProbeDelValArgs :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let h1d := Nat.one_le_of_lt P.two_le_depth
  ⟨queryCoordOneEnvOf tl, rootPoolEnv tl.fe, workPathOffOf P, u₁.val,
    (seeds.idAt 1 le_rfl h1d z).val, (seeds.nodeAt P.depth le_rfl z).val,
    (seeds.idAt P.depth h1d le_rfl z).val⟩

private abbrev probeFoundAt (slz vz bound : ℕ) (fv : ℕ × ℕ) : Prop :=
  (slz < bound ∧ fv = (1, vz)) ∨ (bound ≤ slz ∧ fv = (0, 0))

private theorem ProbeDelValCtx.sub_anc
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf
      z s) :
    RootSubtreeRep (canonicalSchedule h) w scheme st
      ((canonicalSchedule h).ancestorAt le_rfl u₁) tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
        ((canonicalSchedule h).ancestorAt le_rfl u₁)).get (coreView h w base mem_base)) row := by
  simpa only [TreeSchedule.ancestorAt_refl] using ctx.subtree_rep

private theorem probeRoot_spec
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf
      z s) :
    ProbeRootPre w ctx.pArgs s ∧
    Memory.FramedTriple w s (probeRootProg ctx.pArgs) 268 ∅ fun fv t =>
      t = s ∧ probeFoundAt (sl z) (valOf z).val 2 fv := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let id1 := seeds.idAt 1 le_rfl h1d z
  have hrf := canonical_rootForestEnvValid h ctx.u_le ctx.v_lt.le ctx.frontier_le
  obtain ⟨_, _, hins_le, _, hinj_k, hsl, hqry⟩ :=
    (rootNodeRep_core_iff h ctx.u_le le_rfl u₁ (st.roots u₁) row mem_base
      ctx.subtree_rep.rootNode.seed_eq).mp ctx.subtree_rep.rootNode
  obtain ⟨_, _, hra_fbo⟩ := workPathBitOff_bounds h w base (Nat.zero_le _) (by decide : 0 < 4)
  obtain ⟨_, _, hsl_eq, _⟩ := pool_write_frame hrf.w_eq fun o wd hlo _ =>
    ctx.path_frame o wd (Or.inr (hra_fbo.trans hlo))
  have hsl_rep := validRootSlice_toBTreeSliceRep (fe := tl.fe) u₁.val rfl hins_le
    ((hsl_eq u₁.val u₁.isLt).symm ▸ hsl)
  obtain ⟨_, _, hr_b, hs_b, hbt_eq, _, rfl, hres_b⟩ :=
    (btreeLookupGenProg_framedTriple (hrf.slice u₁.isLt) hsl_rep id1.isLt).exists_eq
  have hw2 := (canonical_preForest_ctx h ctx.u_le).two_le_w
  have hqm := hqry id1
  by_cases hs1 : sl z = 1
  · rw [ctx.root_sem.query_eq z ctx.z_act hs1] at hqm
    obtain ⟨idx, hmap, hqv⟩ := Option.map_eq_some_iff.mp hqm.symm
    have hidx_tc := ((rootMapPrefix_eq_some_iff hinj_k).mp hmap).1
    have hidx_cp := hidx_tc.trans_le ctx.tc_le_cnt
    have hu₁_p := lt_rootPoolEnv_numRoots (fe := tl.fe) u₁.isLt
    have hpv_ft := poolReadVal_framedTriple hrf.pool hrf.frontier_le ctx.pool_rep hu₁_p hidx_cp
    rw [hmap] at hres_b
    dsimp only at hres_b
    rw [hres_b] at hr_b hbt_eq
    refine ⟨⟨hw2, ⟨_, _, hrf, u₁.isLt⟩, ?_⟩, ?_⟩
    · dsimp only [ProbeDelValCtx.pArgs, queryCoordOneEnvOf, ppRes, ppSt]
      rw [clientResult_mkRootSliceEnvGenProg, clientState_mkRootSliceEnvGenProg, hr_b, hs_b]
      exact ⟨⟨_, _, _, hrf.slice u₁.isLt, hsl_rep, id1.isLt⟩,
        fun _ => ⟨_, _, _, _, hrf.pool, hrf.frontier_le, ctx.pool_rep, hu₁_p, hidx_cp⟩⟩
    · dsimp only [probeRootProg, ProbeDelValCtx.pArgs, queryCoordOneEnvOf]
      rw [mkRootSliceEnvGenProg_eq, pure_bind]
      refine hbt_eq.call_eq (c₂ := 6) subset_rfl ?_
      rw [ite_eq_left rfl]
      exact hpv_ft.call (c₂ := 0) subset_rfl fun _ _ ⟨hv, ht⟩ _ =>
        .pure ⟨ht, Or.inl ⟨by omega, Prod.ext rfl
          (hv.trans ((ctx.row_eq idx hidx_tc).trans (Prod.mk.inj hqv).2))⟩⟩
  · have hinj1 : Set.InjOn (seeds.idAt 1 le_rfl h1d) (seeds.activeAt S_dom 1 h1d u₁) := by
      simpa only [(mem_activeAt_iff.mp ctx.z_act).2] using
        ctx.id_inj 1 le_rfl (canonicalSchedule h).two_le_depth
    rw [query_eq_none_of_sl_ne ctx.root_sem hinj1 ctx.z_act hs1, Option.map_none] at hqm
    rw [Option.map_eq_none_iff.mp hqm.symm] at hres_b
    dsimp only at hres_b
    rw [hres_b] at hr_b hbt_eq
    have hsl1 := ctx.sl_bounds.1
    refine ⟨⟨hw2, ⟨_, _, hrf, u₁.isLt⟩, ?_⟩, ?_⟩
    · dsimp only [ProbeDelValCtx.pArgs, queryCoordOneEnvOf, ppRes, ppSt]
      rw [clientResult_mkRootSliceEnvGenProg, clientState_mkRootSliceEnvGenProg, hr_b]
      exact ⟨⟨_, _, _, hrf.slice u₁.isLt, hsl_rep, id1.isLt⟩, fun h1 => absurd h1 Nat.zero_ne_one⟩
    · dsimp only [probeRootProg, ProbeDelValCtx.pArgs, queryCoordOneEnvOf]
      rw [mkRootSliceEnvGenProg_eq, pure_bind]
      refine hbt_eq.call_eq (c₂ := 6) subset_rfl ?_
      rw [ite_eq_right Nat.zero_ne_one]
      exact .pure ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩

private theorem ProbeDelValCtx.inner_rep
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf z s)
    {j : ℕ} (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree 1 u₁ j v)
    (hmbd :
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val).metaBitOff +
      innerMetaBits (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val) <
      workTmpHdrOffOf (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val
    InnerTableRep ie (P.quotUniv j) P.valBound (st.inner j h2j hlt v).table s.mem ∧
    ie.metaBitOff < layoutTotalBits h := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  have hnd := ((SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) j h2j hlt.le v
    (coreView h w base mem_base)).mp (rootSubtree_focus_at le_rfl h2j hlt.le v hin
      ctx.sub_anc)).1 j h2j hlt v (P.inSubtree_refl v)
  obtain ⟨hp_lo, _⟩ := innerPayload_bounds_canonical h w sb j h2j hlt v
  obtain ⟨_, _, hra_fbo⟩ := workPathBitOff_bounds h w base (Nat.zero_le _) (by decide : 0 < 4)
  exact ⟨((innerTableRep_core_iff h h2j hlt v le_rfl
      (st.inner j h2j hlt v).table mem_base).mpr
        ⟨hnd.metaRep, hnd.quotBits_le_w, hnd.valBits_le_w, hnd.quot_eq, hnd.val_eq⟩).congr
      (ctx.path_frame _ _ (Or.inl (hmbd.le.trans (Nat.le_add_right _ _))))
      (fun o wd hl _ => ctx.path_frame o wd
        (Or.inr (hra_fbo.trans ((canonical_region_order h).fbo_pay.trans (hp_lo.trans hl))))),
    ((Nat.le_add_right _ _).trans_lt hmbd).trans
      ((canonical_preForest_ctx h ctx.u_le).wth_lt_fbo.trans (forestBitOff_lt_layoutTotalBits h))⟩

private theorem probeInnerStep_spec
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf z s)
    {k found acc : ℕ} {t : Memory.State} (hk : k < (canonicalSchedule h).depth - 2)
    (hI : t = s ∧ probeFoundAt (sl z) (valOf z).val (k + 2) (found, acc)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := (((nodeSubEnvOf tl, workPathOffOf P), k), (found, acc))
    ProbeInnerStepPre w inp t ∧
    Memory.FramedTriple w t (probeInnerStepProg inp) 58 ∅ fun fv t' =>
      t' = s ∧ probeFoundAt (sl z) (valOf z).val (k + 1 + 2) fv := by
  intro P tl inp
  obtain ⟨h1j, h2j, hlt⟩ : 1 ≤ k + 2 ∧ 2 ≤ k + 2 ∧ k + 2 < P.depth :=
    ⟨by omega, by omega, Nat.add_lt_of_lt_sub hk⟩
  have hfr_f := canonical_forest_frontier ctx.frontier_le
  obtain ⟨_, _, hfd, _, _⟩ := canonical_rootCount_bounds (base := 0) h ctx.u_le u₁
  have hfit : Fits w (k + 2) := (hlt.le.trans (Nat.le_succ _)).trans_lt hfd
  obtain ⟨hu_p, hu_ft⟩ := readWorkPathNarrow_canonical_spec (base := base) ctx.u_le hfr_f hlt.le
    (fld := 0) (by decide)
  obtain ⟨_, _, hr_u, hs_u, hu_eq, _, rfl, rfl⟩ := hu_ft.exists_eq
  rcases hI with ⟨rfl, ⟨hsl_lt, hfv⟩ | ⟨hsl_ge, hfv⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfv
    refine ⟨⟨hfit, hu_p, fun h0 => absurd h0 Nat.one_ne_zero⟩,
      hu_eq.call_eq (c₂ := 56) subset_rfl ?_⟩
    rw [ite_eq_right Nat.one_ne_zero]
    exact .pure ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfv
    let v := seeds.nodeAt (k + 2) hlt.le z
    let idJ := seeds.idAt (k + 2) h1j hlt.le z
    obtain ⟨hzS, hzn⟩ := mem_activeAt_iff.mp ctx.z_act
    have hza : z ∈ seeds.activeAt S_dom (k + 2) hlt.le v := mem_activeAt_iff.mpr ⟨hzS, rfl⟩
    have hin : P.InSubtree 1 u₁ (k + 2) v :=
      ⟨h1j, (seeds.ancestorAt_nodeAt h1j hlt.le z).trans hzn⟩
    obtain ⟨hwp_u, hwp_i⟩ := ctx.path_ok (k + 2) h1j hlt.le hlt.le
    obtain ⟨hi_p, hi_ft⟩ := readWorkPathNarrow_canonical_spec (base := base) ctx.u_le hfr_f hlt.le
      (fld := 1) (by decide)
    obtain ⟨_, _, hr_i, hs_i, hi_eq, _, rfl, rfl⟩ := hi_ft.exists_eq
    obtain ⟨hie_p, hie_ft, hmbd, hpbd⟩ :=
      buildNodeInnerEnv_raw_spec ctx.u_le ctx.v_lt.le hfr_f ctx.desc_rep h2j hlt v
    obtain ⟨_, _, hr_e, hs_e, hie_eq, _, rfl, rfl⟩ := hie_ft.exists_eq
    obtain ⟨hir, hmbd_tb⟩ := ctx.inner_rep h2j hlt v hin hmbd
    have hfr_st := (canonical_streamBase_add_eq h).trans_le ctx.frontier_le
    obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h ctx.u_le ctx.v_lt.le
    have hq_ft := innerQuery_framedTriple (w := w) rfl hir hmbd_tb hpbd hfr_st idJ
    refine ⟨⟨hfit, hu_p, fun _ => ?_⟩, hu_eq.call_eq (c₂ := 56) subset_rfl ?_⟩
    · dsimp only [inp, nodeSubEnvOf, ppRes, ppSt]
      rw [show (⟨(innerParamsOf tl).streamBase, workPathOffOf P, (innerParamsOf tl).descFieldBits,
            (innerParamsOf tl).w⟩ : BitAccess) =
            ⟨tl.mm.streamBase, workPathOffOf P, tl.dfs.descFieldBits, w⟩ from rfl,
        hr_u, hs_u, hwp_u, hr_i, hs_i, hwp_i,
        show sub3ParamsOfSub ⟨tl.leafStageEnv, tl.sp, innerParamsOf tl⟩ = sub3ParamsOf tl from rfl,
        hr_e, hs_e]
      exact ⟨hi_p, hie_p, ⟨_, _, rfl, idJ.isLt, hir.metaRep, hir.quotBits_le_w, hir.valBits_le_w,
        hmbd_tb, hpbd, hfit_tb, hfr_st⟩⟩
    · dsimp only
      rw [ite_eq_left rfl, hwp_u]
      refine hi_eq.call_eq (c₂ := 54) subset_rfl ?_
      rw [hwp_i]
      refine hie_eq.call_eq (c₂ := 6) subset_rfl
        (hq_ft.call (c₂ := 0) subset_rfl fun ⟨hit, qv⟩ _ ⟨ht', hr'⟩ _ => ?_)
      dsimp only [nodeInnerTableEnv] at hr' ⊢
      by_cases hsj : sl z = k + 2
      · rw [(ctx.inner_sem (k + 2) h2j hlt v hin).query_eq z hza hsj] at hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr'
        rw [ite_eq_left rfl]
        exact .pure ⟨ht', Or.inl ⟨by omega, rfl⟩⟩
      · rw [query_eq_none_of_sl_ne (ctx.inner_sem (k + 2) h2j hlt v hin)
          (ctx.id_inj (k + 2) h1j hlt) hza hsj] at hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr'
        rw [ite_eq_right Nat.zero_ne_one]
        exact .pure ⟨ht', Or.inr ⟨by omega, rfl⟩⟩

private theorem probeLeaf_spec
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf z s)
    (hsl_d : sl z = (canonicalSchedule h).depth) :
    ProbeLeafPre w ctx.pArgs s ∧
    Memory.FramedTriple w s (probeLeafProg ctx.pArgs) 16 ∅ fun r t =>
      r = (valOf z).val ∧ t = s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let v := seeds.nodeAt P.depth le_rfl z
  let idD := seeds.idAt P.depth h1d le_rfl z
  obtain ⟨hzS, hzn⟩ := mem_activeAt_iff.mp ctx.z_act
  have hza : z ∈ seeds.activeAt S_dom P.depth le_rfl v := mem_activeAt_iff.mpr ⟨hzS, rfl⟩
  have hin : P.InSubtree 1 u₁ P.depth v := ⟨h1d, (seeds.ancestorAt_nodeAt h1d le_rfl z).trans hzn⟩
  have r := canonical_region_order h
  have hib := canonical_harvestItemBounds h w base
  obtain ⟨_, _, hra_fbo⟩ := workPathBitOff_bounds h w base (Nat.zero_le _) (by decide : 0 < 4)
  have hrep := rootSubtree_leaf_rep ctx.u_le ctx.v_lt.le v hin ctx.sub_anc
  have hmm_s := ctx.mm_rep.congr fun _ _ _ hu => ctx.path_frame _ _
    (Or.inl (hu.trans (r.lkp_alt.trans (hib.alt_le_wth.trans (Nat.le_add_right _ _)))))
  obtain ⟨_, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h v
  obtain ⟨hh_p, hh_ft⟩ := readLeafHdr_canonical_spec ctx.u_le ctx.frontier_le hmm_s v
    (st.leaves v).toFixedEncoded
    ((ctx.path_frame _ _ (Or.inl (hs_hi.trans (r.lsh_lt_wth.le.trans
      (Nat.le_add_right _ _))))).trans hrep.sub_eq)
    ((ctx.path_frame _ _ (Or.inl (hsp_hi.trans (Nat.le_add_right _ _)))).trans hrep.spill_eq)
  obtain ⟨_, _, hr_h, hs_h, hh_eq, _, rfl, rfl⟩ := hh_ft.exists_eq
  have hdom : idD ∈ (st.leaves v).dom :=
    (ctx.leaf_sem v hin).dom_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hza, hsl_d⟩)
  obtain ⟨lkp, _, hlk_p, hlk_ft, hfl, hfs, hsl_p, hsl_ft, hun_p, hun_ft⟩ :=
    leaf_read_unpack_spec ctx.u_le ctx.v_lt v.isLt hrep ctx.frontier_le hmm_s idD hdom
      ((ctx.leaf_sem v hin).query_eq z hza hsl_d) fun _ o wd h1 _ =>
        ctx.path_frame o wd (Or.inr (hra_fbo.trans
          (r.fbo_pay.trans (r.pay_sl.trans ((Nat.le_add_right _ _).trans h1)))))
  obtain ⟨_, _, hr_lk, hs_lk, hlk_eq, _, hrlk, rfl⟩ := hlk_ft.exists_eq
  rw [hrlk] at hr_lk hlk_eq
  obtain ⟨_, _, hr_sl, hs_sl, hsl_eq, _, rfl, rfl⟩ := hsl_ft.exists_eq
  refine ⟨⟨hh_p, ?_⟩, ?_⟩
  · dsimp only [ProbeDelValCtx.pArgs, queryCoordOneEnvOf, subQueryEnvOf, nodeSubEnvOf, ppRes, ppSt]
    rw [hr_h, hs_h]
    dsimp only [TreeLayout.leafStageEnv]
    rw [hr_lk, hs_lk,
      show tl.dl.leafSlotsBaseOff + (v.val * tl.mm.nLeaf + lkp.slot) * tl.sp.memBits =
        leafSlotsBaseOffOf h + (v.val * leafN P + lkp.slot) *
          Spillover.memBits (leafX P) (leafN P) from rfl, hr_sl, hs_sl]
    exact ⟨hlk_p, hfl, hfs, hsl_p, hun_p⟩
  · exact hh_eq.call_eq (c₂ := 10) subset_rfl (hlk_eq.call_eq (c₂ := 4) subset_rfl
      (hsl_eq.call_eq (c₂ := 0) subset_rfl (hun_ft.call (c₂ := 0) subset_rfl
        fun _ _ ⟨hqv, ht⟩ _ => .pure ⟨congrArg Prod.snd hqv, ht⟩)))

/-- Canonical zero-write specification for `probeDelValLvl1Prog` (`cost ≤ 284 + 58 * (depth - 2)`,
frame `∅`), recovering `(valOf z).val` with arbitrary `cnts` on `[0, 2 * numNodes 1)`. -/
theorem probeDelValLvl1_spec
    (ctx : ProbeDelValCtx h w base tc scheme st cnts row mem_base vals seeds u₁ S_dom sl valOf
      z s) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let arg : ProbeDelValArgs := ⟨queryCoordOneEnvOf tl, rootPoolEnv tl.fe, workPathOffOf P, u₁.val,
      (seeds.idAt 1 le_rfl h1d z).val, (seeds.nodeAt P.depth le_rfl z).val,
      (seeds.idAt P.depth h1d le_rfl z).val⟩
    ProbeDelValLvl1Pre w arg s ∧
    Memory.FramedTriple w s (probeDelValLvl1Prog arg) (284 + 58 * (P.depth - 2)) ∅ fun r t =>
      r = (valOf z).val ∧ t = s := by
  intro P tl h1d arg
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  obtain ⟨hr0_p, hr0_ft⟩ := probeRoot_spec ctx
  obtain ⟨r0, _, hr0, hs0, hr0_eq, _, ht0, hI0⟩ := hr0_ft.exists_eq
  rw [ht0] at hs0 hr0_eq
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := probeInnerStepProg)
    (bodySafe := ProbeInnerStepPre) (env := (nodeSubEnvOf tl, workPathOffOf P))
    (n := P.depth - 2) (init := r0) (s := s)
    (Q := fun fv t => t = s ∧ probeFoundAt (sl z) (valOf z).val P.depth fv)
    (fun k fv t => t = s ∧ probeFoundAt (sl z) (valOf z).val (k + 2) fv)
    ⟨rfl, hI0⟩
    (fun k hk ⟨_, _⟩ _ hI _ => probeInnerStep_spec ctx hk hI)
    (fun _ _ ⟨ht, hf⟩ _ => ⟨ht, hf.imp (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩)
      (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩)⟩)
  obtain ⟨r1, _, hr1, hs1, hr1_eq, _, ht1, hI1⟩ := hloop.exists_eq
  rw [ht1] at hs1 hr1_eq
  have hcost : 268 + (58 * (P.depth - 2) + 16) ≤ 284 + 58 * (P.depth - 2) := by omega
  have hleaf : r1.1 = 0 → ProbeLeafPre w arg s ∧
      Memory.FramedTriple w s (probeLeafProg arg) 16 ∅ (fun r t => r = (valOf z).val ∧ t = s) :=
    fun h0 => probeLeaf_spec ctx (by
      have hsd := ctx.sl_bounds.2
      rcases hI1 with ⟨_, hfv⟩ | ⟨hge, _⟩
      · exact absurd ((congrArg Prod.fst hfv).symm.trans h0) Nat.one_ne_zero
      · exact le_antisymm hsd hge)
  refine ⟨⟨(canonical_preForest_ctx h ctx.u_le).two_le_w, hd2, hr0_p, ?_⟩, ?_⟩
  · dsimp only [ppRes, ppSt]
    dsimp only [ProbeDelValCtx.pArgs] at hr0 hs0
    rw [hr0, hs0]
    refine ⟨hsafe, ?_⟩
    dsimp only [arg, queryCoordOneEnvOf, subQueryEnvOf]
    rw [show (nodeSubEnvOf tl).ls.depth = P.depth from rfl, hr1, hs1]
    exact fun h0 => (hleaf h0).1
  · refine .mono ?_ hcost fun _ _ q => q
    refine hr0_eq.call_eq subset_rfl (hr1_eq.call_eq (c₂ := 16) subset_rfl ?_)
    by_cases h0 : r1.1 = 0
    · rw [ite_eq_left h0]
      exact (hleaf h0).2
    · rw [ite_eq_right h0]
      rcases hI1 with ⟨_, hfv⟩ | ⟨_, hfv⟩
      · exact .pure ⟨congrArg Prod.snd hfv, rfl⟩
      · exact absurd (congrArg Prod.fst hfv) h0

end ProbeSpec

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
