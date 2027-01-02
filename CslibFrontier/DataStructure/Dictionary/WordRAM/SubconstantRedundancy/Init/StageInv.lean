/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecInv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready

/-!
# Sentinel-Staging Geometry, Feistel Inversion, and Loop-Prefix Invariant

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5, Algorithm 4). Supplies the
quotient-block geometry (`StageInitGeomOf` and canonical `StageInitGeom`), the level-`0 → 1`
Feistel-inversion prefix invariant `StageInitInvOf`, the staging postconditions `StageInitPostOf`
and `StageInitPost`, and the invariant lifecycle and single-tuple emission triple consumed by
`Init.StageStep` and `Init.Stage`.

## Main definitions

* `stageNumBlocks`, `stageTopSeed`, `stageTopRem`: quotient-block count covering `[U, U + n)`,
  level-`0` router seed projection, and inverted remainder `u₁ ^^^ routerRound 0 θ z`.
* `StageInitCtx`, `StageInitCtx.modSet`, `StageInitGeomOf`, `StageItemWin`: schedule-general
  staging context, scratch-plus-bitstream modifies set, geometry bounds (using
  `P.quotOne ≤ 2 ^ buf.fieldBits`), and item-buffer window frame.
* `StageItemsPrefixOf`, `StageInitInvOf`, `StageInitPostOf`: schedule-general item-buffer prefix
  predicate (non-exposed), loop-invariant structure, and postcondition structure over any
  `TreeSchedule`.
* `StageInitGeom`, `canonicalStageInitCtx`: canonical `base = 0` quotient-block, width, and
  pre-forest bounds extending `Layout.CoreForestGeom` under weak `U ≤ 2 ^ w`, and the canonical
  `StageInitCtx` instantiation.
* `StageInitPost`: `base = 0` postcondition for staging all initial sentinel keys routed to a
  single level-`1` root `u₁` into `SubtreeSample.canonicalItemBuf`, including
  `ModifiesStore (SubtreePrePass.harvestFootprint ∅)` on `coreView h w 0`, preserved
  `extractAllSeeds`, and injective `origKey` with `PrimTupAt` tag `(0, 0)`.

## Main results

* `topRouterSeed_extractAllSeeds`, `stageNumBlocks_le_of`: level-`0` router-seed extraction
  identity and schedule-general `nFloor 1 + 2` block-count bound.
* `canonical_stageInitGeom`, `canonical_stageInitGeomOf`: canonical `StageInitGeom` and
  `StageInitGeomOf` certificates under `U ≤ 2 ^ w`.
* `StageInitInvOf.zero`, `StageInitInvOf.of_ge`, `StageInitInvOf.skip`, `StageInitInvOf.to_post`:
  schedule-general invariant lifecycle (initialization, scratch transport, skip, and exit).
* `stageInit_emit_ft_of`: `24`-step `Memory.FramedTriple` appending one in-range inverted sentinel
  tuple with tag `(0, 0)` and advancing `StageInitInvOf`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace (ModifiesStore)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords)
open Bitstream DfsCoordSpec DfsLevelDesc Layout SubtreeSample
open ClmulTabProg (clmulChunkBits)
open Ops (two_mul_routerRightUniv_zero_lt_univ)
open RouterEvalProg (extractNodeSeed extractRouterSeed)
open SubtreePrePass (harvestFootprint harvest_eleven_le_w)
open SubtreeSpace (coreView)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

/-! ## Section 1: Feistel-Inversion Math and Quotient-Block Geometry -/

private abbrev initDom (P : TreeSchedule) : Finset (Fin P.paddedUniv) :=
  P.paddedDom P.initPaddedDict

/-- Number of quotient blocks `q ∈ [U / B₀, (U + n - 1) / B₀]` covering `[U, U + n)`. -/
abbrev stageNumBlocks (U n : ℕ) (P : TreeSchedule) : ℕ :=
  (U + n - 1) / 2 ^ P.branchBits 0 - U / 2 ^ P.branchBits 0 + 1

private theorem mem_initDom_iff (P : TreeSchedule) (x : Fin P.paddedUniv) :
    x ∈ initDom P ↔ P.univ ≤ x.val ∧ x.val < P.univ + P.cap := by
  rw [P.mem_paddedDom_iff, TreeSchedule.initPaddedDict]
  by_cases hx : P.univ ≤ x.val ∧ x.val < P.univ + P.cap
  · rw [ite_eq_left hx]
    exact iff_of_true rfl hx
  · rw [ite_eq_right hx]
    exact iff_of_false Bool.false_ne_true hx

/-- Level-`0` router seed projected from the unique root node of `g`. -/
abbrev stageTopSeed (P : TreeSchedule) (g : P.SeedAssignment) : P.RouterSeed 0 :=
  P.routerSeedOfNodeSeed (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
    (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)

/-- Unique remainder `rem = u₁ ^^^ routerRound 0 θ z` routing quotient block `z` to `u₁`. -/
noncomputable abbrev stageTopRem (P : TreeSchedule) (g : P.SeedAssignment)
    (u₁ : Fin (P.numNodes 1)) (z : Fin (P.routerRightUniv 0)) : ℕ :=
  u₁.val ^^^ (P.routerRound 0 (stageTopSeed P g) z).val

/-- Projecting `stageTopSeed` from primary-bank `extractAllSeeds` equals `extractRouterSeed` at
`seedBaseOffOf P 0`. -/
theorem topRouterSeed_extractAllSeeds (P : TreeSchedule) (sb n_clmul w : ℕ)
    (mem : ℕ → ℕ) :
    stageTopSeed P (extractAllSeeds P 0 sb n_clmul w mem) =
      extractRouterSeed P 0 sb (seedBaseOffOf P 0) n_clmul w mem := by
  dsimp only [stageTopSeed, extractAllSeeds, seedNodeBitOff, seedLevelBaseOff, extractNodeSeed,
    TreeSchedule.routerSeedOfNodeSeed]
  rw [ite_eq_left rfl, Nat.zero_mul, Nat.add_zero]

private theorem primCoordAt_one_vals {P : TreeSchedule} (g : P.SeedAssignment)
    (h1d : 1 ≤ P.depth) (x : Fin P.paddedUniv) (z : Fin (P.routerRightUniv 0))
    (hz : z.val = x.val / 2 ^ P.branchBits 0) :
    (g.nodeAt 1 h1d x).val =
        (x.val % 2 ^ P.branchBits 0) ^^^ (P.routerRound 0 (stageTopSeed P g) z).val ∧
    primXL (g.primCoordAt 1 h1d x).2 = z.val % 2 ^ P.idBits 1 ∧
    primXR (g.primCoordAt 1 h1d x).2 = z.val / 2 ^ P.idBits 1 := by
  rcases hp0 : P.paddedToPrimZeroEquiv x with ⟨u₀, lo, hi⟩
  obtain ⟨hlo, hhi⟩ := P.paddedToPrimZeroEquiv_snd x hp0
  have hu₀ : u₀ = ⟨0, P.numNodes_pos 0⟩ := Subsingleton.elim _ _
  have hhi_eq : hi = z := Fin.ext (hhi.trans hz.symm)
  have hsnd := g.primZeroToOneEquiv_snd (u₀, (lo, hi))
  dsimp only at hsnd
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [TreeSchedule.SeedAssignment.nodeAt]
    rw [g.primCoordAt_one h1d x, hp0, g.primZeroToOneEquiv_fst, P.val_childNodeEquiv,
      FeistelPerm.val_feistelHead, hu₀, hhi_eq]
    simp only [Nat.zero_shiftLeft, Nat.zero_add, hlo, stageTopSeed]
  · rw [g.primCoordAt_one h1d x, hp0, hsnd, hhi_eq]
    exact FeistelPerm.val_mixedDomainEquiv_fst _ _ _
  · rw [g.primCoordAt_one h1d x, hp0, hsnd, hhi_eq]
    exact FeistelPerm.val_mixedDomainEquiv_snd _ _ _

private theorem activeAt_one_block_iff {P : TreeSchedule} (g : P.SeedAssignment)
    (h1d : 1 ≤ P.depth) (u₁ : Fin (P.numNodes 1)) (z : Fin (P.routerRightUniv 0))
    (y : Fin P.paddedUniv) (hyq : y.val / 2 ^ P.branchBits 0 = z.val) :
    y ∈ g.activeAt (initDom P) 1 h1d u₁ ↔
      y.val = stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 ∧
      P.univ ≤ stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 ∧
      stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 < P.univ + P.cap := by
  obtain ⟨hnode, _, _⟩ := primCoordAt_one_vals g h1d y z hyq.symm
  have hdm : y.val % 2 ^ P.branchBits 0 + z.val * 2 ^ P.branchBits 0 = y.val := by
    rw [Nat.mul_comm, ← hyq]
    exact Nat.mod_add_div y.val _
  rw [mem_activeAt_iff, mem_initDom_iff, Fin.ext_iff, hnode]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnx⟩
    have hmod : y.val % 2 ^ P.branchBits 0 = stageTopRem P g u₁ z := by
      dsimp only [stageTopRem]
      rw [← hnx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega
  · rintro ⟨hyv, hlo, hhi⟩
    have hmod : y.val % 2 ^ P.branchBits 0 = stageTopRem P g u₁ z := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hmod]
    dsimp only [stageTopRem]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem stage_numNodes_one_eq (P : TreeSchedule) :
    P.numNodes 1 = 2 ^ P.branchBits 0 := by
  rw [P.numNodes_succ 0, P.numNodes_zero, Nat.one_mul, TreeSchedule.branchFactor]

/-- Whenever `n / 2 ^ P.branchBits 0 ≤ P.nFloor 1`, the sentinel range `[U, U + n)` spans at most
`P.nFloor 1 + 2` level-`0` quotient blocks. -/
theorem stageNumBlocks_le_of {P : TreeSchedule} {U n : ℕ}
    (hnf : n / 2 ^ P.branchBits 0 ≤ P.nFloor 1) :
    stageNumBlocks U n P ≤ P.nFloor 1 + 2 := by
  have hB_pos : 0 < 2 ^ P.branchBits 0 := Nat.two_pow_pos _
  have hq_span : (U + n - 1) / 2 ^ P.branchBits 0 ≤ U / 2 ^ P.branchBits 0 + P.nFloor 1 + 1 := by
    generalize hhi_def : U + n - 1 = hi
    have hdmL := Nat.mod_add_div U (2 ^ P.branchBits 0)
    have hdmH : 2 ^ P.branchBits 0 * (hi / 2 ^ P.branchBits 0) ≤ hi :=
      (Nat.le_add_left _ _).trans_eq (Nat.mod_add_div hi _)
    have hdmN := Nat.mod_add_div n (2 ^ P.branchBits 0)
    have ⟨hrL, hrN⟩ := And.intro (Nat.mod_lt U hB_pos) (Nat.mod_lt n hB_pos)
    by_contra hgt
    have hm := Nat.mul_le_mul_left (2 ^ P.branchBits 0)
      (by omega : U / 2 ^ P.branchBits 0 + n / 2 ^ P.branchBits 0 + 2 ≤ hi / 2 ^ P.branchBits 0)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_two] at hm
    omega
  dsimp only [stageNumBlocks]
  omega

/-! ## Section 2: Schedule-General Staging Context, Invariant, and Emission Triple -/

/-- Schedule-general flat-memory parameters for staging initial sentinel keys `[P.univ, P.univ +
P.cap)` routed to a single level-`1` root into `buf`, with `scratchBase = 0` and
`n_clmul = P.cap`. -/
structure StageInitCtx (P : TreeSchedule) where
  /-- Machine word width. -/
  w : ℕ
  /-- Total bit length of the enclosing bitstream containing `seed0` and `buf`. -/
  totalBits : ℕ
  /-- Starting bit offset of the level-`0` router seed inside `buf.streamBase`. -/
  seed0Off : ℕ
  /-- Starting word address of the Four-Russians `clmul` lookup table. -/
  clmulBase : ℕ
  /-- Exclusive upper word bound of the level-`0` router scratch slice `[0, scratchEnd)`. -/
  scratchEnd : ℕ
  /-- Destination item-buffer descriptor (at `buf.w = w`). -/
  buf : ItemBufEnv
  /-- Reference seed assignment whose level-`0` router seed sits at `seed0Off` in `s₀`. -/
  seeds : P.SeedAssignment

/-- Word-level modifies set (scratch slice plus enclosing bitstream) for `StageInitCtx`. -/
abbrev StageInitCtx.modSet {P : TreeSchedule} (c : StageInitCtx P) : Set ℕ :=
  Set.Ico 0 c.scratchEnd ∪
    Set.Ico c.buf.streamBase (c.buf.streamBase + packedWords c.totalBits 1 c.w)

/-- Schedule-general geometry and word-fit bounds for sentinel staging over `c : StageInitCtx P`,
paired with `ItemBufValid c.w c.totalBits (stageNumBlocks P.univ P.cap P) c.buf s₀` (supplying
word-width positivity, `Fits c.w (stageNumBlocks P.univ P.cap P)`, and `totalBits` bounds) and
`SeedEvalReady` at `scratchBase = 0` (placing router scratch below `c.buf.streamBase`). -/
structure StageInitGeomOf {P : TreeSchedule} (c : StageInitCtx P) : Prop where
  /-- Level-`0` router right-half universe is at most `2 ^ c.w`. -/
  r0_le_pow : P.routerRightUniv 0 ≤ 2 ^ c.w
  /-- Level-`1` ID bit width fits in `c.buf.fieldBits`. -/
  id1_le_fb : P.idBits 1 ≤ c.buf.fieldBits
  /-- Level-`1` quotient universe fits in `2 ^ c.buf.fieldBits`. -/
  quotOne_le_fb : P.quotOne ≤ 2 ^ c.buf.fieldBits
  /-- Level-`1` root count fits in `2 ^ c.buf.fieldBits`. -/
  numNodes1_le_fb : P.numNodes 1 ≤ 2 ^ c.buf.fieldBits
  /-- Level-`0` router seed slice ends at or before `c.buf.itemsBitOff`. -/
  seed0_le_items : c.seed0Off + P.routerSeedBits 0 ≤ c.buf.itemsBitOff
  /-- Four-Russians `clmul` table ends at or before `c.buf.streamBase`. -/
  clmul_le_stream : c.clmulBase +
    packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) c.w ≤
      c.buf.streamBase

/-- Bitstream preservation outside `buf` slots `[0, acc)`. -/
abbrev StageItemWin (buf : ItemBufEnv) (w acc : ℕ) (mem₀ mem : ℕ → ℕ) : Prop :=
  ∀ off wd, (off + wd ≤ itemSlotBitOff buf 0 ∨ itemSlotBitOff buf acc ≤ off) →
    readBitsAt buf.streamBase off wd w mem = readBitsAt buf.streamBase off wd w mem₀

private theorem itemDone_le_succ {buf : ItemBufEnv}
    (hst : buf.stride = 6 * buf.fieldBits + 1) (i : ℕ) :
    itemDoneBitOff buf i ≤ itemSlotBitOff buf (i + 1) := by
  dsimp only [itemDoneBitOff, itemSlotBitOff]
  rw [Nat.add_one_mul i, hst]
  omega

private theorem stageItemWin_snoc {buf : ItemBufEnv} {w acc : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hst : buf.stride = 6 * buf.fieldBits + 1)
    (hwin : StageItemWin buf w acc m₀ m₁)
    (hpres : ∀ off wd, off + wd ≤ itemSlotBitOff buf acc ∨ itemDoneBitOff buf acc ≤ off →
      readBitsAt buf.streamBase off wd w m₂ = readBitsAt buf.streamBase off wd w m₁) :
    StageItemWin buf w (acc + 1) m₀ m₂ := by
  intro off wd hd
  rcases hd with hlo | hhi
  · exact (hpres off wd (Or.inl (hlo.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.zero_le acc)) _)))).trans (hwin off wd (Or.inl hlo))
  · exact (hpres off wd (Or.inr ((itemDone_le_succ hst acc).trans hhi))).trans
      (hwin off wd (Or.inr ((Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ acc)) _).trans hhi)))

/-- Non-exposed schedule-general predicate asserting that `buf` slots `[0, acc)` injectively
enumerate all initial sentinel keys active at `(1, u₁)` in quotient blocks `< bound` with
`PrimTupAt` tag `(0, 0)`. -/
def StageItemsPrefixOf (P : TreeSchedule) (buf : ItemBufEnv) (g : P.SeedAssignment)
    (u₁ : Fin (P.numNodes 1)) (bound acc : ℕ) (mem : ℕ → ℕ) : Prop :=
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  ∃ origKey : Fin acc → Fin P.paddedUniv,
    Function.Injective origKey ∧
    (∀ y, (∃ i, origKey i = y) ↔
      y ∈ g.activeAt (initDom P) 1 h1d u₁ ∧ y.val / 2 ^ P.branchBits 0 < bound) ∧
    ∀ i : Fin acc,
      PrimTupAt g h1d (readItemTuple buf mem i.val) (origKey i) (0, 0)

/-- Schedule-general loop invariant after scanning `k` quotient blocks starting at
`P.univ / 2 ^ P.branchBits 0` and emitting `acc` sentinel tuples for level-`1` root `u₁`. -/
structure StageInitInvOf {P : TreeSchedule} (c : StageInitCtx P)
    (u₁ : Fin (P.numNodes 1)) (s₀ : Memory.State)
    (k acc : ℕ) (t : Memory.State) : Prop where
  /-- Memory frontier matches `s₀`. -/
  fr_eq : t.frontier = s₀.frontier
  /-- Current memory state is `c.w`-bit well-formed. -/
  wf : Memory.WellFormed c.w t
  /-- `SeedEvalReady` holds on `t` over `c.totalBits`. -/
  ready : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap t
  /-- At most one sentinel tuple is emitted per scanned quotient block. -/
  acc_le : acc ≤ k
  /-- Bitstream agrees with `s₀` outside `c.buf` slots `[0, acc)`. -/
  win : StageItemWin c.buf c.w acc s₀.mem t.mem
  /-- Emitted slots `[0, acc)` cover all active sentinels in blocks `< P.univ / B₀ + k`. -/
  items : StageItemsPrefixOf P c.buf c.seeds u₁
    (P.univ / 2 ^ P.branchBits 0 + k) acc t.mem

/-- Schedule-general postcondition after staging every initial sentinel key routed to level-`1` root
`u₁` into `c.buf` with tag `(0, 0)`. -/
structure StageInitPostOf {P : TreeSchedule} (c : StageInitCtx P)
    (u₁ : Fin (P.numNodes 1)) (s₀ : Memory.State)
    (len : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  fr_eq : s'.frontier = s₀.frontier
  /-- Final memory state is `c.w`-bit well-formed. -/
  wf : Memory.WellFormed c.w s'
  /-- `SeedEvalReady` (including `ClmulTabRep`) holds on `s'`. -/
  ready : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap s'
  /-- Emitted count is at most `stageNumBlocks P.univ P.cap P`. -/
  len_le : len ≤ stageNumBlocks P.univ P.cap P
  /-- Bitstream agrees with `s₀` outside `c.buf` slots `[0, len)`. -/
  win : StageItemWin c.buf c.w len s₀.mem s'.mem
  /-- Slots `[0, len)` enumerate the initial sentinel keys active at `(1, u₁)` with tag `(0, 0)`. -/
  items :
    let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    ∃ origKey : Fin len → Fin P.paddedUniv,
      Function.Injective origKey ∧
      Finset.univ.image origKey = c.seeds.activeAt (P.paddedDom P.initPaddedDict) 1 h1d u₁ ∧
      ∀ i : Fin len,
        PrimTupAt c.seeds h1d (readItemTuple c.buf s'.mem i.val) (origKey i) (0, 0)

/-- Establish `StageInitInvOf` at `k = 0`, `acc = 0` before scanning the first quotient block. -/
theorem StageInitInvOf.zero {P : TreeSchedule} {c : StageInitCtx P} {s₀ : Memory.State}
    (u₁ : Fin (P.numNodes 1)) (hwf : Memory.WellFormed c.w s₀)
    (hrdy₀ : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap s₀) :
    StageInitInvOf c u₁ s₀ 0 0 s₀ := by
  refine ⟨rfl, hwf, hrdy₀, le_rfl, fun _ _ _ => rfl, Fin.elim0, fun i => i.elim0,
    fun y => ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨hya, hlt⟩ => ?_⟩, fun i => i.elim0⟩
  have hlo : P.univ ≤ y.val := ((mem_initDom_iff P y).mp (mem_activeAt_iff.mp hya).1).1
  exact False.elim (Nat.not_le_of_lt (hlt.trans_eq (Nat.add_zero _)) (Nat.div_le_div_right hlo))

/-- Close `StageInitInvOf` at `k = stageNumBlocks P.univ P.cap P` into `StageInitPostOf`. -/
theorem StageInitInvOf.to_post {P : TreeSchedule} {c : StageInitCtx P} {len : ℕ}
    {u₁ : Fin (P.numNodes 1)} {s₀ t : Memory.State}
    (hinv : StageInitInvOf c u₁ s₀ (stageNumBlocks P.univ P.cap P) len t) :
    StageInitPostOf c u₁ s₀ len t := by
  let B := 2 ^ P.branchBits 0
  have hc := P.two_le_cap
  have hqle : P.univ / B ≤ (P.univ + P.cap - 1) / B := Nat.div_le_div_right (by omega)
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hinv.fr_eq, hinv.wf, hinv.ready, hinv.acc_le, hinv.win,
    ok, hinj, Finset.ext fun y => ?_, htup⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hmem]
  refine ⟨And.left, fun hya => ⟨hya, ?_⟩⟩
  have hhi : y.val < P.univ + P.cap := ((mem_initDom_iff P y).mp (mem_activeAt_iff.mp hya).1).2
  have hq : y.val / B ≤ (P.univ + P.cap - 1) / B := Nat.div_le_div_right (by omega)
  change y.val / B < P.univ / B + ((P.univ + P.cap - 1) / B - P.univ / B + 1)
  omega

/-- Transport `StageInitInvOf` across a scratch-only write preserving all words from
`c.buf.streamBase`. -/
theorem StageInitInvOf.of_ge {P : TreeSchedule} {c : StageInitCtx P} {k acc : ℕ}
    {u₁ : Fin (P.numNodes 1)} {s₀ t t₁ : Memory.State}
    (hinv : StageInitInvOf c u₁ s₀ k acc t) (hfr₁ : t₁.frontier = t.frontier)
    (hwf₁ : Memory.WellFormed c.w t₁)
    (hrdy₁ : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap t₁)
    (hge : ∀ a, c.buf.streamBase ≤ a → t₁.mem a = t.mem a) :
    StageInitInvOf c u₁ s₀ k acc t₁ := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hfr₁.trans hinv.fr_eq, hwf₁, hrdy₁, hinv.acc_le,
    fun o wd hd => (readBitsAt_congr_ge hge).trans (hinv.win o wd hd),
    ok, hinj, hmem, fun i => ?_⟩
  rw [readItemTuple_congr fun _ _ _ _ => readBitsAt_congr_ge hge]
  exact htup i

/-- Advance `StageInitInvOf` past quotient block `z` without emitting when its inverted candidate
lies outside `[P.univ, P.univ + P.cap)`. -/
theorem StageInitInvOf.skip {P : TreeSchedule} {c : StageInitCtx P} {k acc : ℕ}
    {u₁ : Fin (P.numNodes 1)} {s₀ t : Memory.State}
    (hinv : StageInitInvOf c u₁ s₀ k acc t) (z : Fin (P.routerRightUniv 0))
    (hz : z.val = P.univ / 2 ^ P.branchBits 0 + k)
    (hout : ¬(P.univ ≤ stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0 ∧
      stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0 < P.univ + P.cap)) :
    StageInitInvOf c u₁ s₀ (k + 1) acc t := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hinv.fr_eq, hinv.wf, hinv.ready, hinv.acc_le.trans (Nat.le_succ k), hinv.win,
    ok, hinj, fun y => ⟨fun hy => ⟨((hmem y).mp hy).1, Nat.lt_succ_of_lt ((hmem y).mp hy).2⟩,
      fun ⟨hya, hlt⟩ => (hmem y).mpr ⟨hya, (Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right
        fun heq => ?_⟩⟩, htup⟩
  obtain ⟨_, h1, h2⟩ := (activeAt_one_block_iff _
    (Nat.one_le_of_lt P.two_le_depth) u₁ z y (heq.trans hz.symm)).mp hya
  exact hout ⟨h1, h2⟩

private theorem StageItemsPrefixOf.snoc {P : TreeSchedule} {buf : ItemBufEnv} {w q acc : ℕ}
    {g : P.SeedAssignment} {u₁ : Fin (P.numNodes 1)} {m₁ m₂ : ℕ → ℕ}
    {x : Fin P.paddedUniv} (hew : buf.w = w) (hst : buf.stride = 6 * buf.fieldBits + 1)
    (hp : StageItemsPrefixOf P buf g u₁ q acc m₁)
    (hx_act : x ∈ g.activeAt (initDom P) 1 (Nat.one_le_of_lt P.two_le_depth) u₁)
    (hxq : x.val / 2 ^ P.branchBits 0 = q)
    (huniq : ∀ y ∈ g.activeAt (initDom P) 1 (Nat.one_le_of_lt P.two_le_depth) u₁,
      y.val / 2 ^ P.branchBits 0 = q → y = x)
    (htup_x : PrimTupAt g (Nat.one_le_of_lt P.two_le_depth)
      (readItemTuple buf m₂ acc) x (0, 0))
    (hpres : ∀ off wd, off + wd ≤ itemSlotBitOff buf acc ∨ itemDoneBitOff buf acc ≤ off →
      readBitsAt buf.streamBase off wd w m₂ = readBitsAt buf.streamBase off wd w m₁) :
    StageItemsPrefixOf P buf g u₁ (q + 1) (acc + 1) m₂ := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hp
  have hfresh (i : Fin acc) : ok i ≠ x := fun he =>
    Nat.ne_of_lt ((hmem x).mp ⟨i, he⟩).2 hxq
  let ok' : Fin (acc + 1) → Fin P.paddedUniv :=
    fun i => if hi : i.val < acc then ok ⟨i.val, hi⟩ else x
  refine ⟨ok', fun i j hij => ?_, fun y => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨hya, hyq⟩ => ?_⟩, fun i => ?_⟩
  · dsimp only [ok'] at hij
    by_cases hi : i.val < acc <;> by_cases hj : j.val < acc
    · rw [dite_eq_left hi, dite_eq_left hj] at hij
      exact Fin.ext (Fin.mk.inj (hinj hij))
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      exact absurd hij (hfresh ⟨i.val, hi⟩)
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      exact absurd hij.symm (hfresh ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  · dsimp only [ok'] at hi
    by_cases hlt_i : i.val < acc
    · rw [dite_eq_left hlt_i] at hi
      obtain ⟨ha, hq⟩ := (hmem y).mp ⟨⟨i.val, hlt_i⟩, hi⟩
      exact ⟨ha, Nat.lt_succ_of_lt hq⟩
    · rw [dite_eq_right hlt_i] at hi
      exact hi ▸ ⟨hx_act, hxq.symm ▸ Nat.lt_succ_self q⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hyq with hlt_q | heq_q
    · obtain ⟨i, hi⟩ := (hmem y).mpr ⟨hya, hlt_q⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      dsimp only [ok']
      rw [dite_eq_left i.isLt, hi]
    · refine ⟨⟨acc, Nat.lt_succ_self acc⟩, ?_⟩
      dsimp only [ok']
      rw [dite_eq_right (Nat.lt_irrefl acc), huniq y hya heq_q]
  · dsimp only [ok']
    by_cases hi : i.val < acc
    · rw [dite_eq_left hi, readItemTuple_congr (mem := m₁) (mem' := m₂) fun o wd _ hup => by
        rw [hew]
        exact hpres o wd (Or.inl (hup.trans ((itemDone_le_succ hst i.val).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))))]
      exact htup ⟨i.val, hi⟩
    · rw [dite_eq_right hi, show i.val = acc by omega]
      exact htup_x

/-- Append the in-range inverted sentinel tuple for quotient block `z` at slot `acc` with tag
`(0, 0)`, advancing `StageInitInvOf` from `k` to `k + 1` in `24` memory steps. -/
theorem stageInit_emit_ft_of {P : TreeSchedule} {c : StageInitCtx P} {k acc : ℕ}
    (hid1 : P.idBits 1 ≤ c.buf.fieldBits) (hq1 : P.quotOne ≤ 2 ^ c.buf.fieldBits)
    (hn1_fb : P.numNodes 1 ≤ 2 ^ c.buf.fieldBits)
    (hcl : c.clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) c.w ≤
        c.buf.streamBase)
    (u₁ : Fin (P.numNodes 1)) {s₀ t₁ : Memory.State}
    (hinv₁ : StageInitInvOf c u₁ s₀ k acc t₁)
    (hv₁ : ItemBufValid c.w c.totalBits (acc + 1) c.buf t₁)
    (z : Fin (P.routerRightUniv 0))
    (hz : z.val = P.univ / 2 ^ P.branchBits 0 + k)
    (hin : P.univ ≤ stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0 ∧
      stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0 < P.univ + P.cap) :
    let tup : ItemTuple :=
      ⟨z.val &&& ((1 <<< P.idBits 1) - 1), z.val >>> P.idBits 1, 0, u₁.val, 0, 0⟩
    Memory.FramedTriple c.w t₁
      (writeItemTupleGenProg ((c.buf, acc), tup) >>= fun _ => pure (acc + 1))
      24 (Set.Ico c.buf.streamBase (c.buf.streamBase + packedWords c.totalBits 1 c.w))
      (StageInitInvOf c u₁ s₀ (k + 1)) := by
  intro tup
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hin_lo, hin_hi⟩ := hin
  have hrem_lt : stageTopRem P c.seeds u₁ z < 2 ^ P.branchBits 0 :=
    Nat.xor_lt_two_pow (u₁.isLt.trans_eq (stage_numNodes_one_eq P))
      (P.routerRound 0 (stageTopSeed P c.seeds) z).isLt
  let x : Fin P.paddedUniv := ⟨stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0,
    hin_hi.trans_le P.univ_le_padded⟩
  have hxq : x.val / 2 ^ P.branchBits 0 = z.val := by
    change (stageTopRem P c.seeds u₁ z + z.val * 2 ^ P.branchBits 0) / 2 ^ P.branchBits 0 = z.val
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hx_act : x ∈ c.seeds.activeAt (initDom P) 1 h1d u₁ :=
    (activeAt_one_block_iff c.seeds h1d u₁ z x hxq).mpr ⟨rfl, hin_lo, hin_hi⟩
  have hf0 : z.val &&& ((1 <<< P.idBits 1) - 1) = z.val % 2 ^ P.idBits 1 := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hf1 : z.val >>> P.idBits 1 = z.val / 2 ^ P.idBits 1 := Nat.shiftRight_eq_div_pow _ _
  have hq_lt : z.val / 2 ^ P.idBits 1 < P.quotOne :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (z.isLt.trans_eq (Nat.mul_comm (2 ^ P.idBits 1) P.quotOne))
  have hlt : tup.ltPow c.buf.fieldBits :=
    ⟨hf0.trans_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right Nat.two_pos hid1)),
      hf1.trans_lt (hq_lt.trans_le hq1), Nat.two_pow_pos _,
      u₁.isLt.trans_le hn1_fb, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  obtain ⟨hew, _, hfbw, hst, hbd, _, hfr_t⟩ := hv₁
  have hwr := writeItemTupleGenProg_framedTriple hew hfbw hst hbd hinv₁.wf hfr_t hlt
  obtain ⟨_, hfr₂, hwf₂, hread, hpres⟩ := hwr.post
  have hrdy₂ := hinv₁.ready.congr_outside hfr₂.symm.le fun a _ ha2 =>
    hwr.mem_eq_of_frontier_eq hfr₂ a fun hm => Nat.not_lt_of_ge hm.1 (ha2.trans_le hcl)
  obtain ⟨_, hxL, hxR⟩ := primCoordAt_one_vals c.seeds h1d x z hxq.symm
  refine Memory.FramedTriple.bind_same (c₂ := 0) (Memory.framedTriple_iff.mpr
    ⟨hwr.validHistory, hwr.cost_le, hwr.modifies, Memory.FramedTriple.pure
      ⟨hfr₂.trans hinv₁.fr_eq, hwf₂, hrdy₂, Nat.succ_le_succ hinv₁.acc_le,
        stageItemWin_snoc hst hinv₁.win hpres,
        StageItemsPrefixOf.snoc hew hst hinv₁.items hx_act (hxq.trans hz)
          (fun y hya hyq =>
            Fin.ext ((activeAt_one_block_iff c.seeds h1d u₁ z y (hyq.trans hz.symm)).mp hya).1)
          ?_ hpres⟩⟩)
  rw [hread]
  exact ⟨hf0.trans hxL.symm, hf1.trans hxR.symm, fun h1 => absurd h1 (Nat.lt_irrefl 1),
    (congrArg Fin.val (mem_activeAt_iff.mp hx_act).2).symm, rfl⟩

/-! ## Section 3: Canonical `base = 0` Geometry and Postcondition -/

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Canonical `base = 0` quotient-block, width, and pre-forest bounds for sentinel staging under
weak `U ≤ 2 ^ w`. -/
structure StageInitGeom (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop
    extends CoreForestGeom h w where
  /-- Constant `6` fits in a `w`-bit word. -/
  fit_six : Fits w 6
  /-- Twice the level-`0` branching factor is at most `2 ^ w`. -/
  two_B_le : 2 * 2 ^ (canonicalSchedule h).branchBits 0 ≤ 2 ^ w
  /-- Lower sentinel quotient block does not exceed the upper sentinel quotient block. -/
  qLo_le_qHi : U / 2 ^ (canonicalSchedule h).branchBits 0 ≤
    (U + n - 1) / 2 ^ (canonicalSchedule h).branchBits 0
  /-- Upper sentinel quotient block lies strictly below `routerRightUniv 0`. -/
  qHi_lt_r0 : (U + n - 1) / 2 ^ (canonicalSchedule h).branchBits 0 <
    (canonicalSchedule h).routerRightUniv 0
  /-- Level-`0` router right-half universe is strictly below `U`. -/
  r0_lt_U : (canonicalSchedule h).routerRightUniv 0 < U
  /-- Block count is at most `nFloor 1 + 2`. -/
  nb_le_nf : stageNumBlocks U n (canonicalSchedule h) ≤ (canonicalSchedule h).nFloor 1 + 2
  /-- Block count fits in the canonical item-buffer capacity `workMaxSubtreeItems`. -/
  nb_le_max : stageNumBlocks U n (canonicalSchedule h) ≤
    workMaxSubtreeItems (canonicalSchedule h)
  /-- Block count fits in a `w`-bit word. -/
  fit_nb : Fits w (stageNumBlocks U n (canonicalSchedule h))

private theorem stage_block_bounds (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    P.numNodes 1 = 2 ^ P.branchBits 0 ∧
    U / 2 ^ P.branchBits 0 ≤ (U + n - 1) / 2 ^ P.branchBits 0 ∧
    P.routerRightUniv 0 < U ∧
    stageNumBlocks U n P ≤ P.nFloor 1 + 2 ∧
    stageNumBlocks U n P ≤ workMaxSubtreeItems P := by
  intro P
  have hn2 := h.two_le_n
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hn1 : P.numNodes 1 = 2 ^ P.branchBits 0 := stage_numNodes_one_eq P
  have hnf_eq : P.nFloor 1 = n / 2 ^ P.branchBits 0 :=
    (canonicalSchedule_nFloor_div_eq h h1d).trans (congrArg (n / ·) hn1)
  have hnb_nf : stageNumBlocks U n P ≤ P.nFloor 1 + 2 :=
    stageNumBlocks_le_of hnf_eq.symm.le
  have hd1 : 1 ≤ P.delta 1 := delta_pos_of_le_depth h h1d
  refine ⟨hn1, Nat.div_le_div_right (by omega),
    (Nat.le_mul_of_pos_left _ Nat.two_pos).trans_lt (two_mul_routerRightUniv_zero_lt_univ h),
    hnb_nf, ?_⟩
  dsimp only [workMaxSubtreeItems, TreeSchedule.nHigh]
  rw [ite_eq_right Nat.one_ne_zero]
  omega

/-- Canonical `StageInitGeom` certificate under weak `U ≤ 2 ^ w`. -/
theorem canonical_stageInitGeom {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) : StageInitGeom h w := by
  let P := canonicalSchedule h
  have hfg := canonical_coreForestGeom h hU
  have hw11 := harvest_eleven_le_w h hU
  have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ w)
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  obtain ⟨hn1, hqle, hr0_lt, hnb_nf, hnb_max⟩ := stage_block_bounds h
  have hB_pos : 0 < 2 ^ P.branchBits 0 := Nat.two_pow_pos _
  have hB_le_n : 2 ^ P.branchBits 0 ≤ n := hn1.symm.le.trans hfg.n1_le_n
  have hpad : U + n ≤ 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
    ((congrArg₂ (· + ·) (canonicalSchedule_univ h) (canonicalSchedule_cap h)).symm.le.trans
      P.univ_le_padded).trans_eq P.two_pow_branchBits_mul_routerRightUniv_zero.symm
  have hqhi_lt : (U + n - 1) / 2 ^ P.branchBits 0 < P.routerRightUniv 0 :=
    (Nat.div_lt_iff_lt_mul hB_pos).mpr
      ((by omega : U + n - 1 < U + n).trans_le (hpad.trans_eq (Nat.mul_comm _ _)))
  exact { hfg with
    fit_six := (by decide : 6 < 8).trans_le h8
    two_B_le := (Nat.mul_le_mul_left 2 hB_le_n).trans (h2n.trans hU)
    qLo_le_qHi := hqle, qHi_lt_r0 := hqhi_lt, r0_lt_U := hr0_lt
    nb_le_nf := hnb_nf, nb_le_max := hnb_max
    fit_nb := (Nat.succ_le_of_lt ((Nat.sub_le _ _).trans_lt hqhi_lt)).trans_lt
      (hr0_lt.trans_le hU) }

/-- Canonical `base = 0` `StageInitCtx` anchored at `mem`'s primary-bank seed assignment. -/
noncomputable abbrev canonicalStageInitCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) (mem : ℕ → ℕ) : StageInitCtx (canonicalSchedule h) :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  { w := w, totalBits := forestBitOffOf P, seed0Off := seedBaseOffOf P 0
    clmulBase := tl.dfs.sc.clmulBase, scratchEnd := 0 + scratchWords P w
    buf := canonicalItemBuf h w 0
    seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w mem }

/-- Canonical `StageInitGeomOf` certificate for `canonicalStageInitCtx` under weak `U ≤ 2 ^ w`. -/
theorem canonical_stageInitGeomOf {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (mem : ℕ → ℕ) :
    StageInitGeomOf (canonicalStageInitCtx h w mem) := by
  let P := canonicalSchedule h
  have hg := canonical_stageInitGeom h hU
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hu_fb : U ≤ 2 ^ descFieldBits P :=
    (canonicalSchedule_univ h).symm.trans_le (Nat.le_pow_clog Nat.one_lt_two P.univ)
  have hq_r0 : P.quotOne ≤ P.routerRightUniv 0 :=
    Nat.le_mul_of_pos_left P.quotOne (Nat.two_pow_pos (P.idBits 1))
  have hs0 := seedNodeBitOff_add_le_workSubtreeItemsOffOf P 0 (Nat.zero_le _) (P.numNodes_pos 0)
  simp only [seedNodeBitOff, seedLevelBaseOff, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hs0
  exact
    { r0_le_pow := hg.r0_lt_U.le.trans hU
      id1_le_fb := (canonical_idBits_le_descFieldBits h le_rfl h1d).2
      quotOne_le_fb := (hq_r0.trans hg.r0_lt_U.le).trans hu_fb
      numNodes1_le_fb := (hg.n1_le_n.trans
        ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ)).trans hu_fb
      seed0_le_items := hs0
      clmul_le_stream := le_rfl }

/-- Flat `base = 0` postcondition after staging every initial sentinel key routed to level-`1` root
`u₁` into `canonicalItemBuf h w 0` with tag `(0, 0)`. -/
structure StageInitPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (s₀ : Memory.State)
    (len : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  fr_eq : s'.frontier = s₀.frontier
  /-- Pre-forest `SeedEvalReady` (including `ClmulTabRep`) holds on `s'`. -/
  ready : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
    (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    0 (canonicalSchedule h).cap s'
  /-- Projected `coreView` changes only in `CoreRegion.scratch` and `CoreRegion.items`. -/
  core_mod : ModifiesStore (harvestFootprint ∅) (coreView h w 0 s₀.mem) (coreView h w 0 s'.mem)
  /-- Primary-bank (`useAlt = 0`) extracted seed assignment is unchanged. -/
  seeds_eq : extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
      (canonicalSchedule h).cap w s'.mem =
    extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
      (canonicalSchedule h).cap w s₀.mem
  /-- Slots `[0, len)` enumerate the initial sentinel keys active at `(1, u₁)` with tag `(0, 0)`. -/
  items :
    let P := canonicalSchedule h
    let g := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w s₀.mem
    let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    ∃ origKey : Fin len → Fin P.paddedUniv,
      Function.Injective origKey ∧
      Finset.univ.image origKey = g.activeAt (P.paddedDom P.initPaddedDict) 1 h1d u₁ ∧
      ∀ i : Fin len,
        PrimTupAt g h1d (readItemTuple (canonicalItemBuf h w 0) s'.mem i.val) (origKey i) (0, 0)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
