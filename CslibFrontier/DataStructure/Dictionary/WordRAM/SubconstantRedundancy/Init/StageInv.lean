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
import Mathlib.Tactic.Linarith

/-!
# Sentinel-Staging Geometry, Feistel Inversion, and Loop-Prefix Invariant

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5, Algorithm 4). Supplies the
quotient-block geometry `StageInitGeom`, the level-`0 → 1` Feistel-inversion prefix invariant
`StageInitInv`, the staging postcondition `StageInitPost`, and the invariant lifecycle and
single-tuple emission triple consumed by `Init.StageStep` and `Init.Stage`.

## Main definitions

* `stageNumBlocks`, `stageTopSeed`, `stageTopRem`: quotient-block count covering `[U, U + n)`,
  level-`0` router seed projection, and inverted remainder `u₁ ^^^ routerRound 0 θ z`.
* `StageInitGeom`: canonical `base = 0` quotient-block, width, and pre-forest bounds extending
  `Layout.CoreForestGeom` under weak `U ≤ 2 ^ w`.
* `StageItemsPrefix`, `StageInitInv`: non-exposed item-buffer prefix predicate and loop invariant
  after scanning `k` quotient blocks starting at `U / 2 ^ branchBits 0`.
* `StageInitPost`: `base = 0` postcondition for staging all initial sentinel keys routed to a
  single level-`1` root `u₁` into `SubtreeSample.canonicalItemBuf`, including
  `ModifiesStore (SubtreePrePass.harvestFootprint ∅)` on `coreView h w 0`, preserved
  `extractAllSeeds`, and injective `origKey` with `PrimTupAt` tag `(0, 0)`.

## Main results

* `topRouterSeed_extractAllSeeds`, `canonical_stageInitGeom`: level-`0` router-seed extraction
  identity and canonical `StageInitGeom` certificate under `U ≤ 2 ^ w`.
* `StageInitInv.zero`, `StageInitInv.of_ge`, `StageInitInv.skip`, `StageInitInv.to_post`:
  initialization, above-`streamBase` transport, out-of-range block skip, and exit-to-`StageInitPost`
  closure for `StageInitInv`.
* `stageInit_emit_ft`: `24`-step `Memory.FramedTriple` appending one in-range inverted sentinel
  tuple with tag `(0, 0)` to `canonicalItemBuf h w 0` and advancing `StageInitInv`.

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
open Ops (two_mul_routerRightUniv_zero_lt_univ)
open RouterEvalProg (extractNodeSeed extractRouterSeed)
open SubtreePrePass (ItemWindowFrame canonical_harvestItemBounds harvestFootprint
  harvest_eleven_le_w)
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

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Canonical `base = 0` quotient-block, width, and pre-forest bounds for sentinel staging under
weak `U ≤ 2 ^ w`. -/
structure StageInitGeom (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop
    extends CoreForestGeom h w where
  /-- Word width is positive. -/
  w_pos : 0 < w
  /-- Constant `6` fits in a `w`-bit word. -/
  fit_six : Fits w 6
  /-- Level-`1` node count equals `2 ^ branchBits 0`. -/
  n1_eq : (canonicalSchedule h).numNodes 1 = 2 ^ (canonicalSchedule h).branchBits 0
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
  /-- Pre-forest bitstream length is positive. -/
  fbo_pos : 0 < forestBitOffOf (canonicalSchedule h)
  /-- Level-`0` router seed slice ends at or before `forestBitOffOf`. -/
  seed0_fbo : seedBaseOffOf (canonicalSchedule h) 0 + (canonicalSchedule h).routerSeedBits 0 ≤
    forestBitOffOf (canonicalSchedule h)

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
  have hn1 : P.numNodes 1 = 2 ^ P.branchBits 0 := by
    rw [P.numNodes_succ 0, P.numNodes_zero, Nat.one_mul, TreeSchedule.branchFactor]
  have hB_pos : 0 < 2 ^ P.branchBits 0 := Nat.two_pow_pos _
  have hnf_eq : P.nFloor 1 = n / 2 ^ P.branchBits 0 :=
    (canonicalSchedule_nFloor_div_eq h h1d).trans (congrArg (n / ·) hn1)
  have hq_span : (U + n - 1) / 2 ^ P.branchBits 0 ≤ U / 2 ^ P.branchBits 0 + P.nFloor 1 + 1 := by
    generalize hhi_def : U + n - 1 = hi
    have hhi_s : hi + 1 = U + n := by omega
    have hdmL := Nat.mod_add_div U (2 ^ P.branchBits 0)
    have hdmH : 2 ^ P.branchBits 0 * (hi / 2 ^ P.branchBits 0) ≤ hi :=
      (Nat.le_add_left _ _).trans_eq (Nat.mod_add_div hi _)
    have hdmN := Nat.mod_add_div n (2 ^ P.branchBits 0)
    have ⟨hrL, hrN⟩ := And.intro (Nat.mod_lt U hB_pos) (Nat.mod_lt n hB_pos)
    by_contra hgt
    have hm := Nat.mul_le_mul_left (2 ^ P.branchBits 0)
      (by omega : U / 2 ^ P.branchBits 0 + P.nFloor 1 + 2 ≤ hi / 2 ^ P.branchBits 0)
    rw [hnf_eq, Nat.mul_add, Nat.mul_add, Nat.mul_two] at hm
    omega
  have hnb_nf : stageNumBlocks U n P ≤ P.nFloor 1 + 2 := by
    dsimp only [stageNumBlocks]
    omega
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
    (Nat.div_lt_iff_lt_mul hB_pos).mpr ((by omega : U + n - 1 < U + n).trans_le (by nlinarith))
  have hsch : schemeBitOffOf P ≤ forestBitOffOf P := coreStreamCut_mono h (by decide : 3 ≤ 23)
  have hs0 := seedNodeBitOff_add_le_workSubtreeItemsOffOf P 0 (Nat.zero_le _) (P.numNodes_pos 0)
  simp only [seedNodeBitOff, seedLevelBaseOff, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hs0
  have hit_fbo : workSubtreeItemsOffOf P ≤ forestBitOffOf P :=
    coreStreamCut_mono h (by decide : 16 ≤ 23)
  exact { hfg with
    w_pos := by omega, fit_six := (by decide : 6 < 8).trans_le h8, n1_eq := hn1
    two_B_le := (Nat.mul_le_mul_left 2 hB_le_n).trans (h2n.trans hU)
    qLo_le_qHi := hqle, qHi_lt_r0 := hqhi_lt, r0_lt_U := hr0_lt
    nb_le_nf := hnb_nf, nb_le_max := hnb_max
    fit_nb := (Nat.succ_le_of_lt ((Nat.sub_le _ _).trans_lt hqhi_lt)).trans_lt
      (hr0_lt.trans_le hU)
    fbo_pos := (Nat.succ_pos (sentCountBitsOf P)).trans_le hsch
    seed0_fbo := hs0.trans hit_fbo }

/-! ## Section 2: Loop-Prefix Invariant, Postcondition, and Emission Triple -/

/-- Non-exposed predicate asserting that `canonicalItemBuf h w 0` slots `[0, acc)` injectively
enumerate all initial sentinel keys active at `(1, u₁)` in quotient blocks `< bound` with
`PrimTupAt` tag `(0, 0)`. -/
def StageItemsPrefix (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (g : (canonicalSchedule h).SeedAssignment)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (bound acc : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  ∃ origKey : Fin acc → Fin P.paddedUniv,
    Function.Injective origKey ∧
    (∀ y, (∃ i, origKey i = y) ↔
      y ∈ g.activeAt (initDom P) 1 h1d u₁ ∧ y.val / 2 ^ P.branchBits 0 < bound) ∧
    ∀ i : Fin acc,
      PrimTupAt g h1d (readItemTuple (canonicalItemBuf h w 0) mem i.val) (origKey i) (0, 0)

/-- Loop invariant after scanning `k` quotient blocks starting at `U / 2 ^ branchBits 0` and
emitting `acc` sentinel tuples for level-`1` root `u₁`. -/
structure StageInitInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (s₀ : Memory.State)
    (k acc : ℕ) (t : Memory.State) : Prop where
  /-- Memory frontier matches `s₀`. -/
  fr_eq : t.frontier = s₀.frontier
  /-- Current memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w t
  /-- Pre-forest `SeedEvalReady` holds on `t`. -/
  ready : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
    (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    0 (canonicalSchedule h).cap t
  /-- At most one sentinel tuple is emitted per scanned quotient block. -/
  acc_le : acc ≤ k
  /-- Bitstream agrees with `s₀` outside item-buffer slots `[0, acc)`. -/
  win : ItemWindowFrame h w 0 0 acc s₀.mem t.mem
  /-- Emitted slots `[0, acc)` cover all active sentinels in blocks `< U / B₀ + k`. -/
  items : StageItemsPrefix h w
    (extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
      (canonicalSchedule h).cap w s₀.mem)
    u₁ (U / 2 ^ (canonicalSchedule h).branchBits 0 + k) acc t.mem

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

/-- Establish `StageInitInv` at `k = 0`, `acc = 0` before scanning the first quotient block. -/
theorem StageInitInv.zero {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {s₀ : Memory.State} (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hwf : Memory.WellFormed w s₀)
    (hrdy₀ : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      0 (canonicalSchedule h).cap s₀) :
    StageInitInv h w u₁ s₀ 0 0 s₀ := by
  refine ⟨rfl, hwf, hrdy₀, le_rfl, fun _ _ _ => rfl, Fin.elim0, fun i => i.elim0,
    fun y => ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨hya, hlt⟩ => ?_⟩, fun i => i.elim0⟩
  have hlo : U ≤ y.val := (canonicalSchedule_univ h).symm.le.trans
    ((mem_initDom_iff (canonicalSchedule h) y).mp (mem_activeAt_iff.mp hya).1).1
  exact False.elim (Nat.not_le_of_lt (hlt.trans_eq (Nat.add_zero _)) (Nat.div_le_div_right hlo))

/-- Close `StageInitInv` at `k = stageNumBlocks U n P` into `StageInitPost`. -/
theorem StageInitInv.to_post {w len : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {s₀ t : Memory.State}
    (hinv : StageInitInv h w u₁ s₀ (stageNumBlocks U n (canonicalSchedule h)) len t)
    (hfr : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hmod : Memory.Modifies (Ops.queryModSet h w 0) s₀ t) :
    StageInitPost h w u₁ s₀ len t := by
  let P := canonicalSchedule h
  let B := 2 ^ P.branchBits 0
  obtain ⟨_, hqle₀, _, _, hnb_max⟩ := stage_block_bounds h
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hinv.fr_eq, hinv.ready,
    hinv.win.to_coreModifies hmod hfr (hinv.acc_le.trans hnb_max),
    hinv.win.extractAllSeeds_eq, ok, hinj, Finset.ext fun y => ?_, htup⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hmem]
  refine ⟨And.left, fun hya => ⟨hya, ?_⟩⟩
  have hhi : y.val < U + n := ((mem_initDom_iff P y).mp (mem_activeAt_iff.mp hya).1).2.trans_eq
    (congrArg₂ (· + ·) (canonicalSchedule_univ h) (canonicalSchedule_cap h))
  have hq : y.val / B ≤ (U + n - 1) / B := Nat.div_le_div_right (by omega)
  have hqle : U / B ≤ (U + n - 1) / B := hqle₀
  change y.val / B < U / B + ((U + n - 1) / B - U / B + 1)
  omega

/-- Transport `StageInitInv` across a scratch-only write preserving all words from `streamBase`. -/
theorem StageInitInv.of_ge {w k acc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {s₀ t t₁ : Memory.State}
    (hinv : StageInitInv h w u₁ s₀ k acc t) (hfr₁ : t₁.frontier = t.frontier)
    (hwf₁ : Memory.WellFormed w t₁)
    (hrdy₁ : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      0 (canonicalSchedule h).cap t₁)
    (hge : ∀ a, (canonicalTreeLayout h w 0).mm.streamBase ≤ a → t₁.mem a = t.mem a) :
    StageInitInv h w u₁ s₀ k acc t₁ := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hfr₁.trans hinv.fr_eq, hwf₁, hrdy₁, hinv.acc_le,
    fun o wd hd => (readBitsAt_congr_ge hge).trans (hinv.win o wd hd),
    ok, hinj, hmem, fun i => ?_⟩
  rw [readItemTuple_congr fun _ _ _ _ => readBitsAt_congr_ge hge]
  exact htup i

/-- Advance `StageInitInv` past quotient block `z` without emitting when its inverted candidate lies
outside `[U, U + n)`. -/
theorem StageInitInv.skip {w k acc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {s₀ t : Memory.State}
    (hinv : StageInitInv h w u₁ s₀ k acc t)
    (z : Fin ((canonicalSchedule h).routerRightUniv 0))
    (hz : z.val = U / 2 ^ (canonicalSchedule h).branchBits 0 + k)
    (hout :
      let P := canonicalSchedule h
      let g := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w s₀.mem
      ¬(U ≤ stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 ∧
        stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 < U + n)) :
    StageInitInv h w u₁ s₀ (k + 1) acc t := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hinv.items
  refine ⟨hinv.fr_eq, hinv.wf, hinv.ready, hinv.acc_le.trans (Nat.le_succ k), hinv.win,
    ok, hinj, fun y => ⟨fun hy => ⟨((hmem y).mp hy).1, Nat.lt_succ_of_lt ((hmem y).mp hy).2⟩,
      fun ⟨hya, hlt⟩ => (hmem y).mpr ⟨hya, (Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right
        fun heq => ?_⟩⟩, htup⟩
  obtain ⟨_, h1, h2⟩ := (activeAt_one_block_iff _
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ z y (heq.trans hz.symm)).mp hya
  exact hout ⟨(canonicalSchedule_univ h).symm.le.trans h1,
    h2.trans_eq (congrArg₂ (· + ·) (canonicalSchedule_univ h) (canonicalSchedule_cap h))⟩

private theorem StageItemsPrefix.snoc {w q acc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {g : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {m₁ m₂ : ℕ → ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    (hp : StageItemsPrefix h w g u₁ q acc m₁)
    (hx_act : x ∈ g.activeAt (initDom (canonicalSchedule h)) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
    (hxq : x.val / 2 ^ (canonicalSchedule h).branchBits 0 = q)
    (huniq : ∀ y ∈ g.activeAt (initDom (canonicalSchedule h)) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
      y.val / 2 ^ (canonicalSchedule h).branchBits 0 = q → y = x)
    (htup_x : PrimTupAt g (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      (readItemTuple (canonicalItemBuf h w 0) m₂ acc) x (0, 0))
    (hpres : ∀ off wd, off + wd ≤ itemSlotBitOff (canonicalItemBuf h w 0) acc ∨
        itemDoneBitOff (canonicalItemBuf h w 0) acc ≤ off →
      readBitsAt (canonicalItemBuf h w 0).streamBase off wd w m₂ =
        readBitsAt (canonicalItemBuf h w 0).streamBase off wd w m₁) :
    StageItemsPrefix h w g u₁ (q + 1) (acc + 1) m₂ := by
  obtain ⟨ok, hinj, hmem, htup⟩ := hp
  have hfresh (i : Fin acc) : ok i ≠ x := fun he =>
    Nat.ne_of_lt ((hmem x).mp ⟨i, he⟩).2 hxq
  let ok' : Fin (acc + 1) → Fin (canonicalSchedule h).paddedUniv :=
    fun i => if hi : i.val < acc then ok ⟨i.val, hi⟩ else x
  have hib := canonical_harvestItemBounds h w 0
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
    · rw [dite_eq_left hi, readItemTuple_congr fun o wd _ hup =>
        hpres o wd (Or.inl (hup.trans ((hib.done_le_succ i.val).trans (hib.slot_mono hi))))]
      exact htup ⟨i.val, hi⟩
    · rw [dite_eq_right hi, show i.val = acc by omega]
      exact htup_x

/-- Append the in-range inverted sentinel tuple for quotient block `z` at slot `acc` with tag
`(0, 0)`, advancing `StageInitInv` from `k` to `k + 1` in `24` memory steps. -/
theorem stageInit_emit_ft {w k acc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) {s₀ t₁ : Memory.State}
    (hinv₁ : StageInitInv h w u₁ s₀ k acc t₁)
    (hv₁ : ItemBufValid w (forestBitOffOf (canonicalSchedule h)) (acc + 1)
      (canonicalItemBuf h w 0) t₁)
    (z : Fin ((canonicalSchedule h).routerRightUniv 0))
    (hz : z.val = U / 2 ^ (canonicalSchedule h).branchBits 0 + k)
    (hin :
      let P := canonicalSchedule h
      let g := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w s₀.mem
      U ≤ stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 ∧
      stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0 < U + n) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    let tup : ItemTuple :=
      ⟨z.val &&& ((1 <<< P.idBits 1) - 1), z.val >>> P.idBits 1, 0, u₁.val, 0, 0⟩
    Memory.FramedTriple w t₁
      (writeItemTupleGenProg ((canonicalItemBuf h w 0, acc), tup) >>= fun _ => pure (acc + 1))
      24 (Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 w))
      (StageInitInv h w u₁ s₀ (k + 1)) := by
  intro P sb tup
  let g := extractAllSeeds P 0 sb P.cap w s₀.mem
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hin_lo, hin_hi⟩ := hin
  obtain ⟨hn1, _, hr0_lt, _, _⟩ := stage_block_bounds h
  have hrem_lt : stageTopRem P g u₁ z < 2 ^ P.branchBits 0 :=
    Nat.xor_lt_two_pow (u₁.isLt.trans_eq hn1) (P.routerRound 0 (stageTopSeed P g) z).isLt
  have hsum : P.univ + P.cap = U + n :=
    congrArg₂ (· + ·) (canonicalSchedule_univ h) (canonicalSchedule_cap h)
  let x : Fin P.paddedUniv := ⟨stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0,
    (hin_hi.trans_eq hsum.symm).trans_le P.univ_le_padded⟩
  have hxq : x.val / 2 ^ P.branchBits 0 = z.val := by
    change (stageTopRem P g u₁ z + z.val * 2 ^ P.branchBits 0) / 2 ^ P.branchBits 0 = z.val
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hx_act : x ∈ g.activeAt (initDom P) 1 h1d u₁ :=
    (activeAt_one_block_iff g h1d u₁ z x hxq).mpr
      ⟨rfl, (canonicalSchedule_univ h).le.trans hin_lo, hin_hi.trans_eq hsum.symm⟩
  have hf0 : z.val &&& ((1 <<< P.idBits 1) - 1) = z.val % 2 ^ P.idBits 1 := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hf1 : z.val >>> P.idBits 1 = z.val / 2 ^ P.idBits 1 := Nat.shiftRight_eq_div_pow _ _
  have hu_fb : U ≤ 2 ^ descFieldBits P :=
    (canonicalSchedule_univ h).symm.trans_le (Nat.le_pow_clog Nat.one_lt_two P.univ)
  have hlt : tup.ltPow (descFieldBits P) :=
    ⟨hf0.trans_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (canonical_idBits_le_descFieldBits h le_rfl h1d).2)),
      hf1.trans_lt (((Nat.div_le_self _ _).trans_lt (z.isLt.trans hr0_lt)).trans_le hu_fb),
      Nat.two_pow_pos _,
      ((u₁.isLt.trans_le (Ops.canonical_numNodes_le_n h h1d)).trans_le
        ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ)).trans_le hu_fb,
      Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  obtain ⟨hew, _, hfbw, hst, hbd, _, hfr_t⟩ := hv₁
  have hwr := writeItemTupleGenProg_framedTriple hew hfbw hst hbd hinv₁.wf hfr_t hlt
  obtain ⟨_, hfr₂, hwf₂, hread, hpres⟩ := hwr.post
  have hrdy₂ := hinv₁.ready.congr_outside hfr₂.symm.le fun a _ ha2 =>
    hwr.mem_eq_of_frontier_eq hfr₂ a fun hm => Nat.not_lt_of_ge hm.1 ha2
  obtain ⟨_, hxL, hxR⟩ := primCoordAt_one_vals g h1d x z hxq.symm
  refine Memory.FramedTriple.bind_same (c₂ := 0) (Memory.framedTriple_iff.mpr
    ⟨hwr.validHistory, hwr.cost_le, hwr.modifies, Memory.FramedTriple.pure
      ⟨hfr₂.trans hinv₁.fr_eq, hwf₂, hrdy₂, Nat.succ_le_succ hinv₁.acc_le,
        hinv₁.win.snoc_emit (Nat.zero_le acc) hpres,
        StageItemsPrefix.snoc hinv₁.items hx_act (hxq.trans hz)
          (fun y hya hyq =>
            Fin.ext ((activeAt_one_block_iff g h1d u₁ z y (hyq.trans hz.symm)).mp hya).1)
          ?_ hpres⟩⟩)
  rw [hread]
  exact ⟨hf0.trans hxL.symm, hf1.trans hxR.symm, fun h1 => absurd h1 (Nat.lt_irrefl 1),
    (congrArg Fin.val (mem_activeAt_iff.mp hx_act).2).symm, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
