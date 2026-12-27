/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.StaticTables
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RouteZero
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.PMF.Independence
import Mathlib.Tactic.Linarith

/-!
# Overflow-Free Sentinel Top-Router Sampling on `coreSig`

Original formalization infrastructure for sampling the initial level-`0` router seed of the
subconstant-redundancy dynamic dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5,
Algorithm 4) on the two-port `coreSig` interface (`CorePort.cfg` read-only, `CorePort.core`
anchored at `base = 0`), over `Basis.exact` with `¬ReadsWidth`.

`exists_sampleTopRouterSentinel_core` is a strictly parameter-free emitter that loads `17`
configuration words (including `coreWords` for the callee frontier register, plus `0` for
`scratchBase` and `1` to form `U = (U - 1) + 1`), reads canonical `LevelDesc` rows `0` and `1`
via `Ops.buildPrimZeroOneGenProg` and `readLevelDescGenProg`, and invokes
`SeedSampleTop.exists_sampleTopRouterRange_code` on the all-sentinel range `[U, U + n)` under
`Fits w U` and `V ≤ 2 ^ w` — without requiring `Fits w (U + n)`, so `2 ^ w - n ≤ U < 2 ^ w` is
supported. It draws a good level-`0` seed with exact `queryGoodOrArb 0` law on
`primSetZero P (P.paddedDom P.initPaddedDict)` in
`cTop * n * (routerRoundCostBound P 0 P.cap + 1)` expected steps, updates only row `0` of
`extractAllSeeds`, and frames every `width ≤ w` bitstream read outside the level-`0` seed and
`workBucketCntOffOf`.

## Main definitions

* `TopRouterSentinelPost`: flat `base = 0` per-outcome memory postcondition for sentinel top-router
  sampling (`ClmulTabRep`, seed goodness, `replaceSeedRow` equality on `extractAllSeeds`, bit frame,
  and `tail_eq` at and above `coreWords h w`).

## Main results

* `exists_sampleTopRouterSentinel_core`: parameter-free, `¬ReadsWidth` two-port `CodeExecDist`
  emitter sampling the initial sentinel top-level router seed under `Fits w U` and `V ≤ 2 ^ w` in
  `cTop * n * (routerRoundCostBound P 0 P.cap + 1)` expected steps.

## Implementation notes

Two closing unconditional `private example`s compose `exists_initStaticTables_core` (from
`CslibFrontier/DataStructure/Dictionary/WordRAM/SubconstantRedundancy/Init/StaticTables.lean`)
with `exists_sampleTopRouterSentinel_core` over dirty (all-`1`) `CorePort.core` memory: a
`depth = 2` overflow-boundary regime (`U = 2 ^ w - 1`, `¬Fits w (U + n)`) at both `V = 1` and
`V = 2 ^ w - 1` verifying `StaticInitPost.congr_of_bits`, the exact product law of
`(scheme, g₀)`, and flat lowering at `base = 2` via `Code.mapPort` and
`compilePhysToFlat_execDist`; and a `4 ≤ depth` regime via `Ops.exists_validRegime_four_le_depth`
exercising the `3 ≤ depth` DFS lookup-table branch.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_ofCode readsWidth_op)
open Cslib.WordRAM.AddressSpace.Data (embedWordRAM_addressSpaces_self)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg (extractNodeSeed)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleTop
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.Probability.PMF (RepInv map_bind_pair_eq_of_fixed_second map_congr_on_support)
open scoped ENNReal

/-! ## Section 1: Contract, Geometry, Sentinel Set, and Seed-Row Congruence -/

section Contract

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Flat `base = 0` per-outcome memory postcondition produced by
`exists_sampleTopRouterSentinel_core` on `CorePort.core`. -/
structure TopRouterSentinelPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem₀ mem₁ : ℕ → ℕ) : Prop where
  /-- Shared Four-Russians `clmul` lookup table is preserved at `base = 0`. -/
  clmul : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w mem₁
  /-- Sampled level-`0` seed is good on the initial all-sentinel primitive set. -/
  seed_good : (canonicalSchedule h).IsGoodNodeSeed 0
    (extractNodeSeed (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
      (seedBaseOffOf (canonicalSchedule h) 0) (canonicalSchedule h).cap w mem₁)
    (primSetZero (canonicalSchedule h)
      ((canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict))
  /-- Full primary seed assignment equals `mem₀`'s with only row `0` replaced. -/
  seeds_eq : extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
      (canonicalSchedule h).cap w mem₁ =
    replaceSeedRow
      (extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
        (canonicalSchedule h).cap w mem₀) 0
      (fun _ => extractNodeSeed (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) 0) (canonicalSchedule h).cap w mem₁)
  /-- Every `width ≤ w` bitstream read outside the level-`0` seed and bucket counters matches. -/
  bit_frame : ∀ off width, off < layoutTotalBits h → width ≤ w →
    (off + width ≤ seedBaseOffOf (canonicalSchedule h) 0 ∨
      seedBaseOffOf (canonicalSchedule h) 0 + (canonicalSchedule h).routerSeedBits 0 ≤ off) →
    (off + width ≤ workBucketCntOffOf (canonicalSchedule h) ∨
      workBucketCntOffOf (canonicalSchedule h) +
        2 ^ (canonicalSchedule h).branchBits 0 * ptrBitsOf (canonicalSchedule h) ≤ off) →
    readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off width w mem₁ =
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off width w mem₀
  /-- Every word at or above `coreWords h w` is unchanged from `mem₀`. -/
  tail_eq : ∀ a, coreWords h w ≤ a → mem₁ a = mem₀ a

private theorem numNodes_one_eq (P : TreeSchedule) : P.numNodes 1 = 2 ^ P.branchBits 0 := by
  rw [P.numNodes_succ 0, P.numNodes_zero, one_mul, TreeSchedule.branchFactor]

private structure TopGeom (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop
    extends CoreForestGeom h w where
  w_pos : 0 < w
  seed0_lo : seedRegionOffOf (canonicalSchedule h) ≤ seedBaseOffOf (canonicalSchedule h) 0
  seed0_alt : seedBaseOffOf (canonicalSchedule h) 0 + (canonicalSchedule h).routerSeedBits 0 ≤
    altSeedRegionOffOf (canonicalSchedule h)
  alt_wb : altSeedRegionOffOf (canonicalSchedule h) ≤ workBucketCntOffOf (canonicalSchedule h)
  wb_fbo : workBucketCntOffOf (canonicalSchedule h) +
    2 ^ (canonicalSchedule h).branchBits 0 * ptrBitsOf (canonicalSchedule h) ≤
    forestBitOffOf (canonicalSchedule h)
  fbo_lt : forestBitOffOf (canonicalSchedule h) < layoutTotalBits h
  rpv_lt : rootPoolValOff (canonicalTreeLayout h w 0).fe < layoutTotalBits h

private theorem canonical_topGeom {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) : TopGeom h w := by
  let P := canonicalSchedule h
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hfbo_lt_tb := forestBitOff_lt_layoutTotalBits h
  obtain ⟨hv1, hv2, hv3⟩ := valStore_subregion_le h
  have hrpv_le : rootPoolValOff (canonicalTreeLayout h w 0).fe ≤ layoutTotalBits h - 1 :=
    (hv1.trans hv2).trans hv3
  have hs0 := (seedNodeBitOff_bounds P 0 (Nat.zero_le _) 0 (P.numNodes_pos 0)).2
  simp only [↓reduceIte, seedNodeBitOff, seedLevelBaseOff, Nat.zero_mul, Nat.add_zero] at hs0
  exact { canonical_coreForestGeom h hU with
    w_pos := Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (by omega))
    seed0_lo := Nat.le_add_right _ _
    seed0_alt := hs0
    alt_wb := coreStreamCut_mono h (by decide : 5 ≤ 17)
    wb_fbo := (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((numNodes_one_eq P).symm.le.trans (le_max_left _ _))) _).trans
      (coreStreamCut_mono h (by decide : 18 ≤ 23))
    fbo_lt := hfbo_lt_tb
    rpv_lt := by omega }

private theorem sentinel_primSet_eq (P : TreeSchedule) :
    let S_prim : Finset (P.PrimId 0) :=
      Finset.univ.image fun i : Fin P.cap =>
        FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
          ⟨P.univ + i.val, ((Nat.add_lt_add_left i.isLt P.univ).trans_le
            P.univ_le_padded).trans_eq P.two_pow_branchBits_mul_routerRightUniv_zero.symm⟩
    S_prim = primSetZero P (P.paddedDom P.initPaddedDict) ∧ P.validPrimBounds 0 S_prim := by
  intro S_prim
  have hpt (i : Fin P.cap) :
      FeistelPerm.mixedDomainEquiv (P.branchBits 0) (P.routerRightUniv 0)
        ⟨P.univ + i.val, ((Nat.add_lt_add_left i.isLt P.univ).trans_le
          P.univ_le_padded).trans_eq P.two_pow_branchBits_mul_routerRightUniv_zero.symm⟩ =
      (P.paddedToPrimZeroEquiv (P.sentinelKey i)).2 := by
    rcases he : P.paddedToPrimZeroEquiv (P.sentinelKey i) with ⟨u, lo, hi⟩
    obtain ⟨hlo, hhi⟩ := P.paddedToPrimZeroEquiv_snd (P.sentinelKey i) he
    rw [P.sentinelKey_val] at hlo hhi
    exact Prod.ext (Fin.ext ((FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans hlo.symm))
      (Fin.ext ((FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans hhi.symm))
  have hcard : S_prim.card = P.cap := by
    dsimp only [S_prim]
    rw [Finset.card_image_of_injective _ (fun _ _ hij => Fin.ext (Nat.add_left_cancel
      (Fin.mk.inj ((FeistelPerm.mixedDomainEquiv _ _).injective hij)))),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, (Nat.sub_le P.cap 1).trans_eq hcard.symm, hcard.le⟩
  ext y
  simp only [S_prim, primSetZero, P.paddedDom_initPaddedDict, Finset.mem_image, Finset.mem_map,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi⟩ => ⟨P.sentinelKey i, ⟨i, rfl⟩, (hpt i).symm.trans hi⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, (hpt i).trans hi⟩⟩

private theorem extractAllSeeds_replace_zero {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hg : TopGeom h w) {mem₀ mem₁ : ℕ → ℕ}
    (hbf : ∀ off width, off < layoutTotalBits h → width ≤ w →
      (off + width ≤ seedBaseOffOf (canonicalSchedule h) 0 ∨
        seedBaseOffOf (canonicalSchedule h) 0 + (canonicalSchedule h).routerSeedBits 0 ≤ off) →
      (off + width ≤ workBucketCntOffOf (canonicalSchedule h) ∨
        workBucketCntOffOf (canonicalSchedule h) +
          2 ^ (canonicalSchedule h).branchBits 0 * ptrBitsOf (canonicalSchedule h) ≤ off) →
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off width w mem₁ =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase off width w mem₀) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    extractAllSeeds P 0 sb P.cap w mem₁ =
      replaceSeedRow (extractAllSeeds P 0 sb P.cap w mem₀) 0
        (fun _ => extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w mem₁) := by
  intro P sb
  obtain ⟨hcl_w, hrt_w⟩ := Ops.canonical_seed_widths_le_w h hU
  have halt_wb := hg.alt_wb
  have hwb_fbo := hg.wb_fbo
  have hfbo_lt := hg.fbo_lt
  refine (replaceSeedRow_ext_iff (Nat.zero_le _) (fun i hi v hne => ?_) _).mpr (funext fun v => ?_)
  · have hhi_i := (seedNodeBitOff_bounds P 0 hi v.val v.isLt).2
    simp only [↓reduceIte] at hhi_i
    have hdisj := seedNodeBitOff_disjoint P 0 hi (Nat.zero_le _) v.isLt (P.numNodes_pos 0)
      (fun he => hne (congrArg Prod.fst he))
    have hs0 : seedNodeBitOff P 0 0 0 = seedBaseOffOf P 0 := by
      simp only [seedNodeBitOff, seedLevelBaseOff, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    rw [hs0, show P.nodeHashSeedBits 0 = P.routerSeedBits 0 from rfl] at hdisj
    dsimp only [P] at hhi_i hdisj
    exact extractNodeSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hrt_w i hlt).2 hdt, (hrt_w i hlt).1⟩)
      fun pos h1 h2 => by
        dsimp only [P] at h1 h2
        exact hbf pos 1 (by omega) hg.w_pos
          (hdisj.imp (fun _ => by omega) (fun _ => by omega)) (Or.inl (by omega))
  · have hv0 : v.val = 0 := Nat.lt_one_iff.mp (v.isLt.trans_eq P.numNodes_zero)
    dsimp only [extractAllSeeds, seedNodeBitOff, seedLevelBaseOff]
    rw [hv0, ite_eq_left rfl, Nat.zero_mul, Nat.add_zero]

end Contract

/-! ## Section 2: Parameter-Free Sentinel Top-Router Sampler -/

section Sampler

private def topSlots (i : Fin 17) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 37 | 4 => 38 | 5 => 39 | 6 => 40 | 7 => 18 | 8 => 19
  | 9 => 0 | 10 => 65 | 11 => 64 | 12 => 5 | 13 => 9 | 14 => 29 | 15 => 86 | _ => 87

private def topDeIdx (i : Fin 9) : Fin 20 := match i.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 17 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 8

private def topLocIdx : Fin 5 → Fin 38
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 17

private def topTrialIdx (i : Fin 33) : Fin 62 :=
  if i.val < 18 then ⟨20 + i.val, by omega⟩
  else match i.val with
    | 18 => 1 | 19 => 2 | 20 => 14 | 21 => 13 | 22 => 12
    | 23 => 11 | 24 => 9 | 25 => 10 | 26 => 15 | 27 => 16
    | 28 => 2 | 29 => 1 | 30 => 18 | 31 => 55 | _ => 46

private abbrev canonicalTopTrialInput {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : TopRouterTrialInput :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let sb := tl.mm.streamBase
  { env :=
      { rp := mkRouterEvalParams P 0 w sb (seedBaseOffOf P 0) tl.dfs.sc.clmulBase 0 P.cap
        cnt := ⟨w, sb, workBucketCntOffOf P, ptrBitsOf P, 2 ^ P.branchBits 0⟩
        branchBits := P.branchBits 0, keyStart := P.univ, len := P.cap
        nLow1 := P.nLow 1, nHigh1 := P.nHigh 1 }
    sb := { w := w, streamBase := sb, oneConst := 1 }
    seedBitOff := seedBaseOffOf P 0, seedBits := P.routerSeedBits 0 }

private theorem topTrial_enc_eq {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (g : Fin 62 → ℕ)
    (ht : ∀ i : Fin 17, i.val ≠ 9 → g ⟨i.val, by omega⟩ = canonicalCfgWord h w (topSlots i))
    (h9 : g ⟨9, by decide⟩ = U) (h18 : g ⟨18, by decide⟩ = 1)
    (hp0 : ∀ j : Fin 18, g ⟨20 + j.val, by omega⟩ =
      encPrimZeroOneParams (mkPrimZeroOneParams (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase (seedBaseOffOf (canonicalSchedule h) 0)
        (seedBaseOffOf (canonicalSchedule h) 1) ((canonicalSchedule h).nodeHashSeedBits 1)
        (canonicalTreeLayout h w 0).dfs.sc.clmulBase 0 (canonicalSchedule h).cap)
        ⟨j.val, by omega⟩)
    (hd0 : ∀ j : Fin 24, g ⟨38 + j.val, by omega⟩ =
      encLevelDesc (mkCanonicalLevelDesc (canonicalSchedule h)
        (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap 0) j) :
    (fun i => g (topTrialIdx i)) = encTopRouterTrialInput (canonicalTopTrialInput h w) := by
  let d := canonicalTopTrialInput h w
  let p0 := mkPrimZeroOneParams (canonicalSchedule h) w (canonicalTreeLayout h w 0).mm.streamBase
    (seedBaseOffOf (canonicalSchedule h) 0) (seedBaseOffOf (canonicalSchedule h) 1)
    ((canonicalSchedule h).nodeHashSeedBits 1) (canonicalTreeLayout h w 0).dfs.sc.clmulBase 0
    (canonicalSchedule h).cap
  have he {j : Fin 28} {v : ℕ} (hv : encTopRouterRangeEnv d.env j = v) :=
    hv.symm.trans (encTopRouterTrialInput_env d j).symm
  have hc {j : Fin 5} {v : ℕ} (hv : encBucketCntEnv d.env.cnt j = v) :=
    he ((encTopRouterRangeEnv_cnt d.env j).trans hv)
  exact funext (Fin.addCases (m := 18) (n := 15)
    (fun j => (((congrArg g (show topTrialIdx (Fin.castAdd 15 j) = ⟨20 + j.val, by omega⟩
        from ite_eq_left j.isLt)).trans (hp0 j)).trans
      (encPrimZeroOneParams_topRouter p0 j)).trans (he (encTopRouterRangeEnv_rp d.env j)))
    (fun
      | ⟨0, _⟩ => (ht 1 (by decide)).trans (hc (encBucketCntEnv_coord_0 d.env.cnt))
      | ⟨1, _⟩ => (ht 2 (by decide)).trans (hc (encBucketCntEnv_coord_1 d.env.cnt))
      | ⟨2, _⟩ => (ht 14 (by decide)).trans (hc (encBucketCntEnv_coord_2 d.env.cnt))
      | ⟨3, _⟩ => (ht 13 (by decide)).trans (hc (encBucketCntEnv_coord_3 d.env.cnt))
      | ⟨4, _⟩ => ((ht 12 (by decide)).trans (numNodes_one_eq _)).trans
          (hc (encBucketCntEnv_coord_4 d.env.cnt))
      | ⟨5, _⟩ => (ht 11 (by decide)).trans (he (encTopRouterRangeEnv_coord_23 d.env))
      | ⟨6, _⟩ => (h9.trans (canonicalSchedule_univ h).symm).trans
          (he (encTopRouterRangeEnv_coord_24 d.env))
      | ⟨7, _⟩ => (ht 10 (by decide)).trans (he (encTopRouterRangeEnv_coord_25 d.env))
      | ⟨8, _⟩ => (ht 15 (by decide)).trans (he (encTopRouterRangeEnv_coord_26 d.env))
      | ⟨9, _⟩ => (ht 16 (by decide)).trans (he (encTopRouterRangeEnv_coord_27 d.env))
      | ⟨10, _⟩ => (ht 2 (by decide)).trans (encTopRouterTrialInput_coord_28 d).symm
      | ⟨11, _⟩ => (ht 1 (by decide)).trans (encTopRouterTrialInput_coord_29 d).symm
      | ⟨12, _⟩ => h18.trans (encTopRouterTrialInput_coord_30 d).symm
      | ⟨13, _⟩ => ((hd0 17).trans (encLevelDesc_coord_17 _)).trans
          (encTopRouterTrialInput_coord_31 d).symm
      | ⟨14, _⟩ => ((hd0 8).trans (encLevelDesc_coord_8 _)).trans
          (encTopRouterTrialInput_coord_32 d).symm
      | ⟨k + 15, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 15 k))))

private def topLoadCode {r m : ℕ} (tmp : Fin m → Fin r) (hm : 20 ≤ m) :
    AddressSpace.Code coreSig .exact r :=
  .seq (.seq (.seq (emitCfgWords 17 topSlots (fun i => tmp ⟨i.val, by omega⟩))
      (.op (.const (tmp ⟨17, by omega⟩) 0)))
    (.op (.const (tmp ⟨18, by omega⟩) 1)))
    (.op (.exactBin .add (tmp ⟨9, by omega⟩) (tmp ⟨9, by omega⟩) (tmp ⟨18, by omega⟩)))

private theorem topLoad_exec {U V n R p_min q_min p_max q_max r m w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U) (hV : V ≤ 2 ^ w)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : 20 ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    ∃ x₁, CoreStep w (coreWords h w) tmp (topLoadCode tmp hm) x x₁ 37 ∧
      (x₁.addressSpaces .core).mem = (x.addressSpaces .core).mem ∧
      (∀ i : Fin 17, i.val ≠ 9 →
        x₁.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (topSlots i)) ∧
      x₁.regs (tmp ⟨9, by omega⟩) = U ∧ x₁.regs (tmp ⟨17, by omega⟩) = 0 ∧
      x₁.regs (tmp ⟨18, by omega⟩) = 1 ∧
      x₁.regs ∘ (fun i => tmp ⟨(topDeIdx i).val, by omega⟩) =
        Ops.encDescLookupEnv (Ops.descEnvOf (canonicalTreeLayout h w 0)) := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have h1_fit : Fits w 1 := (show 1 ≤ U by omega).trans_lt hfitU
  obtain ⟨y, hy, hys, hyout⟩ := loadCfg_step (L := coreWords h w) h hfitU.le hV topSlots
    (by decide) htmp (by omega) hx hcfg
  let r9 : Fin r := tmp ⟨9, by omega⟩
  let r17 : Fin r := tmp ⟨17, by omega⟩
  let r18 : Fin r := tmp ⟨18, by omega⟩
  have h1 := (hy.setOp ⟨17, by omega⟩ (CodeExecPeak.const (fits_zero w))).setOp ⟨18, by omega⟩
    (CodeExecPeak.const h1_fit)
  have hss (d : AddressSpace.Data CorePort r) (i : Fin r) (v : ℕ) : (d.set i v).regs i = v := by
    rw [AddressSpace.Data.set_regs, Function.update_self]
  have hr9 : ((y.set r17 0).set r18 1).regs r9 = U - 1 :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 9 ≠ 18))) _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 9 ≠ 17))) _ _).trans
        (hyout 9))
  have h2 := h1.setOp ⟨9, by omega⟩ (CodeExecPeak.exactBin (f := .add) (i := r9) (j := r18)
    (v := U) (congrArg some ((congrArg₂ (· + ·) hr9 (hss (y.set r17 0) r18 1)).trans
      (Nat.sub_add_cancel (by omega)))) hfitU)
  let x₁ := ((y.set r17 0).set r18 1).set r9 U
  have ht (i : Fin 17) (hne : i.val ≠ 9) :
      x₁.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (topSlots i) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne hne)) _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (Nat.lt_succ_of_lt i.isLt).ne)) _ _).trans
        ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne i.isLt.ne)) _ _).trans (hyout i)))
  have h17 : x₁.regs (tmp ⟨17, by omega⟩) = 0 :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 17 ≠ 9))) _ _).trans
      ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 17 ≠ 18))) _ _).trans
        (hss y r17 0))
  let de := Ops.descEnvOf (canonicalTreeLayout h w 0)
  have hsc := encSharedEvalScalars_of_cfg h
    (fun j => x₁.regs (tmp ⟨(topDeIdx (Fin.castAdd 2 j)).val,
      (topDeIdx (Fin.castAdd 2 j)).isLt.trans_le hm⟩))
    (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide)) h17
    (ht 4 (by decide)) (ht 5 (by decide)) (ht 6 (by decide))
  refine ⟨x₁, h2, congrArg AddressSpace.mem (congrFun hys .core), ht, hss _ r9 U,
    h17, (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 18 ≠ 9))) _ _).trans
      (hss (y.set r17 0) r18 1),
    funext (Fin.addCases (m := 7) (n := 2)
      (fun j => (hsc j).trans (Ops.encDescLookupEnv_sc de j).symm)
      (fun
        | ⟨0, _⟩ => (ht 7 (by decide)).trans (Ops.encDescLookupEnv_coord_7 de).symm
        | ⟨1, _⟩ => (ht 8 (by decide)).trans (Ops.encDescLookupEnv_coord_8 de).symm))⟩

private theorem exists_prepTopRouter_core :
    ∃ (nP cP : ℕ) (h62 : 62 ≤ nP)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nP ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nP ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (x : AddressSpace.Data CorePort r),
          Fits w U → V ≤ 2 ^ w → x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = w →
          coreWords h w ≤ (x.addressSpaces .core).frontier →
          LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
            (canonicalTreeLayout h w 0).mm.streamBase (descBaseOffOf (canonicalSchedule h))
            (descFieldBits (canonicalSchedule h)) w (canonicalSchedule h).cap
            (x.addressSpaces .core).mem →
          ∃ x₃, CoreStep w (coreWords h w) tmp (emit tmp hm) x x₃ cP ∧
            (x₃.addressSpaces .core).mem = (x.addressSpaces .core).mem ∧
            x₃.regs (tmp ⟨0, by omega⟩) = coreWords h w ∧
            x₃.regs ∘ (fun i => tmp ⟨(topTrialIdx i).val, by omega⟩) =
              WordEncoding.encode (canonicalTopTrialInput h w) := by
  obtain ⟨nB, cB, eB, hB⟩ := Ops.realizesBounded_buildPrimZeroOneGen
  obtain ⟨nR, cR, eR, hR⟩ := realizesBounded_readLevelDescGen
  have ⟨hde, hlc⟩ : (∀ i, 0 < (topDeIdx i).val) ∧ (∀ i, 0 < (topLocIdx i).val) := by decide
  refine ⟨max (20 + (30 + nB + 1)) (38 + (24 + nR + 1)), 37 + cB * 97 + cR * 49, by omega,
    fun tmp hm => .seq (.seq (topLoadCode tmp (by omega))
        (AddressSpace.Code.ofCode .core rfl (eB (tmp ⟨0, by omega⟩)
          (fun i => tmp ⟨(topDeIdx i).val, by omega⟩)
          (fun j : Fin (30 + nB + 1) => tmp ⟨20 + j.val, by omega⟩))))
      (AddressSpace.Code.ofCode .core rfl (eR (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(topLocIdx i).val, by omega⟩)
        (fun j : Fin (24 + nR + 1) => tmp ⟨38 + j.val, by omega⟩))),
    fun tmp hm htmp => ?_⟩
  have ⟨hmB, hmR⟩ := And.intro (le_trans (le_max_left _ _) hm) (le_trans (le_max_right _ _) hm)
  have hnwB := spec_nrw_idx hB htmp hmB (by decide : 0 < 20) topDeIdx hde
  have hnwR := spec_nrw_idx hR htmp hmR (by decide : 0 < 38) topLocIdx hlc
  refine ⟨nrw_seq (nrw_seq (nrw_seq (nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _)
      (mt (readsWidth_op _).mp id)) (mt (readsWidth_op _).mp id))
      (mt (readsWidth_op _).mp fun h => StandardOp.noConfusion h)) hnwB) hnwR,
    fun {_ _ _ _ _ _ _ _ w} h x hfitU hV hx hcfg hw hfr hdesc => ?_⟩
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hg := canonical_topGeom h hfitU.le
  obtain ⟨x₁, hs₁, hm₁, ht₁, h9, h17, h18, hinB⟩ := topLoad_exec h hfitU hV htmp (by omega) hx hcfg
  have hfr₁ : x₁.regs (tmp ⟨0, by omega⟩) = coreWords h w := ht₁ 0 (by decide)
  obtain ⟨hpb, hftB⟩ := Ops.buildPrimZeroOne_raw_spec (s := memoryState (tmp ⟨0, by omega⟩)
    (x₁.toWordRAMData CorePort.core)) hfitU.le (hg.sp_le_cw.trans_eq hfr₁.symm)
    (Eq.mpr (congrArg (LevelDescTableRep P _ _ _ _ w P.cap) hm₁) hdesc)
  obtain ⟨p0, x₂, hs₂, ⟨hp0_eq, hst₂⟩, _, houtB, hkp₂⟩ := runDetIdx hB htmp hmB (by decide)
    topDeIdx hde hs₁.bounded (hs₁.width_eq.trans hw) (hfr.trans_eq hs₁.fr_eq.symm) hfr₁ hinB hpb
    hftB (fun _ _ ⟨_, ht⟩ => congrArg Memory.State.frontier ht)
  have hm₂ := (congrArg Memory.State.mem hst₂).trans hm₁
  have hfr₂ : x₂.regs (tmp ⟨0, by omega⟩) = coreWords h w := (hkp₂ 0).trans hfr₁
  let loc : LevelDescLoc := ⟨tl.mm.streamBase, descBaseOffOf P, descFieldBits P, w, 0⟩
  have hinR : x₂.regs ∘ (fun i => tmp ⟨(topLocIdx i).val, by omega⟩) = encLevelDescLoc loc :=
    funext fun
    | ⟨0, _⟩ => ((hkp₂ 2).trans (ht₁ 2 (by decide))).trans (encLevelDescLoc_coord_0 loc).symm
    | ⟨1, _⟩ => ((hkp₂ 7).trans (ht₁ 7 (by decide))).trans (encLevelDescLoc_coord_1 loc).symm
    | ⟨2, _⟩ => ((hkp₂ 8).trans (ht₁ 8 (by decide))).trans (encLevelDescLoc_coord_2 loc).symm
    | ⟨3, _⟩ => ((hkp₂ 1).trans (ht₁ 1 (by decide))).trans (encLevelDescLoc_coord_3 loc).symm
    | ⟨4, _⟩ => ((hkp₂ 17).trans h17).trans (encLevelDescLoc_coord_4 loc).symm
  obtain ⟨hfb_pos, hfb_w⟩ := canonical_descFieldBits_bounds h hfitU.le
  have hbd0 : descBaseOffOf P + (0 + 1) * (24 * descFieldBits P) ≤ forestBitOffOf P :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _).trans
      (Ops.canonical_descBase_le h)
  have hfr_s := hg.fr_fbo.trans_eq hfr₂.symm
  obtain ⟨d0, x₃, hs₃, ⟨hd0_eq, hst₃⟩, _, houtR, hkp₃⟩ := runDetIdx hR htmp hmR (by decide)
    topLocIdx hlc hs₂.bounded (hs₂.width_eq.trans (hs₁.width_eq.trans hw))
    (hfr.trans_eq (hs₂.fr_eq.trans hs₁.fr_eq).symm) hfr₂ hinR
    ⟨forestBitOffOf P, rfl, hfb_pos, hfb_w, hbd0, hbd0.trans_lt hg.fit_fbo, hfr_s⟩
    (readLevelDesc_framedTriple (loc := loc) rfl hfb_pos hbd0 hg.w_pos hfr_s)
    (fun _ _ ⟨_, ht⟩ => congrArg Memory.State.frontier ht)
  have hd0' := (hd0_eq.trans (congrArg (readLevelDescPure loc) hm₂)).trans (hdesc 0 (Nat.zero_le _))
  have hk20 (i : Fin 20) := (hkp₃ ⟨i.val, by omega⟩).trans (hkp₂ i)
  exact ⟨x₃, (hs₁.seq hs₂).seq hs₃, (congrArg Memory.State.mem hst₃).trans hm₂,
    (hkp₃ 0).trans hfr₂, topTrial_enc_eq h (fun i => x₃.regs (tmp ⟨i.val, by omega⟩))
      (fun i hi => (hk20 ⟨i.val, by omega⟩).trans (ht₁ i hi)) ((hk20 9).trans h9)
      ((hk20 18).trans h18)
      (fun j => ((hkp₃ ⟨20 + j.val, by omega⟩).trans (houtB (Fin.castAdd 12 j))).trans
        (congrArg (fun p => encPrimZeroOneParams p ⟨j.val, by omega⟩) hp0_eq))
      (fun j => (houtR j).trans (congrArg (fun d => encLevelDesc d j) hd0'))⟩

private theorem topRouter_cost_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (cP cT : ℕ)
    (hn1 : (canonicalSchedule h).numNodes 1 ≤ n) :
    let P := canonicalSchedule h
    let rc := routerRoundCostBound P 0 P.cap
    cP + (2 * (cT * (P.routerSeedBits 0 * 7 +
      (6 * 2 ^ P.branchBits 0 + P.cap * (rc + 6)) + 1 + 1)) + 8) ≤
      (cP + 8 + 42 * cT) * n * (rc + 1) := by
  intro P rc
  have hrs : P.routerSeedBits 0 ≤ n := ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (routerSeedBits_sq_le_nFloor h (Nat.lt_of_lt_of_le Nat.zero_lt_two
      P.two_le_depth))).trans_eq (P.nFloor_zero.trans (canonicalSchedule_cap h))
  have hb2 : 2 ^ P.branchBits 0 ≤ n := (numNodes_one_eq P).symm.le.trans hn1
  have hn2 := h.two_le_n
  have hin_c : P.routerSeedBits 0 * 7 + (6 * 2 ^ P.branchBits 0 + P.cap * (rc + 6)) + 1 + 1 ≤
      21 * (n * (rc + 1)) := by
    rw [show P.cap = n from canonicalSchedule_cap h]
    nlinarith
  rw [Nat.mul_assoc (cP + 8 + 42 * cT)]
  set M := n * (rc + 1)
  have hM : 1 ≤ M := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hCt : cT * (P.routerSeedBits 0 * 7 + (6 * 2 ^ P.branchBits 0 + P.cap * (rc + 6)) + 1 + 1) ≤
      cT * (21 * M) := Nat.mul_le_mul_left cT hin_c
  nlinarith

/-- Parameter-free, `¬ReadsWidth` two-port `coreSig` (`Basis.exact`) sampler drawing the initial
level-`0` router seed over the all-sentinel range `[U, U + n)` under `Fits w U` and `V ≤ 2 ^ w`
(without requiring `Fits w (U + n)` or `Fits w (x.addressSpaces .core).frontier`), establishing
`TopRouterSentinelPost` and the exact `queryGoodOrArb 0` law on
`primSetZero P (P.paddedDom P.initPaddedDict)` in at most
`cTop * n * (routerRoundCostBound P 0 P.cap + 1)` expected steps. -/
theorem exists_sampleTopRouterSentinel_core :
    ∃ (nScr cTop : ℕ)
      (emit : ∀ {r : ℕ}, (Fin nScr → Fin r) → Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (tmp : Fin nScr → Fin r), Function.Injective tmp →
        ¬(emit tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let tl := canonicalTreeLayout h w 0
          let sb := tl.mm.streamBase
          let S₀ := primSetZero P (P.paddedDom P.initPaddedDict)
          Fits w U → V ≤ 2 ^ w → x.Bounded w →
          CfgRep h w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = w →
          coreWords h w ≤ (x.addressSpaces .core).frontier →
          ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w (x.addressSpaces .core).mem →
          LevelDescTableRep P (canonicalLayoutOffsets P) sb (descBaseOffOf P) (descFieldBits P)
            w P.cap (x.addressSpaces .core).mem →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist w (emit tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cTop * n * (routerRoundCostBound P 0 P.cap + 1) : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w
                (z.addressSpaces .core).mem) =
              Cslib.OracleComp.evalWith
                (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) S₀) ∧
            ∀ z ∈ μ.support,
              z.Bounded w ∧
              z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              (z.addressSpaces .core).width = w ∧
              (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              TopRouterSentinelPost h w (x.addressSpaces .core).mem
                (z.addressSpaces .core).mem := by
  obtain ⟨nP, cP, _, eP, hP⟩ := exists_prepTopRouter_core
  obtain ⟨nT, cT, eT, hT⟩ := exists_sampleTopRouterRange_code
  have hok : ∀ i, (topTrialIdx i).val ≠ 0 ∧ (topTrialIdx i).val ≠ 19 := by decide
  refine ⟨max nP (62 + (1 + nT + 1)), cP + 8 + 42 * cT, fun tmp =>
    .seq (eP tmp (le_max_left _ _)) (AddressSpace.Code.ofCode .core rfl
      (eT (tmp ⟨0, by omega⟩) (tmp ⟨19, by omega⟩) (fun i => tmp ⟨(topTrialIdx i).val, by omega⟩)
        (fun j => tmp ⟨62 + j.val, by omega⟩))), fun tmp htmp => ?_⟩
  obtain ⟨nwP, rP⟩ := hP tmp (le_max_left _ _) htmp
  obtain ⟨nwT, rT⟩ := hT (tmp ⟨0, by omega⟩) (tmp ⟨19, by omega⟩)
    (fun i => tmp ⟨(topTrialIdx i).val, by omega⟩) (fun j => tmp ⟨62 + j.val, by omega⟩)
    (slice_inj (off := 62) htmp (le_max_right _ _))
    (fun i j => htmp.ne (Fin.ne_of_val_ne (show (topTrialIdx i).val ≠ 62 + j.val by omega)))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show 62 + j.val ≠ 0 by omega)))
    (fun i => htmp.ne (Fin.ne_of_val_ne (hok i).1))
    (htmp.ne (Fin.ne_of_val_ne (by decide : 19 ≠ 0)))
    (fun i => htmp.ne (Fin.ne_of_val_ne (hok i).2))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show 62 + j.val ≠ 19 by omega)))
  refine ⟨nrw_seq nwP (mt (readsWidth_ofCode ..).mp nwT),
    fun {_ _ _ _ _ _ _ _ w} h x hfitU hV hx hcfg hw hfr hcl hdesc => ?_⟩
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hg := canonical_topGeom h hfitU.le
  obtain ⟨x₃, hpre, hm₃, hfr0, hin⟩ := rP h x hfitU hV hx hcfg hw hfr hdesc
  have ⟨hs_wb, hcnt_tb⟩ := And.intro (hg.seed0_alt.trans hg.alt_wb) (hg.wb_fbo.trans hg.fbo_lt.le)
  have hcr := canonicalSchedule_concentrationReady h
  obtain ⟨hE, μ₀, hex, hlaw₀, hsup₀⟩ := rT hcr (w := w) (totalBits := layoutTotalBits h)
    (streamBase := tl.mm.streamBase) (seedBitOff := seedBaseOffOf P 0) (scratchBase := 0)
    (clmulBase := tl.dfs.sc.clmulBase) (n_clmul := P.cap) (cntBitOff := workBucketCntOffOf P)
    (cntBits := ptrBitsOf P) (keyStart := P.univ) (len := P.cap) le_rfl (Nat.zero_le _)
    ((hs_wb.trans (Nat.le_add_right _ _)).trans hcnt_tb) hg.ptr_le_w hcnt_tb (Or.inl hs_wb)
    ((show P.cap < P.cap + 2 by omega).trans_le (Nat.le_pow_clog Nat.one_lt_two _))
    P.univ_le_padded (Nat.sub_le P.cap 1) le_rfl
    (x₃.toWordRAMData CorePort.core) (hpre.bounded.toWordRAMData (hpre.width_eq.trans hw).le) hin
    (Ops.canonical_seedEvalReady h hfitU.le hV (hg.sp_le_cw.trans_eq hfr0.symm)
      (Eq.mpr (congrArg (ClmulTabRep _ _ w) hm₃) hcl))
  obtain ⟨hcd, hfrm⟩ := liftRandCore hw (hfr0.le.trans hfr) hpre hfr0.le hex fun y hy i hi =>
    let ⟨_, _, hrg, _⟩ := hsup₀ y hy
    hrg i (hi ⟨0, by omega⟩).symm (hi ⟨19, by omega⟩).symm fun j => hi ⟨62 + j.val, by omega⟩
  obtain ⟨hS_eq, hvb⟩ := sentinel_primSet_eq P
  let ex (mm : ℕ → ℕ) := extractNodeSeed P 0 tl.mm.streamBase (seedBaseOffOf P 0) P.cap w mm
  refine ⟨μ₀.map (x₃.embedWordRAM CorePort.core),
    hcd.mono (Nat.cast_le.mpr (topRouter_cost_le h cP cT hg.n1_le_n)),
    (((PMF.map_comp (x₃.embedWordRAM CorePort.core) μ₀
        (fun z => ex (z.addressSpaces .core).mem)).trans
      (congrArg (fun f => μ₀.map f) (funext fun y => congrArg (fun b : AddressSpace => ex b.mem)
        (embedWordRAM_addressSpaces_self CorePort.core x₃ y)))).trans hlaw₀).trans
      ((uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb hcr (Nat.zero_le _) hvb hE).trans
        (congrArg (fun s => Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
          (P.queryGoodOrArb 0 (Nat.zero_le _) s)) hS_eq)), fun z hz => ?_⟩
  obtain ⟨hbd, hce, hwe, hfe, hre, hte⟩ := hfrm z hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain ⟨_, _, _, hsr', hgood, _, hbits⟩ := hsup₀ y hy
  have hzm := congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self CorePort.core x₃ y)
  have hbf (o k : ℕ) (ho : o < layoutTotalBits h) (hk : k ≤ w) hs hc :=
    ((congrArg (readBitsAt tl.mm.streamBase o k w) hzm).trans (hbits o k ho hk hs hc)).trans
      (congrArg (readBitsAt tl.mm.streamBase o k w) hm₃)
  exact ⟨hbd, hce, hwe, hfe, hre, Eq.mpr (congrArg (ClmulTabRep _ _ w) hzm) hsr'.htab,
    Eq.mpr (congrArg (fun m => P.IsGoodNodeSeed 0 (ex m) _) hzm)
      (Eq.mp (congrArg (P.IsGoodNodeSeed 0 (ex y.mem)) hS_eq) hgood),
    extractAllSeeds_replace_zero h hfitU.le hg hbf, hbf, hte⟩

end Sampler

/-! ## Section 3: Unconditional Composition and Flat-Lowering Witnesses -/

section Witnesses

private theorem compose_init_top_witness {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U) (hV : V ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    let S₀ := primSetZero P (P.paddedDom P.initPaddedDict)
    let exS (m : ℕ → ℕ) := extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
      (leafU P) (leafN P) m
    let exG (m : ℕ → ℕ) := extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w m
    let q := Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
      (P.queryGoodOrArb 0 (Nat.zero_le _) S₀)
    ∃ (nScr T : ℕ) (code : AddressSpace.Code coreSig .exact nScr),
      ¬code.ReadsWidth ∧
      ∀ x : AddressSpace.Data CorePort nScr, x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
        (x.addressSpaces .core).width = w → coreWords h w ≤ (x.addressSpaces .core).frontier →
        ∃ μ : PMF (AddressSpace.Data CorePort nScr),
          CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) (T : ℝ≥0∞) μ ∧
          μ.map (fun z => (exS (z.addressSpaces .core).mem, exG (z.addressSpaces .core).mem)) =
            (DynamicMatching.schemePMF (leafU P) (leafN P)).bind (fun sc => q.map (sc, ·)) ∧
          ∀ z ∈ μ.support, StaticInitPost h w (exS (z.addressSpaces .core).mem)
            (z.addressSpaces .core).mem ∧
            P.IsGoodNodeSeed 0 (exG (z.addressSpaces .core).mem) S₀ := by
  classical
  intro P sb S₀ exS exG q
  obtain ⟨n₁, c₁, e₁, h₁⟩ := exists_initStaticTables_core
  obtain ⟨n₂, c₂, e₂, h₂⟩ := exists_sampleTopRouterSentinel_core
  obtain ⟨nw₁, r₁⟩ := h₁ h (Fin.castLE (le_max_left n₁ n₂)) (Fin.castLE_injective _)
  obtain ⟨nw₂, r₂⟩ := h₂ (Fin.castLE (le_max_right n₁ n₂)) (Fin.castLE_injective _)
  let t₂ := c₂ * n * (routerRoundCostBound P 0 P.cap + 1)
  refine ⟨max n₁ n₂, c₁ * n + t₂, .seq (e₁ h _) (e₂ _), nrw_seq nw₁ nw₂,
    fun x hx hcfg hw hfr => ?_⟩
  have hg := canonical_topGeom h hfitU.le
  have hkeep {m₀ m₁ : ℕ → ℕ} (hp₁ : StaticInitPost h w (exS m₀) m₀)
      (hp₂ : TopRouterSentinelPost h w m₀ m₁) : StaticInitPost h w (exS m₀) m₁ := by
    have ⟨hs_lo, hs_alt, halt_wb, hwb_fbo, hfbo_lt, hrpv_lt⟩ :=
      (⟨hg.seed0_lo, hg.seed0_alt, hg.alt_wb, hg.wb_fbo, hg.fbo_lt, hg.rpv_lt⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    exact hp₁.congr_of_bits hfitU.le hp₂.clmul
      (fun o k hk _ hhi => hp₂.bit_frame o k (by omega) hk (Or.inl (by omega)) (Or.inl (by omega)))
      (fun o k hk hlo hhi => hp₂.bit_frame o k (by omega) hk (Or.inr (by omega))
        (Or.inr (by omega)))
  obtain ⟨μ₁, hcd₁, hlaw₁, hsup₁⟩ := r₁ x hfitU.le hV hx hcfg hw hfr
  let cTop := e₂ (Fin.castLE (le_max_right n₁ n₂))
  have hstep (y : AddressSpace.Data CorePort (max n₁ n₂)) (hy : y ∈ μ₁.support) :
      ∃ μ₂, CodeExecDist w cTop y (fun t => (y.addressSpaces t).frontier) (t₂ : ℝ≥0∞) μ₂ ∧
        μ₂.map (fun z => exG (z.addressSpaces .core).mem) = q ∧
        ∀ z ∈ μ₂.support, TopRouterSentinelPost h w (y.addressSpaces .core).mem
          (z.addressSpaces .core).mem := by
    obtain ⟨hbd, hce, hwe, hfe, _, _, hp₁⟩ := hsup₁ y hy
    obtain ⟨μ₂, hc, hl, hs⟩ := r₂ h y hfitU hV hbd (Eq.mpr (congrArg (CfgRep h w) hce) hcfg) hwe
      (hfr.trans_eq hfe.symm) hp₁.clmulRep hp₁.descRep
    exact ⟨μ₂, hc, hl, fun z hz => match hs z hz with | ⟨_, _, _, _, _, hp₂⟩ => hp₂⟩
  let k (y : AddressSpace.Data CorePort (max n₁ n₂)) :=
    if hy : y ∈ μ₁.support then (hstep y hy).choose else PMF.pure y
  have hcd := hcd₁.seq_const (μ₂ := k) (T₂ := fun _ => (t₂ : ℝ≥0∞)) (B₂ := (t₂ : ℝ≥0∞))
    (fun y hy => by
      obtain ⟨_, hce, _, hfe, _⟩ := hsup₁ y hy
      dsimp only [k]
      rw [dite_eq_left hy]
      exact (hstep y hy).choose_spec.1.mono_peak fun
        | .cfg => (congrArg AddressSpace.frontier hce).le | .core => hfe.le) (fun _ _ => le_rfl)
  refine ⟨μ₁.bind k, hcd.mono (Nat.cast_add _ _).symm.le, ?_, fun z hz => ?_⟩
  · refine Eq.trans (map_bind_pair_eq_of_fixed_second μ₁ k _
        (fun y => exS (y.addressSpaces .core).mem) q fun y hy => ?_)
      (congrArg (fun p => PMF.bind p fun sc => q.map (sc, ·)) hlaw₁)
    obtain ⟨_, _, _, _, _, _, hp₁⟩ := hsup₁ y hy
    obtain ⟨_, hl₂, hs₂⟩ := (hstep y hy).choose_spec
    dsimp only [k]
    rw [dite_eq_left hy]
    refine Eq.trans ?_ (congrArg (PMF.map (exS (y.addressSpaces .core).mem, ·)) hl₂)
    rw [PMF.map_comp]
    exact map_congr_on_support (hstep y hy).choose _ _ fun z hz =>
      Prod.ext (hkeep hp₁ (hs₂ z hz)).schemeExtracted rfl
  · obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    dsimp only [k] at hzy
    rw [dite_eq_left hy] at hzy
    obtain ⟨_, _, _, _, _, _, hp₁⟩ := hsup₁ y hy
    obtain ⟨_, _, hs₂⟩ := (hstep y hy).choose_spec
    have hp₂ := hs₂ z hzy
    have hp' := hkeep hp₁ hp₂
    exact ⟨Eq.mpr (congrArg (fun sc => StaticInitPost h w sc _) hp'.schemeExtracted) hp',
      hp₂.seed_good⟩

private theorem depth_two_overflow_regime {V : ℕ} (hV1 : 1 ≤ V) :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let w := 2 * L + 1
    ∃ h : ValidRegime (2 ^ w - 1) V (2 ^ L) (2 ^ (L - s)) 1 1 2 1,
      (canonicalSchedule h).depth = 2 ∧ Fits w (2 ^ w - 1) ∧ ¬Fits w ((2 ^ w - 1) + 2 ^ L) := by
  intro s L w
  have hs4 : 4 ≤ s := ValidRegime.four_le_thresholdLogN 1 2
  have hsL : s ≤ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hlog : Nat.log 2 (2 ^ L) = 2 ^ (10 * s) := Nat.log_pow Nat.one_lt_two L
  have h : ValidRegime (2 ^ w - 1) V (2 ^ L) (2 ^ (L - s)) 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, hV1, Nat.pow_le_pow_right Nat.two_pos hsL, by
      rw [pow_one, ← Nat.pow_mul, show L * (1 + 1) = 2 * L by omega]
      have hp : 2 ^ w = 2 ^ (2 * L) * 2 := Nat.pow_succ 2 (2 * L)
      have hpos := Nat.two_pow_pos (2 * L)
      omega,
     by
      rw [pow_one, ← Nat.pow_mul]
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)),
     Nat.two_pow_pos _, Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _), by
      rw [hlog, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)⟩
  have hR_pos : 0 < 2 ^ (L - s) := Nat.two_pow_pos _
  have hn_eq : 2 ^ L = 2 ^ (L - s) * 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel hsL]
  have hr_ge : 2 ^ s ≤ redundancyRatio (2 ^ L) (2 ^ (L - s)) :=
    ((Nat.mul_div_cancel_left (2 ^ s) hR_pos).symm.trans
      (congrArg (· / 2 ^ (L - s)) hn_eq.symm)).le.trans
      (Nat.div_le_div_left (max_le (min_le_left _ _) hR_pos)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  have hl1 : Nat.log 2 (2 ^ w - 1) ≤ w :=
    (Nat.log_mono_right (Nat.sub_le _ _)).trans_eq (Nat.log_pow Nat.one_lt_two w)
  have hw_le : w ≤ 2 ^ (10 * s + 2) := by
    have hp : 2 ^ (10 * s + 2) = L * 2 ^ 2 := Nat.pow_add 2 (10 * s) 2
    omega
  have hl2 : Nat.iterLog 2 (2 ^ w - 1) ≤ 10 * s + 2 :=
    (Nat.log_mono_right (hl1.trans hw_le)).trans_eq (Nat.log_pow Nat.one_lt_two _)
  have h4r : 10 * s + 2 ≤ 4 * redundancyRatio (2 ^ L) (2 ^ (L - s)) :=
    (show 10 * s + 2 ≤ 4 * s ^ 2 by nlinarith).trans
      (Nat.mul_le_mul_left 4 ((Nat.sq_le_two_pow hs4).trans hr_ge))
  have hd_le : (canonicalSchedule h).depth ≤ 2 := Nat.le_of_not_lt fun hlt =>
    Nat.not_lt_of_ge (hl2.trans h4r)
      (lt_iterLog_of_lt_treeDepth le_rfl (hlt.trans_eq (canonicalSchedule_depth h)))
  have hw_pos := Nat.two_pow_pos w
  have hn2 := h.two_le_n
  exact ⟨h, le_antisymm hd_le (canonicalSchedule h).two_le_depth,
    Nat.sub_lt hw_pos Nat.one_pos, show ¬((2 ^ w - 1) + 2 ^ L < 2 ^ w) by omega⟩

/-- Unconditional `depth = 2` overflow-boundary witness (`U = 2 ^ w - 1`, `¬Fits w (U + n)`) at
both `V = 1` and `V = 2 ^ w - 1` over dirty (all-`1`) `CorePort.core` memory, composing
`exists_initStaticTables_core` and `exists_sampleTopRouterSentinel_core` for the exact product law
and `StaticInitPost`, and lowering at `base = 2` via `Code.mapPort CorePort.toPhys` and
`compilePhysToFlat_execDist`. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let w := 2 * L + 1
    ∀ V, V = 1 ∨ V = 2 ^ w - 1 →
      ∃ (h : ValidRegime (2 ^ w - 1) V (2 ^ L) (2 ^ (L - s)) 1 1 2 1) (nScr T : ℕ)
        (flat : Cslib.WordRAM.Code .exact (nScr + 2 * 6 + 2 + 1 + 2))
        (x₀ : Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))
        (μ_c : PMF (AddressSpace.Data CorePort nScr))
        (ν : PMF (Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))),
        let P := canonicalSchedule h
        let sb := (canonicalTreeLayout h w 0).mm.streamBase
        let S₀ := primSetZero P (P.paddedDom P.initPaddedDict)
        let Lf := 2 + fullSpaceWords h w
        let rg := CoreFlatRegs.mkContiguous nScr
        let st₀ := decodePhysStore h w 2 Lf x₀.mem
        P.depth = 2 ∧ ¬Fits w ((2 ^ w - 1) + 2 ^ L) ∧ ¬flat.ReadsWidth ∧
        ExecCodeDistBounded w Lf flat x₀ ν ((3 : ℕ) + (26 + 3 * (T : ℝ≥0∞))) ∧
        RepInv ν (μ_c.map (AddressSpace.Data.embedPort CorePort.toPhys st₀))
          (decodePhysData h w 2 Lf rg) (PhysFlatFrame h w 2 Lf rg (x₀.set rg.rW w)) ∧
        μ_c.map (fun z =>
          (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P)
            (z.addressSpaces .core).mem,
           extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w (z.addressSpaces .core).mem)) =
          (DynamicMatching.schemePMF (leafU P) (leafN P)).bind (fun sc =>
            (Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
              (P.queryGoodOrArb 0 (Nat.zero_le _) S₀)).map (sc, ·)) ∧
        (∀ z ∈ μ_c.support,
          StaticInitPost h w (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
            (leafU P) (leafN P) (z.addressSpaces .core).mem) (z.addressSpaces .core).mem ∧
          P.IsGoodNodeSeed 0 (extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w
            (z.addressSpaces .core).mem) S₀) ∧
        ∀ z ∈ ν.support, z.Bounded w ∧ z.mem 0 = 1 ∧ z.mem 1 = 1 ∧ z.mem Lf = 1 := by
  intro s L w V hV
  have h2w : 2 ≤ 2 ^ w := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hV1 : 1 ≤ V := hV.elim (fun he => he.ge) fun _ => by omega
  have hVle : V ≤ 2 ^ w := hV.elim (fun _ => by omega) fun _ => by omega
  obtain ⟨h, hd2, hfitU, hnofit⟩ := depth_two_overflow_regime hV1
  obtain ⟨nScr, T, code, hnw, hrun⟩ := compose_init_top_witness h hfitU hVle
  let Lf := 2 + fullSpaceWords h w
  let rg := CoreFlatRegs.mkContiguous nScr
  obtain ⟨h5, hfs_fit⟩ := fits_fullSpaceWords (w := w) h hfitU.le hVle
  have hLf : Fits w Lf := by
    have h5' : fullSpaceWords h w < 5 * (2 ^ L * w) := h5.trans_eq (Nat.mul_assoc 5 (2 ^ L) w)
    have h8 : 8 * (2 ^ L * w) < 2 ^ w := (Nat.mul_assoc 8 (2 ^ L) w).symm.le.trans_lt
      (validRegime_eight_mul_n_mul_w_lt_two_pow (w := w) h hfitU.le)
    have hpos : 1 ≤ 2 ^ L * w := Nat.mul_pos (Nat.two_pow_pos L) (Nat.succ_pos _)
    exact show 2 + fullSpaceWords h w < 2 ^ w by omega
  have h2 : Fits w 2 := (Nat.le_add_right 2 _).trans_lt hLf
  have h1 : Fits w 1 := (by decide : 1 ≤ 2).trans_lt h2
  let st (p : PhysPort) := AddressSpace.ofMem w (physPortWords h w p)
    (if p = .cfg then canonicalCfgWord h w else fun _ => 1)
  obtain ⟨mem, hmlt, hmpre, hmge, hhdr, hdec⟩ := exists_pack_decodePhysStore (base := 2) h
    (fun _ => 1) (fun _ => 1) st (fun _ => h1)
    (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs_fit) (fun _ => rfl)
    (fun _ => rfl) (fun p => ofMem_bounded fun a _ => by
      cases p <;> first | exact h1 | exact canonicalCfgWord_fits h hfitU.le hVle a)
  let x₀ : Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2) :=
    ⟨fun j => if j = rg.rm rg.rBase0 then 2 else if j = rg.rLen then Lf else 0, mem⟩
  have hx₀ : x₀.Bounded w := ⟨fun j => by
      dsimp only [x₀]
      split_ifs <;> first | exact h2 | exact hLf | exact fits_zero w,
    fun a => (Nat.lt_or_ge a Lf).elim (hmlt a) fun ha => (hmge a ha).le.trans_lt h1⟩
  have hb0 : x₀.regs (rg.rm rg.rBase0) = 2 := ite_eq_left rfl
  have hLen : x₀.regs rg.rLen = Lf := by
    dsimp only [x₀]
    rw [ite_eq_right (fun he => rg.rLen_notMem ⟨_, he.symm⟩), ite_eq_left rfl]
  have hcfg : CfgRep h w (decodePhysStore h w 2 Lf mem .cfg) :=
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  obtain ⟨hpre3, hx₃_bd, hx₃_rm, hx₃_Len, hxc_bd, hfr_ge, hext⟩ :=
    CoreFlatRegs.loadCfgWidth_core h rg (fun he => Nat.succ_ne_self (nScr + 2 * 6 + 2 + 1)
      (Fin.mk.inj he)) hx₀ hb0 hLen hhdr.1 hcfg
  let st₀ := decodePhysStore h w 2 Lf mem
  let x_c : AddressSpace.Data CorePort nScr :=
    ⟨(x₀.set rg.rW w).regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
  obtain ⟨μ_c, hcore, hlaw, hsup⟩ := hrun x_c hxc_bd hcfg rfl hfr_ge
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ = decodePhysData h w 2 Lf rg (x₀.set rg.rW w)
    from AddressSpace.Data.ext rfl hext] at hmap
  have hrW : (x₀.set rg.rW w).regs rg.rW = w := Function.update_self _ _ _
  obtain ⟨ν, hfl, hrep⟩ := compilePhysToFlat_execDist (base := 2) (L := Lf) h exactAdditiveSimExact
    rg hx₃_bd ((hx₃_rm _).trans hb0) hx₃_Len hrW hhdr hmap
  refine ⟨h, nScr, T, .seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
      (compilePhysToFlat exactAdditiveSimExact rg
        (code.mapPort CorePort.toPhys coreSig_le_physSig)),
    x₀, μ_c, ν, hd2, hnofit,
    fun hr => hr.elim (loadCfgWidth_not_readsWidth _ _)
      (compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw)),
    (ExecCodeDistBounded.of_execBounded hpre3).seq_pure hfl, hrep, hlaw, hsup, fun z hz => ?_⟩
  have hf := hrep.support_inv z hz
  exact ⟨hf.bounded, (hf.below_eq 0 (by decide : 0 < 2)).trans (hmpre 0),
    (hf.below_eq 1 (by decide : 1 < 2)).trans (hmpre 1),
    (hf.modifies Lf Finset.notMem_range_self).trans (hmge Lf le_rfl)⟩

/-- Unconditional `4 ≤ depth` witness (via `Ops.exists_validRegime_four_le_depth`, `w = 2 * L + 1`)
exercising the `3 ≤ depth` DFS lookup-table branch of `exists_initStaticTables_core` composed with
`exists_sampleTopRouterSentinel_core` over dirty (all-`1`) `CorePort.core` memory. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (nScr T : ℕ) (code : AddressSpace.Code coreSig .exact nScr)
      (x : AddressSpace.Data CorePort nScr) (μ : PMF (AddressSpace.Data CorePort nScr)),
      let w := 2 * L + 1
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      let S₀ := primSetZero P (P.paddedDom P.initPaddedDict)
      4 ≤ P.depth ∧ ¬code.ReadsWidth ∧
      CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) (T : ℝ≥0∞) μ ∧
      μ.map (fun z =>
        (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P)
          (z.addressSpaces .core).mem,
         extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w (z.addressSpaces .core).mem)) =
        (DynamicMatching.schemePMF (leafU P) (leafN P)).bind (fun sc =>
          (Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
            (P.queryGoodOrArb 0 (Nat.zero_le _) S₀)).map (sc, ·)) ∧
      ∀ z ∈ μ.support,
        StaticInitPost h w (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
          (leafU P) (leafN P) (z.addressSpaces .core).mem) (z.addressSpaces .core).mem ∧
        P.IsGoodNodeSeed 0 (extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w
          (z.addressSpaces .core).mem) S₀ := by
  obtain ⟨L, h, _, hd4⟩ := Ops.exists_validRegime_four_le_depth
  let w := 2 * L + 1
  have hfitU : Fits w (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hV : 2 ≤ 2 ^ w :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_pos _))
  have h1 : Fits w 1 := (by decide : 1 < 2).trans_le hV
  obtain ⟨nScr, T, code, hnw, hrun⟩ := compose_init_top_witness h hfitU hV
  let x : AddressSpace.Data CorePort nScr :=
    ⟨fun _ => 0, fun
      | .cfg => AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)
      | .core => AddressSpace.ofMem w (coreWords h w) (fun _ => 1)⟩
  have hx : x.Bounded w := ⟨fun _ => fits_zero w, fun
    | .cfg => ofMem_bounded fun a _ => canonicalCfgWord_fits h hfitU.le hV a
    | .core => ofMem_bounded fun _ _ => h1⟩
  obtain ⟨μ, hcd, hlaw, hsup⟩ := hrun x hx ⟨le_rfl, fun _ hi => ite_eq_left hi⟩ rfl le_rfl
  exact ⟨L, h, nScr, T, code, x, μ, hd4, hnw, hcd, hlaw, hsup⟩

end Witnesses

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
