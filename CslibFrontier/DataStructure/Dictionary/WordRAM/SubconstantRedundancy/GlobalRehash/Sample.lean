/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.SampleCheck
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.SampleStages
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import Mathlib.Tactic.NormNum

/-!
# Global Rehash: Two-Port Root-Seed and Bridge-Seed Las Vegas Sampling

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Re-exports
`globalSampleFootprint`, `GlobalSampleArgs`, and `encGlobalSampleArgs` from
`GlobalRehash.SampleCheck`, and lifts the flat two-stage sampler `exists_sampleGlobalSeeds_flat`
from `GlobalRehash.SampleStages` (built over `scanFilteredProg` and `sampleBits_rejectionLoop`)
into a single `3`-word, width-free (`¬ReadsWidth`) two-port `coreSig` emitter
`exists_sampleGlobalSeeds_core`:

1. **Stage 1 (`s₀'`)**: samples `P.nodeHashSeedBits 0` uniform bits into `CoreRegion.altSeeds`
   level `0` and checks `IsGoodNodeSeed 0 s₀' (primSetZero P c.S')` in `CoreRegion.bucketCnt`,
   yielding the exact `OracleComp.evalWith (P.goodSeedLaw _) (P.queryGoodOrArb 0 _ _)` law.
2. **Stage 2 (`θ`)**: samples `bridgeSeedBitsOf P` uniform bits into `CoreRegion.bridgeSeed` and
   checks `IsGoodBridgeSeed P (bridgeStepBits P) θ Ao An` across all `2 ^ bridgeStepBits P` rounds
   using
   `CoreRegion.bucketCnt` (for `An` totals) and `CoreRegion.rootPref` (for per-round `An` prefixes),
   leaving `CoreRegion.altSeeds` and the `s₀'` marginal unchanged.

## Main definitions

* `GlobalSampleMemPost`: memory-only postcondition bundling `ModifiesStore`, tail equality at and
  above `totalSpaceWords h c.w`, preserved `TreeMemRep` and `rootForestPot`, `IsGoodNodeSeed` on
  `s₀'`, and `IsGoodBridgeSeed` on `θ`.

## Main results

* `exists_sampleGlobalSeeds_core`: parameter-free, width-free (`¬ReadsWidth`) `coreSig` emitter
  running in at most `cTot * (n * n)` expected steps with exact initial-frontier peaks, exact
  `s₀'` marginal law, and `GlobalSampleMemPost` on every supported outcome.

## Implementation notes

* All sampling and checking runs purely inside `CorePort.core` (`base = 0`, frontier set to
  `canonicalCfgWord h c.w 33 = totalSpaceWords h c.w`) after a `129`-step `CorePort.cfg` prologue
  (`64` configuration slots plus one zero register) and a `48`-op read-only preparation pass.
  Because `CoreRegion.bridgeSeed`, `CoreRegion.rootPref`, and `CoreRegion.altSeeds` stay untouched
  by downstream Pass 3 footprints, no cross-port copying to `PhysPort.rootPref` or
  `PhysPort.bridgeSeed` is needed.
* Downstream Stage 3 migration recovers each departing key's full value (including the deleted
  key's value when `opMode = 2`) via a `TreeMemRep`-free level-`1` delete probe rather than
  full-tree `query`, because overflow buckets in `[N₁, 2 * N₁)` may be non-empty.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak HasPackHeaderAt ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_ofCode readsWidth_op)
open Cslib.WordRAM.AddressSpace.Data (embedWordRAM_addressSpaces_self)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability.PMF (RepInv)
open Layout RootStorage RouterEvalProg SubtreeSample SubtreeSpace
open scoped ENNReal

/-! ## Section 1: Two-Port `coreSig` Prologue and Public Emitter -/

private def gmPrologue {r nTail : ℕ} (tmp : Fin (146 + nTail) → Fin r) :
    AddressSpace.Code coreSig .exact r :=
  .seq (emitCfgWords 64 globalSampleCfgSlots (fun i => tmp ⟨i.val, by omega⟩))
    (.op (.const (tmp ⟨64, by omega⟩) 0))

private theorem gmPrologue_exec {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (x : AddressSpace.Data CorePort r) (hx : x.Bounded c.w)
    (hcfg : CfgRep h c.w (x.addressSpaces .cfg))
    (hin : x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs)) :
    ∃ x₁ : AddressSpace.Data CorePort r,
      CoreStep c.w (totalSpaceWords h c.w) tmp (gmPrologue tmp) x x₁ 129 ∧
      x₁.addressSpaces = x.addressSpaces ∧
      x₁.regs (tmp ⟨0, by omega⟩) = totalSpaceWords h c.w ∧
      x₁.regs ∘ globalSampleSrcPrep src tmp = encode (canonicalGlobalRawIn c) := by
  obtain ⟨mid, hload, hmid_as, hmid_out⟩ := loadCfg_step (L := totalSpaceWords h c.w)
    h c.u_fit.le c.v_fit.le globalSampleCfgSlots (by decide) htmp (by omega) hx hcfg
  let i64 : Fin (146 + nTail) := ⟨64, by omega⟩
  let x₁ := mid.set (tmp i64) 0
  have hstep := hload.setOp i64 (CodeExecPeak.const (d := tmp i64) (fits_zero c.w))
  have ht (k : Fin 64) : x₁.regs (tmp ⟨k.val, by omega⟩) =
      canonicalCfgWord h c.w (globalSampleCfgSlots k) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne k.isLt.ne)) _ _).trans (hmid_out k)
  exact ⟨x₁, hstep, hmid_as, ht 0, encGlobalRawIn_of_cfg c ht
    (Function.update_self (tmp i64) 0 _)
    fun k => (hstep.regs_eq (src k) fun j => (hdisj k j).symm).trans (congrFun hin k)⟩

/-- Memory-only postcondition of `exists_sampleGlobalSeeds_core` on `CorePort.core` (`base = 0`). -/
structure GlobalSampleMemPost {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (mem mem' : ℕ → ℕ) : Prop where
  /-- Writes inside `coreView h c.w 0` are confined to `globalSampleFootprint P`. -/
  mod_store : ModifiesStore (globalSampleFootprint (canonicalSchedule h))
    (coreView h c.w 0 mem) (coreView h c.w 0 mem')
  /-- Every word at or above `totalSpaceWords h c.w` is untouched. -/
  tail_eq : ∀ a, totalSpaceWords h c.w ≤ a → mem' a = mem a
  /-- Full-tree `TreeMemRep` is preserved. -/
  tree_rep : TreeMemRep h c.w 0 c.scheme c.st c.padCard mem'
  /-- Root-forest amortized potential is unchanged. -/
  pot_eq : rootForestPot (canonicalTreeLayout h c.w 0).fe mem' =
    rootForestPot (canonicalTreeLayout h c.w 0).fe mem
  /-- Sampled alternate level-`0` seed is good for `primSetZero P c.S'`. -/
  top_good :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    P.IsGoodNodeSeed 0 (extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w mem')
      (primSetZero P c.S')
  /-- Sampled bridge seed balances every old root set `Ao u` (from `P.paddedDom c.d` under
  `c.st.seeds`) and every new root set `An u` (from `c.S'` under `s₀'`). -/
  bridge_good :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w mem'
    IsGoodBridgeSeed P (bridgeStepBits P)
      (extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w mem')
      (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
      (fun u => gAlt.primSetAt c.S' 1 h1d u)

/-- Parameter-free, width-free (`¬ReadsWidth`) two-port `coreSig` emitter for global-rehash Stage 1
(`s₀'` into `CoreRegion.altSeeds` level `0`) and Stage 2 (`θ` into `CoreRegion.bridgeSeed`). Loads
`totalSpaceWords h c.w` (slot `33`) and `63` static `base = 0` configuration words from
`CorePort.cfg` in `129` steps, runs with exact initial-frontier peaks in at most `cTot * (n * n)`
expected steps, realizes the exact `queryGoodOrArb` law on `s₀'`, and establishes
`GlobalSampleMemPost` on every supported outcome. Source registers in `src` may alias. -/
theorem exists_sampleGlobalSeeds_core :
    ∃ (nScr cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 3 → Fin r) → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (src : Fin 3 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
          let xc := x.addressSpaces .core
          x.Bounded c.w → CfgRep h c.w (x.addressSpaces .cfg) →
          xc.width = c.w → totalSpaceWords h c.w ≤ xc.frontier →
          x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard xc.mem →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist c.w (emit src tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cTot * (n * n) : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w
                (z.addressSpaces .core).mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P c.S')) ∧
            ∀ z ∈ μ.support,
              let zc := z.addressSpaces .core
              z.Bounded c.w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              zc.width = c.w ∧ zc.frontier = xc.frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              GlobalSampleMemPost c xc.mem zc.mem := by
  obtain ⟨nTail, cFlat, emitF, hF⟩ := exists_sampleGlobalSeeds_flat
  refine ⟨146 + nTail, 129 + cFlat, fun src tmp =>
    .seq (gmPrologue tmp) (AddressSpace.Code.ofCode .core rfl
      (emitF (tmp ⟨0, by omega⟩) (globalSampleSrcPrep src tmp)
        (fun j => tmp ⟨65 + j.val, by omega⟩))),
    fun {r} src tmp htmp hdisj => ?_⟩
  have hsne (i : Fin 72) (k : Fin (146 + nTail)) (hk : k.val = 0 ∨ 65 ≤ k.val) :
      globalSampleSrcPrep src tmp i ≠ tmp k := by
    dsimp only [globalSampleSrcPrep]
    split_ifs <;> first | exact hdisj _ _ | exact htmp.ne (Fin.ne_of_val_ne (by
      dsimp only
      omega))
  obtain ⟨hnw, hrun⟩ := hF (tmp ⟨0, by omega⟩) (globalSampleSrcPrep src tmp)
    (fun j => tmp ⟨65 + j.val, by omega⟩)
    (slice_inj (off := 65) (k := 81 + nTail) htmp (by omega))
    (fun i j => hsne i ⟨65 + j.val, by omega⟩ (Or.inr (Nat.le_add_right _ _)))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show 65 + j.val ≠ 0 by omega)))
    (fun i => hsne i ⟨0, by omega⟩ (Or.inl rfl))
  refine ⟨nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _) (mt (readsWidth_op _).mp id))
      (mt (readsWidth_ofCode ..).mp hnw),
    fun {_ _ n _ _ _ _ _ h} c x hx hcfg hwidth hfr_ge hin hrep => ?_⟩
  obtain ⟨x₁, hstep, hx₁s, hfr_eq, hsrc_eq⟩ := gmPrologue_exec c htmp hdisj x hx hcfg hin
  have hx₁m : (x₁.toWordRAMData CorePort.core).mem = (x.addressSpaces CorePort.core).mem :=
    congrArg AddressSpace.mem (congrFun hx₁s CorePort.core)
  have hx₁f := hstep.bounded.toWordRAMData (hstep.width_eq.trans hwidth).le
  obtain ⟨μ₀, hex, hlaw, hsup⟩ := hrun c (x₁.toWordRAMData CorePort.core) hx₁f
    ((Nat.zero_add _).trans_le hfr_eq.ge) hsrc_eq (by rwa [hx₁m])
  obtain ⟨hcore, hfrm⟩ := liftRandCore hwidth (hfr_eq.le.trans hfr_ge) hstep hfr_eq.le hex
    fun y hy i hi => (hsup y hy).1 i (hi ⟨0, by omega⟩).symm fun j => hi ⟨65 + j.val, by omega⟩
  have h1n : 1 ≤ n * n := (Nat.one_le_of_lt h.two_le_n).trans (Nat.le_mul_self n)
  refine ⟨μ₀.map (x₁.embedWordRAM .core),
    hcore.mono (Nat.cast_le.mpr ((Nat.add_le_add_right
      (Nat.le_mul_of_pos_right 129 h1n) _).trans_eq (Nat.add_mul 129 cFlat (n * n)).symm)),
    ?_, fun z hz => ?_⟩
  · let P := canonicalSchedule h
    let alt (m : ℕ → ℕ) := extractNodeSeed P 0 (canonicalTreeLayout h c.w 0).mm.streamBase
      (altSeedBaseOffOf P 0) P.cap c.w m
    let g (z : AddressSpace.Data CorePort r) := alt (z.addressSpaces CorePort.core).mem
    have hf : g ∘ x₁.embedWordRAM CorePort.core = fun y => alt y.mem := funext fun y =>
      congrArg (fun b : AddressSpace => alt b.mem)
        (embedWordRAM_addressSpaces_self CorePort.core x₁ y)
    exact ((PMF.map_comp (x₁.embedWordRAM CorePort.core) μ₀ g).trans
      (congrArg (fun f => μ₀.map f) hf)).trans hlaw
  · obtain ⟨hbd, hce, hwe, hfe, hre, hte⟩ := hfrm z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨_, hmod, htop, hbr⟩ := hsup y hy
    rw [hx₁m] at hmod
    obtain ⟨hrep', hpot⟩ := globalSample_treeMemRep c hrep hmod
    have hzm : ((x₁.embedWordRAM CorePort.core y).addressSpaces .core).mem = y.mem :=
      congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self CorePort.core x₁ y)
    refine ⟨hbd, hce, hwe, hfe, hre, ?_⟩
    rw [hzm]
    exact ⟨hmod, fun a ha => (congrFun hzm a).symm.trans (hte a ha), hrep', hpot, htop, hbr⟩

/-! ## Section 2: Non-Vacuity Witnesses -/

/-- Unconditional `V = 1`, `Fits w U`, `¬ Fits w (U + n)` witness exercising
`exists_sampleGlobalSeeds_core` width-freedom, `compilePhysToFlat_not_readsWidth` on
`CoreFlatRegs.mkContiguous`, packed `CfgRep`, both sentinel `opMode = 1` and `opMode = 2`
`GlobalRehashTrigger` contracts, and nonemptiness of `goodBridgeSeeds`. -/
private example :
    let k := thresholdLogN 1 2
    let w := 2 * k + 1
    let n := 2 ^ k
    let U := 2 ^ w - 1
    ∃ (nScr : ℕ) (flat : Cslib.WordRAM.Code .exact ((3 + nScr) + 2 * 6 + 2 + 1 + 2))
      (h : ValidRegime U 1 n n 1 1 2 1) (mem : ℕ → ℕ)
      (S_full : Finset (Fin (canonicalSchedule h).paddedUniv))
      (x : Fin (canonicalSchedule h).paddedUniv),
      let P := canonicalSchedule h
      Fits w U ∧ Fits w 1 ∧ ¬ Fits w (U + n) ∧ ¬flat.ReadsWidth ∧
      CfgRep h w (decodePhysStore h w 0 (fullSpaceWords h w) mem .cfg) ∧
      PaddedKeyEnc U n 1 (n - 1) x ∧
      GlobalRehashTrigger P 1 (S_full.erase x) S_full x ∧
      GlobalRehashTrigger P 2 S_full (S_full.erase x) x ∧
      (goodBridgeSeeds P (bridgeStepBits P) (fun _ => ∅) (fun _ => ∅)).Nonempty := by
  intro k w n U
  obtain ⟨nScr, _, emitC, hspec⟩ := exists_sampleGlobalSeeds_core
  obtain ⟨hnw, _⟩ := hspec (Fin.castAdd nScr) (Fin.natAdd 3)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (Fin.mk.inj he)))
    (fun i j he => (show i.val ≠ 3 + j.val by omega) (congrArg (Fin.val (n := 3 + nScr)) he))
  have hk4 : 4 ≤ k := ValidRegime.four_le_thresholdLogN 1 2
  have ⟨h2k, hn1⟩ : 1 ≤ 2 ^ (2 * k) ∧ 1 ≤ n := ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have hw_eq : 2 ^ w = 2 ^ (2 * k) * 2 := Nat.pow_succ 2 (2 * k)
  have hpow (m : ℕ) : n ^ m = 2 ^ (m * k) := (Nat.pow_mul 2 k m).symm.trans
    (congrArg (2 ^ ·) (Nat.mul_comm k m))
  have h : ValidRegime U 1 n n 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, (thresholdN_eq 1 2).le,
      by rw [pow_one, show 1 + 1 = 2 from rfl, hpow 2]
         omega,
      (pow_one U).trans_le ((Nat.sub_le _ 1).trans
        ((Nat.pow_le_pow_right Nat.two_pos (show w ≤ 3 * k by omega)).trans_eq (hpow 3).symm)),
      hn1, le_rfl, (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans_eq
        (congrArg (n ^ 10 * ·) (Nat.log_pow Nat.one_lt_two k).symm)⟩
  let P := canonicalSchedule h
  have ⟨hU, hV⟩ : Fits w U ∧ Fits w 1 := ⟨show U < 2 ^ w by omega, show 1 < 2 ^ w by omega⟩
  have hfs_fit := (fits_fullSpaceWords h hU.le hV.le).2
  let st (p : PhysPort) := AddressSpace.ofMem w (physPortWords h w p)
    (if p = .cfg then canonicalCfgWord h w else fun _ => 0)
  obtain ⟨mem, _, _, _, _, hdec⟩ := exists_pack_decodePhysStore (base := 0) h
    (fun _ => 0) (fun _ => 0) st (fun _ => fits_zero w)
    (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs_fit) (fun _ => rfl)
    (fun _ => rfl) (fun p => ofMem_bounded fun a _ => by
      cases p <;> first | exact fits_zero w | exact canonicalCfgWord_fits h hU.le hV.le a)
  rw [Nat.zero_add] at hdec
  have hpad : U + n ≤ P.paddedUniv := by
    have hp := P.univ_add_cap_le_paddedUniv
    rwa [canonicalSchedule_univ h, canonicalSchedule_cap h] at hp
  let emb (i : Fin n) : Fin P.paddedUniv := ⟨U + i.val, by omega⟩
  let S_full : Finset (Fin P.paddedUniv) := Finset.univ.image emb
  let x := emb ⟨n - 1, by omega⟩
  have hx_mem : x ∈ S_full := Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hcard : S_full.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ he =>
      Fin.ext (Nat.add_left_cancel (Fin.mk.inj he))), Finset.card_univ, Fintype.card_fin]
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hbr_ne : (goodBridgeSeeds P (bridgeStepBits P) (fun _ => ∅) (fun _ => ∅)).Nonempty := by
    have hhalf := uniform_goodBridgeSeeds_ge_half (canonical_bridgeReady h)
      (fun _ => ∅) (fun _ => ∅)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    by_contra hne
    dsimp only [P] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty,
      MeasureTheory.measure_empty] at hhalf
    exact not_lt_of_ge hhalf (by norm_num)
  let flat := compilePhysToFlat exactAdditiveSimExact (CoreFlatRegs.mkContiguous (3 + nScr))
    ((emitC (Fin.castAdd nScr) (Fin.natAdd 3)).mapPort CorePort.toPhys coreSig_le_physSig)
  exact ⟨nScr, flat, h, mem, S_full, x, hU, hV, show ¬ U + n < 2 ^ w by omega,
    compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw),
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    Or.inr ⟨rfl, by omega, rfl⟩,
    Or.inl ⟨rfl, Finset.notMem_erase _ _, (Finset.insert_erase hx_mem).symm,
      hcard.trans_le hcap.ge⟩,
    Or.inr ⟨rfl, hx_mem, rfl, by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl, hcap, Finset.card_erase_of_mem hx_mem, hcard]⟩, hbr_ne⟩

/-- Conditional flat-lowering witness invoking `compilePhysToFlat_execDist` on
`exists_sampleGlobalSeeds_core` via `CoreFlatRegs.mkContiguous` and `CoreFlatRegs.loadCfgWidth_core`
given a packed state carrying `GlobalSampleCtx` and `TreeMemRep` (a closed `TreeMemRep` witness
awaits the dictionary initializer). -/
private example :
    ∃ (nScr cTot : ℕ) (flat : Cslib.WordRAM.Code .exact ((3 + nScr) + 2 * 6 + 2 + 1 + 2)),
      let rg := CoreFlatRegs.mkContiguous (3 + nScr)
      ¬flat.ReadsWidth ∧
      ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
        (c : GlobalSampleCtx h) (x₀ : Cslib.WordRAM.Data ((3 + nScr) + 2 * 6 + 2 + 1 + 2)),
        let L := fullSpaceWords h c.w
        let st₀ := decodePhysStore h c.w 0 L x₀.mem
        x₀.Bounded c.w → x₀.regs (rg.rm rg.rBase0) = 0 → x₀.regs rg.rLen = L →
        (∀ i : Fin 3, x₀.regs (rg.rm (rg.pack.regMap (Fin.castAdd nScr i))) =
          encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs) i) →
        HasPackHeaderAt 0 (physPrefixLens h c.w) (AddressSpace.ofMem c.w L x₀.mem) →
        CfgRep h c.w (st₀ .cfg) →
        TreeMemRep h c.w 0 c.scheme c.st c.padCard (st₀ .core).mem →
        ∃ (μ_p : PMF (AddressSpace.Data PhysPort (3 + nScr)))
          (ν : PMF (Cslib.WordRAM.Data ((3 + nScr) + 2 * 6 + 2 + 1 + 2))),
          ExecCodeDistBounded c.w L flat x₀ ν ((29 + 3 * (cTot * (n * n)) : ℕ) : ℝ≥0∞) ∧
          RepInv ν μ_p (decodePhysData h c.w 0 L rg)
            (PhysFlatFrame h c.w 0 L rg (x₀.set rg.rW c.w)) := by
  obtain ⟨nScr, cTot, emitC, hspec⟩ := exists_sampleGlobalSeeds_core
  let rg := CoreFlatRegs.mkContiguous (3 + nScr)
  obtain ⟨hnw, hrun⟩ := hspec (Fin.castAdd nScr) (Fin.natAdd 3)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (Fin.mk.inj he)))
    (fun i j he => (show i.val ≠ 3 + j.val by omega) (congrArg (Fin.val (n := 3 + nScr)) he))
  let body := compilePhysToFlat exactAdditiveSimExact rg
    ((emitC (Fin.castAdd nScr) (Fin.natAdd 3)).mapPort CorePort.toPhys coreSig_le_physSig)
  refine ⟨nScr, cTot, .seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW) body,
    fun hr => hr.elim (loadCfgWidth_not_readsWidth _ _)
      (compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw)),
    fun {_ _ _ _ _ _ _ _ h} c x₀ hx₀ hb0 hLen hin hhdr hcfg hrep => ?_⟩
  have hrW_ne : rg.rW ≠ rg.rLen := fun he => by
    have hv := congrArg Fin.val he
    dsimp only [rg, CoreFlatRegs.mkContiguous] at hv
    omega
  obtain ⟨hpre3, hx₃_bd, hx₃_rm, hx₃_Len, hxc_bd, hcw_le, hext⟩ :=
    CoreFlatRegs.loadCfgWidth_core h rg hrW_ne hx₀ hb0 hLen hhdr.1 hcfg
  have hts_le : totalSpaceWords h c.w ≤ coreWords h c.w :=
    (Nat.zero_add _).symm.trans_le (canonical_coreForestGeom h c.u_fit.le).sp_le_cw
  let st₀ := decodePhysStore h c.w 0 (fullSpaceWords h c.w) x₀.mem
  let x_c : AddressSpace.Data CorePort (3 + nScr) :=
    ⟨(x₀.set rg.rW c.w).regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
  obtain ⟨μ_c, hcore, _, _⟩ := hrun c x_c hxc_bd hcfg rfl (hts_le.trans hcw_le)
    (funext fun i => (hx₃_rm _).trans (hin i)) hrep
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ =
      decodePhysData h c.w 0 (fullSpaceWords h c.w) rg (x₀.set rg.rW c.w)
    from AddressSpace.Data.ext rfl hext] at hmap
  obtain ⟨ν, hflat, hri⟩ := compilePhysToFlat_execDist (base := 0) (L := fullSpaceWords h c.w) h
    exactAdditiveSimExact rg hx₃_bd ((hx₃_rm _).trans hb0) hx₃_Len (Function.update_self _ _ _)
    hhdr hmap
  refine ⟨_, ν, ((ExecCodeDistBounded.of_execBounded hpre3).seq_pure hflat).mono ?_, hri⟩
  rw [← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26), ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
    ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
