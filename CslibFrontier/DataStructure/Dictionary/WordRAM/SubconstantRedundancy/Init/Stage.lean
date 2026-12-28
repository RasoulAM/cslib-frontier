/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.StageInv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.StaticTables
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.StageStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import Mathlib.Tactic.Linarith

/-!
# Deterministic Tree-Initialization Staging and Header Helpers on `coreSig`

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5, Algorithm 4) on the two-port
`coreSig` interface (`CorePort.cfg` read-only, `CorePort.core` anchored at `base = 0`), over
`Basis.exact` with `¬ReadsWidth`. Re-exports `StageInitPost` from `Init.StageInv`.

## Main definitions

* `loopSlots`, `LoopRegsAt`: the `15` canonical `CorePort.cfg` slot indices loaded once before the
  level-`1` root-initialization loop and the corresponding `tmp[0..18)` register invariant.
* `loopPrologueCode`: `33`-step `coreSig` prologue loading `loopSlots` into `tmp[0..15)` and
  initializing `tmp[15] = 0`, `tmp[16] = 1`, and `tmp[17] = 0`.

## Main results

* `exists_writeHdr_core`: parameter-free, `¬ReadsWidth` header writer storing `sentCount = P.cap`
  in `[0, sentCountBitsOf P)` and `padCard = 1` in `[sentCountBitsOf P, sentCountBitsOf P + 1)`
  while preserving `StaticInitPost`.
* `loopPrologue_nrw`, `loopPrologue_exec`, `LoopRegsAt.inc_step`: width-blindness and `33`-step
  `Layout.CoreStep` specification for `loopPrologueCode`, plus the `1`-step root-index increment
  advancing `LoopRegsAt` from `k` to `k + 1`.
* `exists_stageInit_core`: parameter-free, `¬ReadsWidth` level-`1` sentinel-staging emitter (no
  explicit `U` or `V` bound and no `Fits w (U + n)`; `x.Bounded w` and `LoopRegsAt` imply weak
  `U ≤ 2 ^ w` via `tmp[9]` and `Fits w (coreWords h w)` via `tmp[0]`), running in at most
  `cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1` steps.

## Implementation notes

* Overflow-free Feistel inversion over the sentinel range `[U, U + n)` splits `(U - 1, 1)` and
  `(U - 1, n)` via `Ops.paddedSplitZeroGenProg` (supporting `U ≤ 2 ^ w` and `¬Fits w (U + n)`
  without forming `U`, `U + n`, or `q * 2 ^ branchBits 0 + rem`), then runs
  `forRangeFoldProg stageInitStepProg` (certified in `Init.StageStep` and `Init.StageInv`) to
  establish `StageInitPost` with `ModifiesStore (SubtreePrePass.harvestFootprint ∅)` on
  `coreView h w 0`.
* A closing unconditional `private example` exercises `exists_writeHdr_core`, `loopPrologue_exec`,
  and `exists_stageInit_core` after `exists_initStaticTables_core` in the `depth = 2`
  overflow-boundary regime (`U = 2 ^ w - 1`, `¬Fits w (U + n)`, `V = 1`) over dirty (all-`1`)
  `CorePort.core` memory.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecPeak ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_op)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords)
open Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc Layout SubtreeSample
open Ops (BuildZeroOneStepPre DescLookupEnv PaddedSplitZeroPre buildPrimZeroOneGenProg
  buildPrimZeroOne_raw_spec canonical_seedEvalReady_forest descEnvOf encDescLookupEnv
  paddedSplitZero paddedSplitZeroGenProg paddedSplitZero_framedTriple
  paddedSplitZero_sentinel_eq realizesBounded_buildPrimZeroOneGen
  realizesBounded_paddedSplitZeroGen)
open SchemeSampler (extractScheme)
open SubtreePrePass (canonicalItemBuf_valid harvest_eleven_le_w)

/-! ## Section 1: Flat `stageInitSubtreeItems` Wrapper -/

section StageProg

private abbrev spec0Res {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

private abbrev spec0St {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

private structure StageInitArgs where
  de : DescLookupEnv
  uMinus1 : ℕ
  cap : ℕ
  branchBits0 : ℕ
  idBits1 : ℕ
  itemsBitOff : ℕ
  rootU1 : ℕ
  deriving DecidableEq

private word_enc_structure encStageInitArgs : StageInitArgs where
  de : encDescLookupEnv, uMinus1 : wordWords, cap : wordWords, branchBits0 : wordWords,
  idBits1 : wordWords, itemsBitOff : wordWords, rootU1 : wordWords

private instance : WordEncoding StageInitArgs := ⟨15, encStageInitArgs⟩

private def stageInitSubtreeItemsGenProg (a : StageInitArgs) : Memory.Prog ℕ := do
  let p0 ← buildPrimZeroOneGenProg a.de
  let lo ← paddedSplitZeroGenProg ((a.uMinus1, a.branchBits0), (1, 1))
  let hi ← paddedSplitZeroGenProg ((a.uMinus1, a.branchBits0), (1, a.cap))
  let buf : ItemBufEnv :=
    ⟨a.de.sc.w, a.de.sc.streamBase, a.itemsBitOff, a.de.descFieldBits,
      6 * a.de.descFieldBits + 1⟩
  let env : StageInitEnv :=
    ⟨buf, p0.topRouter, a.rootU1, a.idBits1, (1 <<< a.idBits1) - 1, lo.2, lo.1, hi.2, hi.1⟩
  forRangeFoldProg stageInitStepProg env (hi.2 - lo.2 + 1) 0

private def StageInitPre (w : ℕ) (a : StageInitArgs) (s : Memory.State) : Prop :=
  let pB := buildPrimZeroOneGenProg a.de
  let s₁ := spec0St s pB
  let pLo := paddedSplitZeroGenProg ((a.uMinus1, a.branchBits0), (1, 1))
  let lo := spec0Res s₁ pLo
  let s₂ := spec0St s₁ pLo
  let pHi := paddedSplitZeroGenProg ((a.uMinus1, a.branchBits0), (1, a.cap))
  let hi := spec0Res s₂ pHi
  let s₃ := spec0St s₂ pHi
  let buf : ItemBufEnv :=
    ⟨a.de.sc.w, a.de.sc.streamBase, a.itemsBitOff, a.de.descFieldBits,
      6 * a.de.descFieldBits + 1⟩
  let env : StageInitEnv :=
    ⟨buf, (spec0Res s pB).topRouter, a.rootU1, a.idBits1, (1 <<< a.idBits1) - 1,
      lo.2, lo.1, hi.2, hi.1⟩
  Fits w 6 ∧ Fits w (6 * a.de.descFieldBits + 1) ∧
  1 ≤ 1 <<< a.idBits1 ∧ Fits w (1 <<< a.idBits1) ∧
  lo.2 ≤ hi.2 ∧ Fits w (hi.2 - lo.2 + 1) ∧
  BuildZeroOneStepPre w a.de s ∧
  PaddedSplitZeroPre w ((a.uMinus1, a.branchBits0), (1, 1)) s₁ ∧
  PaddedSplitZeroPre w ((a.uMinus1, a.branchBits0), (1, a.cap)) s₂ ∧
  forRangeFoldSafe stageInitStepProg StageInitStepPre w env (hi.2 - lo.2 + 1) 0 s₃

private theorem realizesBounded_stageInitSubtreeItems :
    RealizesBounded .exact stageInitSubtreeItemsGenProg encode encode StageInitPre
      (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_stageInitStep
    one_le_memoryCost_stageInitStep
  realize [realizesBounded_buildPrimZeroOneGen, realizesBounded_paddedSplitZeroGen, hLoop]
  all_goals
    obtain ⟨h6, hstr, hsh1, hshf, hqle, hnb, hbp, hpsLo, hpsHi, hsafe⟩ := h
    first
      | exact hbp | exact hpsLo | exact hpsHi | exact hsafe | exact hqle | exact hnb
      | exact hsh1 | exact hshf | exact h6.of_le (by decide) | exact hstr.of_le (by omega)

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev canonicalStageInitArgs (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w rootU1 : ℕ) : StageInitArgs :=
  let P := canonicalSchedule h
  { de := descEnvOf (canonicalTreeLayout h w 0)
    uMinus1 := U - 1, cap := P.cap, branchBits0 := P.branchBits 0
    idBits1 := P.idBits 1, itemsBitOff := workSubtreeItemsOffOf P, rootU1 := rootU1 }

private theorem stageInitSubtreeItems_spec {w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hg : StageInitGeom h w) (hfr : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hwf : Memory.WellFormed w s₀)
    (hcl : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₀.mem)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (descBaseOffOf (canonicalSchedule h))
      (descFieldBits (canonicalSchedule h)) w (canonicalSchedule h).cap s₀.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let a := canonicalStageInitArgs h w u₁.val
    StageInitPre w a s₀ ∧
    Memory.FramedTriple w s₀ (stageInitSubtreeItemsGenProg a)
      (96 + (routerRoundCostBound P 0 P.cap + 26) * stageNumBlocks U n P)
      (Ops.queryModSet h w 0) (StageInitPost h w u₁ s₀) := by
  intro P a
  let B := 2 ^ P.branchBits 0
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hrdy₀ := canonical_seedEvalReady_forest h hU hfr hcl
  obtain ⟨hbp_pre, hbp_ft⟩ := buildPrimZeroOne_raw_spec hU hfr hdesc
  have ⟨hu1, huc⟩ : U - 1 + 1 = U ∧ U - 1 + P.cap = U + n - 1 := ⟨by omega, by omega⟩
  have hlo_eq : paddedSplitZero (U - 1) (P.branchBits 0) 1 1 = (U % B, U / B) := by
    rw [paddedSplitZero_sentinel_eq, hu1]
  have hhi_eq : paddedSplitZero (U - 1) (P.branchBits 0) 1 P.cap =
      ((U + n - 1) % B, (U + n - 1) / B) := by rw [paddedSplitZero_sentinel_eq, huc]
  obtain ⟨hsafe, hloop⟩ := stageInit_loop_framed hU hfr hwf hrdy₀ u₁
  obtain ⟨hbp_r, hbp_s⟩ := hbp_ft.post
  have hbp_r0 := (clientResult_width w _ s₀).symm.trans hbp_r
  have hbp_s0 := (clientState_width w _ s₀).symm.trans hbp_s
  obtain ⟨hlo_r0, hlo_s0⟩ := (paddedSplitZero_framedTriple 0 (U - 1) (P.branchBits 0) 1 1 s₀).post
  obtain ⟨hhi_r0, hhi_s0⟩ :=
    (paddedSplitZero_framedTriple 0 (U - 1) (P.branchBits 0) 1 P.cap s₀).post
  have hqhi_w : (U + n - 1) / B < 2 ^ w := (hg.qHi_lt_r0.trans hg.r0_lt_U).trans_le hU
  obtain ⟨_, _, _, _, hbd1, _, _⟩ :=
    canonicalItemBuf_valid (cap := 1) hU hrdy₀.hfr_st ((Nat.succ_pos _).trans_le hg.nb_le_max)
  have hfit_um1 : Fits w (U - 1) := show U - 1 < 2 ^ w by omega
  refine ⟨?_, ?_⟩
  · dsimp only [StageInitPre, spec0Res, spec0St, a, canonicalStageInitArgs]
    rw [hbp_s0, hlo_s0, hhi_s0, hbp_r0, hlo_r0, hlo_eq, hhi_r0, hhi_eq]
    exact ⟨hg.fit_six,
      hg.fit_fbo.of_le ((Nat.one_mul _).symm.le.trans ((Nat.le_add_left _ _).trans hbd1)),
      Nat.one_le_two_pow.trans_eq (Nat.one_shiftLeft (P.idBits 1)).symm,
      Eq.mpr (congrArg (Fits w) (Nat.one_shiftLeft (P.idBits 1)))
        (Nat.pow_lt_pow_right Nat.one_lt_two hrdy₀.hid1_lt),
      hg.qLo_le_qHi, hg.fit_nb, hbp_pre,
      ⟨hfit_um1, hg.fit_six.of_le (by decide), hg.two_B_le,
        fun _ => (congrArg (· / B) hu1).trans_lt (hg.qLo_le_qHi.trans_lt hqhi_w)⟩,
      ⟨hfit_um1, show P.cap < 2 ^ w by omega, hg.two_B_le,
        fun _ => (congrArg (· / B) huc).trans_lt hqhi_w⟩, hsafe⟩
  · dsimp only [stageInitSubtreeItemsGenProg, a, canonicalStageInitArgs]
    refine Memory.FramedTriple.mono (Q := StageInitPost h w u₁ s₀) ?_
      (congrArg (96 + ·) ((Nat.zero_add _).trans (Nat.zero_add _))).le (fun _ _ hp => hp)
    refine hbp_ft.call_eq (Set.empty_subset _)
      ((paddedSplitZero_framedTriple w (U - 1) (P.branchBits 0) 1 1 s₀).call_eq
        (Set.empty_subset _)
        ((paddedSplitZero_framedTriple w (U - 1) (P.branchBits 0) 1 P.cap s₀).call_eq
          (Set.empty_subset _) ?_))
    rw [hlo_eq, hhi_eq]
    exact hloop

end StageProg

/-! ## Section 2: Header Writer, Loop Prologue, and `coreSig` Staging Step -/

section CoreWrappers

private def hdrSlots (i : Fin 5) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 65 | _ => 66

private def hdrIdx1 (i : Fin 5) : Fin 7 := match i.val with
  | 0 => 2 | 1 => 5 | 2 => 4 | 3 => 1 | _ => 3

private def hdrIdx2 (i : Fin 5) : Fin 7 := match i.val with
  | 0 => 2 | 1 => 4 | 2 => 6 | 3 => 1 | _ => 6

private theorem bitWrite_enc_eq (f : Fin 5 → ℕ) (a : BitAccess) (v : ℕ)
    (h0 : f 0 = a.base) (h1 : f 1 = a.bitPos) (h2 : f 2 = a.width)
    (h3 : f 3 = a.wordBits) (h4 : f 4 = v) :
    f = encode (a, v) :=
  funext (Fin.addCases (m := 4) (n := 1)
    (fun j => (show f (Fin.castAdd 1 j) = encBitAccess a j from match j with
      | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3).trans
        (appendWords_castAdd encBitAccess wordWords (a, v) j).symm)
    (fun | ⟨0, _⟩ => h4.trans (appendWords_natAdd encBitAccess wordWords (a, v) 0).symm))

private def WriteBitPre : ℕ → BitAccess × ℕ → Memory.State → Prop :=
  fun w (a, _) s => BitAccessPre w a s

private theorem runHdrWrite {r m w L nWb cWb sb pos wd v tot : ℕ}
    {eWb : ∀ {r : ℕ}, Fin r → (Fin 5 → Fin r) → (Fin (0 + nWb + 1) → Fin r) →
      Cslib.WordRAM.Code .exact r}
    (hWb : Realizes.SpecBounded (k := 5) (l := 0) .exact writeBitsAtGenProg encode encode
      WriteBitPre (fun _ _ => 0) nWb cWb eWb)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : 7 + (0 + nWb + 1) ≤ m)
    (idx : Fin 5 → Fin 7) (hpos : ∀ i, 0 < (idx i).val)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w) (hw : (x.addressSpaces .core).width = w)
    (hL : L ≤ (x.addressSpaces .core).frontier) (hfr_reg : x.regs (tmp ⟨0, by omega⟩) = L)
    (hw_pos : 0 < w) (hkw : wd ≤ w) (hbit : pos < tot) (htot : sb + packedWords tot 1 w ≤ L)
    (hin : x.regs ∘ (fun i => tmp ⟨(idx i).val, by omega⟩) =
      encode ((⟨sb, pos, wd, w⟩ : BitAccess), v)) :
    ∃ z, CoreStep w L tmp (AddressSpace.Code.ofCode .core rfl
        (eWb (tmp ⟨0, by omega⟩) (fun i => tmp ⟨(idx i).val, by omega⟩)
          (fun j : Fin (0 + nWb + 1) => tmp ⟨7 + j.val, by omega⟩))) x z (cWb * 5) ∧
      (z.addressSpaces .core).mem = writeBitsAt sb pos wd w (x.addressSpaces .core).mem v ∧
      (∀ a < sb, (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) ∧
      ∀ i : Fin 7, z.regs (tmp ⟨i.val, by omega⟩) = x.regs (tmp ⟨i.val, by omega⟩) := by
  have hfs := htot.trans_eq hfr_reg.symm
  obtain ⟨_, z, hs, hst, hout, _, hkp⟩ := runDetIdx (k := 5) (l := 0) (nS := nWb) (C := cWb)
    (p := writeBitsAtGenProg) (input := encode) (output := encode) (safe := WriteBitPre)
    (emit := eWb) (d := ((⟨sb, pos, wd, w⟩ : BitAccess), v))
    hWb htmp hm (by decide) idx hpos hx hw hL hfr_reg hin
    ⟨tot, rfl, hw_pos, hkw, hbit, hfs⟩
    (writeBitsAtGenProg_framedTriple (a := ⟨sb, pos, wd, w⟩) (val := v) rfl hkw hbit
      (wellFormed_memoryState (hx.toWordRAMData hw.le)) hfs)
    (fun _ _ ht => by rw [ht])
  have hm' := congrArg Memory.State.mem hst
  exact ⟨z, hs, hm', fun a ha => hout a fun ⟨hge, _⟩ => Nat.not_lt_of_ge hge ha, hkp⟩

/-- Parameter-free, `¬ReadsWidth` two-port `coreSig` (`Basis.exact`) header writer storing
`sentCount = P.cap` in `[0, sentCountBitsOf P)` and `padCard = 1` in
`[sentCountBitsOf P, sentCountBitsOf P + 1)` in constant `cH` steps under `U ≤ 2 ^ w` and
`V ≤ 2 ^ w`, preserving `StaticInitPost` and core words at or above `coreWords h w`. -/
theorem exists_writeHdr_core :
    ∃ (nH cH : ℕ)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nH ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nH ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (x : AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h w 0).mm.streamBase
          U ≤ 2 ^ w → V ≤ 2 ^ w → x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = w →
          coreWords h w ≤ (x.addressSpaces .core).frontier →
          ∃ z, CoreStep w (coreWords h w) tmp (emit tmp hm) x z cH ∧
            readBitsAt sb 0 (sentCountBitsOf P) w (z.addressSpaces .core).mem = P.cap ∧
            readBitsAt sb (sentCountBitsOf P) 1 w (z.addressSpaces .core).mem = 1 ∧
            ∀ scheme, StaticInitPost h w scheme (x.addressSpaces .core).mem →
              StaticInitPost h w scheme (z.addressSpaces .core).mem := by
  obtain ⟨nWb, cWb, eWb, hWb⟩ := realizesBounded_writeBitsAtGen
  have hWb' : Realizes.SpecBounded (k := 5) (l := 0) .exact writeBitsAtGenProg
      encode encode WriteBitPre (fun _ _ => 0) nWb cWb eWb := hWb
  have ⟨hp1, hp2⟩ : (∀ i, 0 < (hdrIdx1 i).val) ∧ (∀ i, 0 < (hdrIdx2 i).val) := by decide
  refine ⟨7 + (0 + nWb + 1), 12 + 10 * cWb,
    fun tmp hm => .seq (.seq (loadCfg01Code 5 hdrSlots tmp (by omega))
        (AddressSpace.Code.ofCode .core rfl (eWb (tmp ⟨0, by omega⟩)
          (fun i => tmp ⟨(hdrIdx1 i).val, by omega⟩)
          (fun j : Fin (0 + nWb + 1) => tmp ⟨7 + j.val, by omega⟩))))
      (AddressSpace.Code.ofCode .core rfl (eWb (tmp ⟨0, by omega⟩)
        (fun i => tmp ⟨(hdrIdx2 i).val, by omega⟩)
        (fun j : Fin (0 + nWb + 1) => tmp ⟨7 + j.val, by omega⟩))),
    fun tmp hm htmp => ?_⟩
  have hnw (idx : Fin 5 → Fin 7) (hp : ∀ i, 0 < (idx i).val) :=
    spec_nrw_idx (k := 5) (l := 0) (nS := nWb) (C := cWb) (p := writeBitsAtGenProg)
      (input := encode) (output := encode) (safe := WriteBitPre) (emit := eWb)
      hWb' htmp hm (by decide : 0 < 7) idx hp
  refine ⟨nrw_seq (nrw_seq (loadCfg01_nrw hdrSlots tmp (by omega)) (hnw hdrIdx1 hp1))
      (hnw hdrIdx2 hp2), fun {_ _ _ _ _ _ _ _ w} h x hU hV hx hcfg hw hfr => ?_⟩
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  let scb := sentCountBitsOf P
  have hg := canonical_coreForestGeom h hU
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) (harvest_eleven_le_w h hU)
  have hscb_w : scb ≤ w := (Nat.clog_mono_right 2 (Nat.le_succ (P.cap + 1))).trans hg.ptr_le_w
  have hsch_fbo : schemeBitOffOf P ≤ forestBitOffOf P := coreStreamCut_mono h (by decide : 3 ≤ 23)
  have hscb_lt : scb < forestBitOffOf P := Nat.lt_of_succ_le hsch_fbo
  obtain ⟨x₁, hs₁, hm₁, ht₁, h5, h6⟩ :=
    loadCfg01_exec (L := coreWords h w) h hU hV hdrSlots (by decide) htmp (by omega) hx hcfg
  have hw₁ := hs₁.width_eq.trans hw
  obtain ⟨x₂, hs₂, hm₂, hout₂, hkp₂⟩ := runHdrWrite (eWb := eWb) hWb' htmp hm hdrIdx1 hp1
    hs₁.bounded hw₁ (hfr.trans_eq hs₁.fr_eq.symm) (ht₁ 0) hw_pos hscb_w
    (Nat.zero_lt_of_lt hscb_lt) hg.fr_fbo
    (bitWrite_enc_eq _ ⟨sb, 0, scb, w⟩ P.cap (ht₁ 2) h5 (ht₁ 4) (ht₁ 1) (ht₁ 3))
  obtain ⟨x₃, hs₃, hm₃, hout₃, _⟩ := runHdrWrite (eWb := eWb) hWb' htmp hm hdrIdx2 hp2
    hs₂.bounded (hs₂.width_eq.trans hw₁) (hfr.trans_eq (hs₂.fr_eq.trans hs₁.fr_eq).symm)
    ((hkp₂ 0).trans (ht₁ 0)) hw_pos hw_pos hscb_lt hg.fr_fbo
    (bitWrite_enc_eq _ ⟨sb, scb, 1, w⟩ 1 ((hkp₂ 2).trans (ht₁ 2)) ((hkp₂ 4).trans (ht₁ 4))
      ((hkp₂ 6).trans h6) ((hkp₂ 1).trans (ht₁ 1)) ((hkp₂ 6).trans h6))
  have hcap_lt : P.cap < 2 ^ scb :=
    (Nat.lt_succ_self P.cap).trans_le (Nat.le_pow_clog Nat.one_lt_two (P.cap + 1))
  have hkeep (off k : ℕ) (hlo : schemeBitOffOf P ≤ off) :
      readBitsAt sb off k w (x₃.addressSpaces .core).mem =
        readBitsAt sb off k w (x.addressSpaces .core).mem := by
    rw [hm₃, readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl hlo), hm₂,
      readBitsAt_writeBitsAt_of_disjoint hw_pos
        (Or.inl ((Nat.zero_add scb).le.trans ((Nat.le_succ scb).trans hlo))), hm₁]
  refine ⟨x₃, ((hs₁.seq hs₂).seq hs₃).mono_bound (by omega), ?_, ?_, fun _ hp => ?_⟩
  · rw [hm₃, readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (Nat.zero_add scb).le), hm₂,
      readBitsAt_writeBitsAt_self _ _ _ _ _ hcap_lt]
  · rw [hm₃, readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide : 1 < 2 ^ 1)]
  · exact StaticInitPost.congr_of_bits hU hp (hp.clmulRep.congr hw_pos fun a _ ha2 =>
      (hout₃ a ha2).trans ((hout₂ a ha2).trans (congrFun hm₁ a)))
      (fun o k _ hlo _ => hkeep o k hlo) (fun o k _ hlo _ => hkeep o k (hsch_fbo.trans hlo))

/-- The `15` canonical `CorePort.cfg` slot indices loaded into `tmp[0..15)` before the level-`1`
root-initialization loop (with slot `14` mapping to `5`, i.e. `numRoots = P.numNodes 1`). -/
@[expose] def loopSlots (i : Fin 15) : ℕ := match i.val with
  | 0 => 36 | 1 => 2 | 2 => 3 | 3 => 37 | 4 => 38 | 5 => 39 | 6 => 40 | 7 => 18
  | 8 => 19 | 9 => 0 | 10 => 65 | 11 => 64 | 12 => 12 | 13 => 31 | _ => 5

private def stageSrcIdx (i : Fin 15) : Fin 18 := match i.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 15 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | _ => 17

/-- Register invariant on `tmp[0..18)` carried across the level-`1` root-initialization loop at
current root index `u1`. -/
structure LoopRegsAt {U V n R p_min q_min p_max q_max r m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (tmp : Fin m → Fin r) (hm : 18 ≤ m) (u1 : ℕ)
    (x : AddressSpace.Data CorePort r) : Prop where
  /-- Registers `tmp[0..15)` hold the canonical configuration words selected by `loopSlots`. -/
  cfg_eq : ∀ i : Fin 15, x.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (loopSlots i)
  /-- Register `tmp[15]` holds `0` (`scratchBase`). -/
  zero_eq : x.regs (tmp ⟨15, by omega⟩) = 0
  /-- Register `tmp[16]` holds the loop-increment constant `1`. -/
  one_eq : x.regs (tmp ⟨16, by omega⟩) = 1
  /-- Register `tmp[17]` holds the current level-`1` root index `u1`. -/
  u1_eq : x.regs (tmp ⟨17, by omega⟩) = u1

/-- Parameter-free `33`-step `coreSig` prologue loading `loopSlots` into `tmp[0..15)` and setting
`tmp[15] = 0`, `tmp[16] = 1`, and `tmp[17] = 0`. -/
def loopPrologueCode {r m : ℕ} (tmp : Fin m → Fin r) (hm : 18 ≤ m) :
    AddressSpace.Code coreSig .exact r :=
  .seq (loadCfg01Code 15 loopSlots tmp (by omega)) (.op (.const (tmp ⟨17, by omega⟩) 0))

/-- `loopPrologueCode` does not read the machine word width. -/
theorem loopPrologue_nrw {r m : ℕ} (tmp : Fin m → Fin r) (hm : 18 ≤ m) :
    ¬(loopPrologueCode tmp hm).ReadsWidth :=
  nrw_seq (loadCfg01_nrw loopSlots tmp (by omega)) (mt (readsWidth_op _).mp id)

/-- Execute `loopPrologueCode` in `33` steps under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`, leaving
`CorePort.core` memory unchanged and establishing `LoopRegsAt` at root index `0`. -/
theorem loopPrologue_exec {U V n R p_min q_min p_max q_max r m w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : 18 ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    ∃ y, CoreStep w (coreWords h w) tmp (loopPrologueCode tmp hm) x y 33 ∧
      (y.addressSpaces .core).mem = (x.addressSpaces .core).mem ∧
      LoopRegsAt h w tmp hm 0 y := by
  obtain ⟨y₀, hy₀, hym, ht, h15, h16⟩ :=
    loadCfg01_exec (L := coreWords h w) h hU hV loopSlots (by decide) htmp (by omega) hx hcfg
  let r17 : Fin r := tmp ⟨17, by omega⟩
  exact ⟨y₀.set r17 0, hy₀.setOp ⟨17, by omega⟩ (CodeExecPeak.const (fits_zero w)), hym,
    ⟨fun i => (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by omega : i.val ≠ 17)))
        _ _).trans (ht i),
      (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 15 ≠ 17))) _ _).trans h15,
      (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (by decide : 16 ≠ 17))) _ _).trans h16,
      by rw [AddressSpace.Data.set_regs, Function.update_self]⟩⟩

/-- Increment `tmp[17]` from `k` to `k + 1` via `tmp[16] = 1` in one `CoreStep`, transporting
`LoopRegsAt` from `x` whenever `q` agrees with `x` on `tmp[0..18)`. -/
theorem LoopRegsAt.inc_step {U V n R p_min q_min p_max q_max r m w k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {tmp : Fin m → Fin r} {hm : 18 ≤ m}
    {x q : AddressSpace.Data CorePort r} (hregs : LoopRegsAt h w tmp hm k x)
    (htmp : Function.Injective tmp) (hq : q.Bounded w) (hfit : Fits w (k + 1))
    (hkp : ∀ j (hj : j < 18), q.regs (tmp ⟨j, by omega⟩) = x.regs (tmp ⟨j, by omega⟩)) :
    let r17 : Fin r := tmp ⟨17, by omega⟩
    CoreStep w (coreWords h w) tmp
      (.op (.exactBin .add r17 r17 (tmp ⟨16, by omega⟩))) q (q.set r17 (k + 1)) 1 ∧
    LoopRegsAt h w tmp hm (k + 1) (q.set r17 (k + 1)) := by
  intro r17
  have hne (j : ℕ) (hj : j < 17) :
      (q.set r17 (k + 1)).regs (tmp ⟨j, by omega⟩) = x.regs (tmp ⟨j, by omega⟩) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj))) _ _).trans
      (hkp j (Nat.lt_succ_of_lt hj))
  exact ⟨CoreStep.of_reg (L := coreWords h w) (tmp := tmp) hq
      (CodeExecPeak.exactBin (f := .add) (d := r17) (i := r17) (j := tmp ⟨16, by omega⟩)
        (v := k + 1) (congrArg some (congrArg₂ (· + ·) ((hkp 17 (by decide)).trans hregs.u1_eq)
          ((hkp 16 (by decide)).trans hregs.one_eq))) hfit)
      rfl (fun _ hi => Function.update_of_ne (hi ⟨17, by omega⟩).symm _ _),
    ⟨fun i => (hne i.val (by omega)).trans (hregs.cfg_eq i),
      (hne 15 (by decide)).trans hregs.zero_eq, (hne 16 (by decide)).trans hregs.one_eq,
      by rw [AddressSpace.Data.set_regs, Function.update_self]⟩⟩

private theorem stageArgs_enc_eq {U V n R p_min q_min p_max q_max r m w u1 : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {tmp : Fin m → Fin r} (hm : 18 ≤ m) {x : AddressSpace.Data CorePort r}
    (hregs : LoopRegsAt h w tmp hm u1 x) :
    x.regs ∘ (fun i => tmp ⟨(stageSrcIdx i).val, (stageSrcIdx i).isLt.trans_le hm⟩) =
      encode (canonicalStageInitArgs h w u1) :=
  let d := canonicalStageInitArgs h w u1
  have hde := encDescLookupEnv_of_cfg h
    (fun i => x.regs (tmp ⟨(stageSrcIdx (Fin.castAdd 6 i)).val, (stageSrcIdx _).isLt.trans_le hm⟩))
    (hregs.cfg_eq 1) (hregs.cfg_eq 2) (hregs.cfg_eq 3) hregs.zero_eq
    (hregs.cfg_eq 4) (hregs.cfg_eq 5) (hregs.cfg_eq 6) (hregs.cfg_eq 7) (hregs.cfg_eq 8)
  funext (Fin.addCases (m := 9) (n := 6) (fun i => (hde i).trans (encStageInitArgs_de d i).symm)
    (fun
      | ⟨0, _⟩ => (hregs.cfg_eq 9).trans (encStageInitArgs_coord_9 d).symm
      | ⟨1, _⟩ => (hregs.cfg_eq 10).trans (encStageInitArgs_coord_10 d).symm
      | ⟨2, _⟩ => (hregs.cfg_eq 11).trans (encStageInitArgs_coord_11 d).symm
      | ⟨3, _⟩ => (hregs.cfg_eq 12).trans (encStageInitArgs_coord_12 d).symm
      | ⟨4, _⟩ => (hregs.cfg_eq 13).trans (encStageInitArgs_coord_13 d).symm
      | ⟨5, _⟩ => hregs.u1_eq.trans (encStageInitArgs_coord_14 d).symm))

/-- Parameter-free, `¬ReadsWidth` two-port `coreSig` (`Basis.exact`) emitter staging all initial
sentinel keys routed to level-`1` root `u₁` into `canonicalItemBuf h w 0` without requiring an
explicit `U` or `V` bound or `Fits w (U + n)` (`x.Bounded w` and `LoopRegsAt` imply weak
`U ≤ 2 ^ w` via `tmp[9]` and `Fits w (coreWords h w)` via `tmp[0]`), writing the staged count `len`
to `tmp[18]`, preserving `LoopRegsAt` on `tmp[0..18)`, and establishing `StageInitPost` in at most
`cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1` steps. -/
theorem exists_stageInit_core :
    ∃ (nSt cSt : ℕ) (h19 : 19 ≤ nSt)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nSt ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nSt ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (u₁ : Fin ((canonicalSchedule h).numNodes 1))
          (x : AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let tl := canonicalTreeLayout h w 0
          x.Bounded w → (x.addressSpaces .core).width = w →
          coreWords h w ≤ (x.addressSpaces .core).frontier →
          LoopRegsAt h w tmp (by omega) u₁.val x →
          ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w (x.addressSpaces .core).mem →
          LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase (descBaseOffOf P)
            (descFieldBits P) w P.cap (x.addressSpaces .core).mem →
          ∃ len z,
            CoreStep w (coreWords h w) tmp (emit tmp hm) x z
              (cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1) ∧
            z.regs (tmp ⟨18, by omega⟩) = len ∧
            LoopRegsAt h w tmp (by omega) u₁.val z ∧
            StageInitPost h w u₁ ⟨(x.addressSpaces .core).mem, coreWords h w⟩ len
              ⟨(z.addressSpaces .core).mem, coreWords h w⟩ := by
  obtain ⟨nS, cS, eS, hS⟩ := realizesBounded_stageInitSubtreeItems
  have hpos : ∀ i, 0 < (stageSrcIdx i).val := by decide
  refine ⟨18 + (1 + nS + 1), 175 * cS, by omega,
    fun tmp hm => AddressSpace.Code.ofCode .core rfl (eS (tmp ⟨0, by omega⟩)
      (fun i => tmp ⟨(stageSrcIdx i).val, by omega⟩)
      (fun j : Fin (1 + nS + 1) => tmp ⟨18 + j.val, by omega⟩)),
    fun tmp hm htmp => ⟨spec_nrw_idx hS htmp hm (by decide : 0 < 18) stageSrcIdx hpos,
      fun {U _ n _ _ _ _ _ w} h u₁ x hx hw hfr hregs hcl hdesc => ?_⟩⟩
  let P := canonicalSchedule h
  have hU : U ≤ 2 ^ w := by
    have hr9 : x.regs (tmp ⟨9, by omega⟩) = U - 1 := hregs.cfg_eq 9
    have h9 : U - 1 < 2 ^ w := hr9.symm.le.trans_lt (hx.1 (tmp ⟨9, by omega⟩))
    omega
  have hg := canonical_stageInitGeom h hU
  have hfr_reg : x.regs (tmp ⟨0, by omega⟩) = coreWords h w := hregs.cfg_eq 0
  obtain ⟨hpre, hft⟩ := stageInitSubtreeItems_spec
    (s₀ := memoryState (tmp ⟨0, by omega⟩) (x.toWordRAMData CorePort.core))
    hU hg (hg.sp_le_cw.trans_eq hfr_reg.symm)
    (wellFormed_memoryState (hx.toWordRAMData hw.le)) hcl hdesc u₁
  obtain ⟨len, z, hs, hpost, _, hout, hkp⟩ := runDetIdx hS htmp hm (by decide) stageSrcIdx hpos
    hx hw hfr hfr_reg (stageArgs_enc_eq h (by omega) hregs) hpre hft (fun _ _ hp => hp.fr_eq)
  have hnf1 : 1 ≤ P.nFloor 1 := P.nFloor_pos 1 (Nat.one_le_of_lt P.two_le_depth)
  have hnb : stageNumBlocks U n P ≤ P.nFloor 1 + 2 := hg.nb_le_nf
  have hmc : 96 + (routerRoundCostBound P 0 P.cap + 26) * stageNumBlocks U n P + 1 ≤
      175 * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1 := by nlinarith
  exact ⟨len, z, hs.mono_bound ((Nat.mul_le_mul_left cS hmc).trans_eq (by
      rw [← Nat.mul_assoc cS, ← Nat.mul_assoc cS, Nat.mul_comm cS 175])), hout 0,
    ⟨fun i => (hkp ⟨i.val, by omega⟩).trans (hregs.cfg_eq i),
      (hkp 15).trans hregs.zero_eq, (hkp 16).trans hregs.one_eq, (hkp 17).trans hregs.u1_eq⟩,
    Eq.mp (congrArg (fun s => StageInitPost h w u₁ s len _)
      (congrArg (Memory.State.mk _) hfr_reg)) hpost⟩

end CoreWrappers

/-! ## Section 3: Closed Non-Vacuity Witness -/

section Witness

/-- Unconditional `depth = 2` overflow-boundary witness (`U = 2 ^ w - 1`,
`¬Fits w (U + n)`, `V = 1`) over dirty (all-`1`) `CorePort.core` memory exercising the header
writer, loop prologue, and root-`0` sentinel staging step after `exists_initStaticTables_core`. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let w := 2 * L + 1
    ∃ (h : ValidRegime (2 ^ w - 1) 1 (2 ^ L) (2 ^ (L - s)) 1 1 2 1)
      (nScr len tH tS : ℕ) (h19 : 19 ≤ nScr)
      (cH cP cS : AddressSpace.Code coreSig .exact nScr)
      (y y₁ y₂ y₃ : AddressSpace.Data CorePort nScr),
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      P.depth = 2 ∧ ¬Fits w ((2 ^ w - 1) + 2 ^ L) ∧
      ¬cH.ReadsWidth ∧ ¬cP.ReadsWidth ∧ ¬cS.ReadsWidth ∧
      CoreStep w (coreWords h w) id cH y y₁ tH ∧ CoreStep w (coreWords h w) id cP y₁ y₂ 33 ∧
      (y₂.addressSpaces .core).mem = (y₁.addressSpaces .core).mem ∧
      CoreStep w (coreWords h w) id cS y₂ y₃
        (tS * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1) ∧
      readBitsAt sb 0 (sentCountBitsOf P) w (y₁.addressSpaces .core).mem = P.cap ∧
      readBitsAt sb (sentCountBitsOf P) 1 w (y₁.addressSpaces .core).mem = 1 ∧
      StaticInitPost h w (extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w
        (leafU P) (leafN P) (y.addressSpaces .core).mem) (y₁.addressSpaces .core).mem ∧
      y₃.regs ⟨18, h19⟩ = len ∧
      StageInitPost h w ⟨0, P.numNodes_pos 1⟩ ⟨(y₂.addressSpaces .core).mem, coreWords h w⟩
        len ⟨(y₃.addressSpaces .core).mem, coreWords h w⟩ := by
  intro s L w
  obtain ⟨h, hd2, hfitU, hnofit⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  have h1 : Fits w 1 := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  obtain ⟨nI, _, eI, hI⟩ := exists_initStaticTables_core
  obtain ⟨nH, tH, eH, hH⟩ := exists_writeHdr_core
  obtain ⟨nSt, tS, h19St, eSt, hSt⟩ := exists_stageInit_core
  let nScr := max nI (max nH nSt)
  have hmH : nH ≤ nScr := (le_max_left _ _).trans (le_max_right _ _)
  have hmSt : nSt ≤ nScr := (le_max_right _ _).trans (le_max_right _ _)
  let x : AddressSpace.Data CorePort nScr :=
    ⟨fun _ => 0, fun
      | .cfg => AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)
      | .core => AddressSpace.ofMem w (coreWords h w) (fun _ => 1)⟩
  have hx : x.Bounded w := ⟨fun _ => fits_zero w, fun
    | .cfg => ofMem_bounded fun a _ => canonicalCfgWord_fits h hfitU.le h1.le a
    | .core => ofMem_bounded fun _ _ => h1⟩
  have hcfg : CfgRep h w (x.addressSpaces .cfg) := ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  obtain ⟨_, hrunI⟩ := hI h (Fin.castLE (le_max_left nI (max nH nSt))) (Fin.castLE_injective _)
  obtain ⟨μ, _, _, hsup⟩ := hrunI x hfitU.le h1.le hx hcfg rfl le_rfl
  obtain ⟨y, hy⟩ := μ.support_nonempty
  obtain ⟨hyb, hycfg, hyw, hyfr, _, _, hyp⟩ := hsup y hy
  obtain ⟨hnwH, hrunH⟩ := hH id hmH Function.injective_id
  obtain ⟨y₁, hs₁, hsc, hpc, hpres⟩ := hrunH h y hfitU.le h1.le hyb
    (Eq.mpr (congrArg (CfgRep h w) hycfg) hcfg) hyw hyfr.symm.le
  have hyp₁ := hpres _ hyp
  have hw₁ := hs₁.width_eq.trans hyw
  have hfr₁ : coreWords h w ≤ (y₁.addressSpaces .core).frontier := (hs₁.fr_eq.trans hyfr).symm.le
  obtain ⟨y₂, hs₂, hm₂, hregs₂⟩ := loopPrologue_exec h hfitU.le h1.le Function.injective_id
    (by omega : 18 ≤ nScr) hs₁.bounded
    (Eq.mpr (congrArg (CfgRep h w) (hs₁.cfg_eq.trans hycfg)) hcfg)
  obtain ⟨hnwS, hrunS⟩ := hSt id hmSt Function.injective_id
  obtain ⟨len, y₃, hs₃, hlen, _, hpost⟩ := hrunS h ⟨0, (canonicalSchedule h).numNodes_pos 1⟩ y₂
    hs₂.bounded (hs₂.width_eq.trans hw₁) (hfr₁.trans_eq hs₂.fr_eq.symm) hregs₂
    (hm₂.symm ▸ hyp₁.clmulRep) (hm₂.symm ▸ hyp₁.descRep)
  exact ⟨h, nScr, len, tH, tS, h19St.trans hmSt, eH id hmH, loopPrologueCode id (by omega),
    eSt id hmSt, y, y₁, y₂, y₃, hd2, hnofit, hnwH, loopPrologue_nrw id (by omega), hnwS,
    hs₁, hs₂, hm₂, hs₃, hsc, hpc, hyp₁, hlen, hpost⟩

end Witness

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
