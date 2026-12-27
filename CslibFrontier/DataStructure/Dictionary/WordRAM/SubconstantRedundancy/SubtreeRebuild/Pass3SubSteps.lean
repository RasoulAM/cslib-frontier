/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeQuery
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Foundations.Data.Nat.RadixUpdate
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Pass-3 Subtree Materialization: Program, Realization, and Branch Step Rule

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5, with leaf spillover and minimap encoding from Section 5.2
and single-copy inner SWAR storage from Section 5.6). Defines the `TreeMemRep`-free,
parameter-free (`¬ReadsWidth`) subtree materialization kernel `pass3SubGenProg` (`52` words) under
`U ≤ 2 ^ w` and strict `V < 2 ^ w`, proves its `RealizesBounded .exact` (`work = 0`) certificate,
and discharges its per-branch `coreView` framing and execution into the four-branch induction rule
`pass3Sub_of_rules` (instantiated with `pass3SubFp`, static-table and potential preservation, the
full `InnerTableRep` and `SplitLeafRep` postcondition, and a closed witness in `Pass3Sub.lean`).

For each packed item `i < len` in `canonicalItemBuf h w base`, `pass3SubGenProg` decodes
`lc = slotCodeLevel qB f1` and `sc = slotCodeSlot qB f1` (`qB = P.idBits ℓ₀ / 4`) and branches
`lc = 1` (root), `lc < depth` (inner), `lc = depth` (leaf), else skip (external sentinel
`lc = depth + 1`). When `opMode = 0` or `lv = valLowBitsOf h = 0`, low value bits are taken as
`0` without reading `valStore`. Every `opMode ≠ 0` (including `1`, `2`, `3`, and any `opMode ≥ 4`)
reads the relocated low `lv` bits from the target slot and recombines them with `f5 = val >>> lv`
(handling `lv = 0`, `0 < lv < w`, and `lv = w` without shifting by `w`).

## Main definitions

* `SubtreeRebuild.P3RootItemArgs`, `SubtreeRebuild.encP3RootItemArgs`,
  `SubtreeRebuild.pass3WriteRootItemProg`, `SubtreeRebuild.Pass3WriteRootItemPre`,
  `SubtreeRebuild.P3InnerItemArgs`, `SubtreeRebuild.encP3InnerItemArgs`,
  `SubtreeRebuild.pass3WriteInnerItemProg`, `SubtreeRebuild.Pass3WriteInnerItemPre`: `21`-word
  level-1 root and `17`-word inner-node single-slot writeback records, encodings, non-exposed
  programs, and safety domains.
* `SubtreeRebuild.Pass3SubArgs`, `SubtreeRebuild.encPass3SubArgs`,
  `SubtreeRebuild.pass3SubRootFp`, `SubtreeRebuild.pass3SubNodeFp`,
  `SubtreeRebuild.pass3SubGenProg`, `SubtreeRebuild.Pass3SubPre`: `52`-word argument record,
  encoding, single-root and single-node `CoreRegion` write footprints, non-exposed program, and
  safety domain.
* `SubtreeRebuild.Pass3SubCtx`: bundled canonical precondition for `pass3SubGenProg`.
* `SubtreeRebuild.pass3SubPackQV`, `SubtreeRebuild.Pass3SubRootEffect`,
  `SubtreeRebuild.Pass3SubInnerEffect`, `SubtreeRebuild.Pass3SubLeafEffect`,
  `SubtreeRebuild.Pass3SubStepRules`: packed leaf `(quot, val)` index, per-branch post-state
  predicates, and four-branch invariant-step bundle for `pass3Sub_of_rules`.

## Main results

* `SubtreeRebuild.realizesBounded_pass3WriteRootItem`,
  `SubtreeRebuild.realizesBounded_pass3WriteInnerItem`, `SubtreeRebuild.pass3WriteRootItem_spec`,
  `SubtreeRebuild.pass3WriteInnerItem_spec`: `RealizesBounded .exact` (`work = 0`) and
  `Memory.FramedTriple` specifications (`cost ≤ 22` and `cost ≤ 64`, supporting `V ≤ 2 ^ w`) for
  single-slot root and inner writeback.
* `SubtreeRebuild.realizesBounded_pass3Sub`: `RealizesBounded .exact` (`work = 0`) certificate for
  `pass3SubGenProg`.
* `SubtreeRebuild.pass3Sub_mm_in_tabs`, `SubtreeRebuild.pass3Sub_read_fits`,
  `SubtreeRebuild.pass3Sub_node_spans_eq`, `SubtreeRebuild.pass3Sub_rootKQ_in_span`: canonical
  minimap lookup-table placement before `descBaseOffOf`, well-formed `coreView` slice preservation
  for `readBitsAt`, global-offset alignment for non-root `.payload` and leaf `.spillHdr` spans, and
  root key/quotient slot containment in `rootSpanWith`.
* `SubtreeRebuild.pass3Sub_of_rules`: paired `Pass3SubPre` and `Memory.FramedTriple`
  (`cost ≤ 48 + 76 * len`) four-branch loop-induction rule for `pass3SubGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Low-Bit Value Recombination and Branch Subroutines -/

private structure CombineValArgs where
  (w lv rawLow highV : ℕ)
  deriving DecidableEq
private word_enc_structure encCombineValArgs : CombineValArgs where
  w : wordWords, lv : wordWords, rawLow : wordWords, highV : wordWords
private instance : WordEncoding CombineValArgs := ⟨4, encCombineValArgs⟩

private def combineValProg (a : CombineValArgs) : Memory.Prog ℕ :=
  if a.lv = 0 then pure a.highV else if a.lv = a.w then pure a.rawLow
  else pure ((a.rawLow &&& ((1 <<< a.lv) - 1)) + (a.highV <<< a.lv))

private def CombineValPre (w : ℕ) (a : CombineValArgs) (_ : Memory.State) : Prop :=
  a.w = w ∧ a.lv ≤ w ∧
  (0 < a.lv → a.lv < w → Fits w (a.rawLow % 2 ^ a.lv + a.highV * 2 ^ a.lv))

private theorem realizesBounded_combineVal :
    RealizesBounded .exact combineValProg encode encode CombineValPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw_eq, hle, hmid⟩ := h
    have hpos : 0 < d.lv := by omega
    have hlt : d.lv < w := by omega
    have _ := hmid hpos hlt
    have _ : 2 ^ d.lv < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hlt
    have _ : 1 ≤ 2 ^ d.lv := Nat.one_le_two_pow
    rw [Nat.one_shiftLeft]
    try rw [Nat.and_two_pow_sub_one_eq_mod]
    try rw [Nat.shiftLeft_eq]
    wram_omega

private theorem combineVal_spec {w lv rawLow highV val : ℕ} (s : Memory.State)
    (hlv : lv ≤ w) (hraw_lt : rawLow < 2 ^ w) (hval_lt : val < 2 ^ w)
    (hlo : rawLow % 2 ^ lv = val % 2 ^ lv) (hhi : highV = val >>> lv) :
    CombineValPre w ⟨w, lv, rawLow, highV⟩ s ∧
    Memory.FramedTriple w s (combineValProg ⟨w, lv, rawLow, highV⟩) 0 ∅
      fun r t => r = val ∧ t = s := by
  have hrec : rawLow % 2 ^ lv + highV * 2 ^ lv = val := by
    rw [hlo, hhi, Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  refine ⟨⟨rfl, hlv, fun _ _ => lt_of_eq_of_lt hrec hval_lt⟩, ?_⟩
  dsimp only [combineValProg]
  by_cases h0 : lv = 0
  · rw [ite_eq_left h0]
    exact Memory.FramedTriple.pure ⟨by rw [hhi, h0, Nat.shiftRight_zero], rfl⟩
  · by_cases hw : lv = w
    · rw [ite_eq_right h0, ite_eq_left hw]
      subst hw
      rw [Nat.mod_eq_of_lt hraw_lt, Nat.mod_eq_of_lt hval_lt] at hlo
      exact Memory.FramedTriple.pure ⟨hlo, rfl⟩
    · rw [ite_eq_right h0, ite_eq_right hw, Nat.one_shiftLeft,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, hrec]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private def readLowBitsProg : BitAccess × ℕ → Memory.Prog ℕ
  | (a, opMode) =>
    if opMode = 0 then pure 0 else if a.width = 0 then pure 0 else readBitsAtGenProg a

private def ReadLowBitsPre (w : ℕ) : BitAccess × ℕ → Memory.State → Prop
  | (a, opMode), s => opMode ≠ 0 → a.width ≠ 0 → BitAccessPre w a s

private theorem realizesBounded_readLowBits :
    RealizesBounded .exact readLowBitsProg encode encode ReadLowBitsPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  rcases d with ⟨a, opMode⟩
  exact h (by omega) (by omega)

private def readCombineBitsProg : BitAccess × (ℕ × ℕ) → Memory.Prog ℕ
  | (a, (opMode, highV)) => do
    let rawLow ← readLowBitsProg (a, opMode)
    combineValProg ⟨a.wordBits, a.width, rawLow, highV⟩

private def ReadCombineBitsPre (w : ℕ) : BitAccess × (ℕ × ℕ) → Memory.State → Prop
  | (a, (opMode, highV)), s =>
    ReadLowBitsPre w (a, opMode) s ∧
    CombineValPre w ⟨a.wordBits, a.width,
      (Memory.spec 0).clientResult s (readLowBitsProg (a, opMode)), highV⟩
      ((Memory.spec 0).clientState s (readLowBitsProg (a, opMode)))

private theorem realizesBounded_readCombineBits :
    RealizesBounded .exact readCombineBitsProg encode encode ReadCombineBitsPre (fun _ _ => 0) := by
  realize [realizesBounded_readLowBits, realizesBounded_combineVal]
  all_goals
    rcases d with ⟨a, opMode, highV⟩
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2

private theorem readCombineBits_spec {w totalBits sb off lv opMode highV val : ℕ}
    {s : Memory.State} (hw : 0 < w) (hlv : lv ≤ w) (hpos : off < totalBits)
    (hfr : sb + packedWords totalBits 1 w ≤ s.frontier) (hval_lt : val < 2 ^ w)
    (hhi : highV = val >>> lv) (hz : opMode = 0 → val % 2 ^ lv = 0)
    (hlo : opMode ≠ 0 → readBitsAt sb off lv w s.mem = val % 2 ^ lv) :
    let a : BitAccess := ⟨sb, off, lv, w⟩
    ReadCombineBitsPre w (a, (opMode, highV)) s ∧
    Memory.FramedTriple w s (readCombineBitsProg (a, (opMode, highV))) 2 ∅
      fun r t => r = val ∧ t = s := by
  intro a
  have hrl : Memory.FramedTriple w s (readLowBitsProg (a, opMode)) 2 ∅
      fun r t => r < 2 ^ w ∧ r % 2 ^ lv = val % 2 ^ lv ∧ t = s := by
    dsimp only [readLowBitsProg, a]
    by_cases hop : opMode = 0
    · rw [ite_eq_left hop]
      exact Memory.FramedTriple.pure ⟨Nat.two_pow_pos w, (Nat.zero_mod _).trans (hz hop).symm, rfl⟩
    · rw [ite_eq_right hop]
      by_cases h0 : lv = 0
      · rw [ite_eq_left h0]
        refine Memory.FramedTriple.pure ⟨Nat.two_pow_pos w, ?_, rfl⟩
        rw [h0, pow_zero, Nat.mod_one, Nat.mod_one]
      · rw [ite_eq_right h0]
        refine (readBitsAtGenProg_framedTriple (a := a) rfl hw hpos hfr).mono le_rfl
          fun _ _ ⟨hr, ht⟩ => ?_
        rw [hr, ht]
        have hlt := readBitsAt_lt sb off lv w s.mem
        exact ⟨hlt.trans_le (Nat.pow_le_pow_right Nat.two_pos hlv),
          (Nat.mod_eq_of_lt hlt).trans (hlo hop), rfl⟩
  obtain ⟨rl, s₁, hres, hst, hft, _, hrl_lt, hrl_mod, hs₁⟩ := hrl.exists_eq
  obtain ⟨hcp, hcft⟩ := combineVal_spec s hlv hrl_lt hval_lt hrl_mod hhi
  refine ⟨⟨fun _ _ => ⟨totalBits, rfl, hw, hlv, hpos, hfr⟩, ?_⟩, ?_⟩
  · rw [hres, hst, hs₁]
    exact hcp
  · dsimp only [readCombineBitsProg]
    refine hft.call_eq (c₂ := 0) subset_rfl ?_
    rw [hs₁]
    exact hcft

private structure P3RootLowArgs where
  pe : RootPoolEnv
  (u1 sc lv opMode : ℕ)
  deriving DecidableEq
private word_enc_structure encP3RootLowArgs : P3RootLowArgs where
  pe : encRootPoolEnv, u1 : wordWords, sc : wordWords, lv : wordWords, opMode : wordWords
private instance : WordEncoding P3RootLowArgs := ⟨14, encP3RootLowArgs⟩

private def readRootLowProg (a : P3RootLowArgs) : Memory.Prog ℕ :=
  if a.opMode = 0 then pure 0 else if a.lv = 0 then pure 0
  else poolReadValGenProg (a.pe, (a.u1, a.sc))

private def ReadRootLowPre (w : ℕ) (a : P3RootLowArgs) (s : Memory.State) : Prop :=
  a.opMode ≠ 0 → a.lv ≠ 0 → PoolPointPre w (a.pe, (a.u1, a.sc)) s

private theorem realizesBounded_readRootLow :
    RealizesBounded .exact readRootLowProg encode encode ReadRootLowPre (fun _ _ => 0) := by
  realize [realizesBounded_poolReadValGen]
  exact h (by omega) (by omega)

/-- `21`-word argument record for `pass3WriteRootItemProg`. -/
structure P3RootItemArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Target level-1 root index. -/
  u1 : ℕ
  /-- Target dense slot index inside root `u1`. -/
  sc : ℕ
  /-- Level-1 compressed key ID. -/
  k : ℕ
  /-- Level-1 quotient. -/
  q : ℕ
  /-- High value bits `val >>> lv`. -/
  highV : ℕ
  /-- Number of relocated low value bits (`valLowBitsOf h`). -/
  lv : ℕ
  /-- Operation mode (`0` uses zero low bits; every `opMode ≠ 0` reads the target pool slot). -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `21`-word register encoding of `P3RootItemArgs`. -/
word_enc_structure encP3RootItemArgs : P3RootItemArgs where
  fe : encRootForestEnv, u1 : wordWords, sc : wordWords, k : wordWords,
  q : wordWords, highV : wordWords, lv : wordWords, opMode : wordWords

instance : WordEncoding P3RootItemArgs := ⟨21, encP3RootItemArgs⟩

/-- Non-exposed single-slot level-1 root value-recombination and writeback program
(`cost ≤ 22`). -/
def pass3WriteRootItemProg (a : P3RootItemArgs) : Memory.Prog Unit := do
  let pe ← mkRootPoolEnvGenProg a.fe
  let rawLow ← readRootLowProg ⟨pe, a.u1, a.sc, a.lv, a.opMode⟩
  let v ← combineValProg ⟨a.fe.w, a.lv, rawLow, a.highV⟩
  writeRootKeyQuotGenProg (a.fe, ⟨a.u1, a.sc, a.k, a.q⟩)
  poolWriteValGenProg (pe, (a.u1, (a.sc, v)))

/-- Safety domain for `pass3WriteRootItemProg`, discharged by `pass3WriteRootItem_spec`. -/
def Pass3WriteRootItemPre (w : ℕ) (a : P3RootItemArgs) (s : Memory.State) : Prop :=
  let pe := rootPoolEnv a.fe
  let rp := readRootLowProg ⟨pe, a.u1, a.sc, a.lv, a.opMode⟩
  let rl := (Memory.spec 0).clientResult s rp
  let s₁ := (Memory.spec 0).clientState s rp
  let cp := combineValProg ⟨a.fe.w, a.lv, rl, a.highV⟩
  let v := (Memory.spec 0).clientResult s₁ cp
  let s₂ := (Memory.spec 0).clientState s₁ cp
  let s₃ := (Memory.spec 0).clientState s₂
    (writeRootKeyQuotGenProg (a.fe, ⟨a.u1, a.sc, a.k, a.q⟩))
  MkRootPoolEnvPre w a.fe s ∧ ReadRootLowPre w ⟨pe, a.u1, a.sc, a.lv, a.opMode⟩ s ∧
  CombineValPre w ⟨a.fe.w, a.lv, rl, a.highV⟩ s₁ ∧
  WriteRootKeyQuotPre w (a.fe, ⟨a.u1, a.sc, a.k, a.q⟩) s₂ ∧
  PoolWriteValPre w (pe, (a.u1, (a.sc, v))) s₃

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3WriteRootItemProg`. -/
theorem realizesBounded_pass3WriteRootItem :
    RealizesBounded .exact pass3WriteRootItemProg encode encode
      Pass3WriteRootItemPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_readRootLow,
    realizesBounded_combineVal, realizesBounded_writeRootKeyQuotGen,
    realizesBounded_poolWriteValGen]
  all_goals
    obtain ⟨hmk, hrl, hcv, hwk, hpw⟩ := h
    try simp only [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg]
    first | exact hmk | exact hrl | exact hcv | exact hwk | exact hpw

/-- `17`-word argument record for `pass3WriteInnerItemProg`. -/
structure P3InnerItemArgs where
  /-- Inner-node `LevelDesc` and payload view (`6` words). -/
  ip : InnerEnvParams
  /-- Level-3 DFS subtree region parameters (`3` words). -/
  s3 : Sub3Params
  /-- Target inner level (`2 ≤ lvl < depth`). -/
  lvl : ℕ
  /-- Target node index at level `lvl`. -/
  node : ℕ
  /-- Target slot index inside the inner table. -/
  sc : ℕ
  /-- Compressed key ID at level `lvl`. -/
  k : ℕ
  /-- Quotient at level `lvl`. -/
  q : ℕ
  /-- High value bits `val >>> lv`. -/
  highV : ℕ
  /-- Number of relocated low value bits (`valLowBitsOf h`). -/
  lv : ℕ
  /-- Operation mode (`0` uses zero low bits; every `opMode ≠ 0` reads the target slot). -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `P3InnerItemArgs`. -/
word_enc_structure encP3InnerItemArgs : P3InnerItemArgs where
  ip : encInnerEnvParams, s3 : encSub3Params, lvl : wordWords, node : wordWords,
  sc : wordWords, k : wordWords, q : wordWords, highV : wordWords,
  lv : wordWords, opMode : wordWords

instance : WordEncoding P3InnerItemArgs := ⟨17, encP3InnerItemArgs⟩

/-- Non-exposed single-slot inner-node value-recombination and writeback program (`cost ≤ 64`). -/
def pass3WriteInnerItemProg (a : P3InnerItemArgs) : Memory.Prog Unit := do
  let ie ← buildNodeInnerEnvGenProg (((a.ip, a.s3), a.lvl), a.node)
  let vOff := ie.payloadBitOff + a.sc * (ie.quotBits + ie.valBits) + ie.quotBits
  let v ← readCombineBitsProg (⟨ie.streamBase, vOff, a.lv, ie.w⟩, (a.opMode, a.highV))
  innerWriteSlotGenProg (ie, ⟨a.sc, a.k, a.q, v⟩)

/-- Safety domain for `pass3WriteInnerItemProg`, discharged by `pass3WriteInnerItem_spec`. -/
def Pass3WriteInnerItemPre (w : ℕ) (a : P3InnerItemArgs) (s : Memory.State) : Prop :=
  let bp := buildNodeInnerEnvGenProg (((a.ip, a.s3), a.lvl), a.node)
  let ie := (Memory.spec 0).clientResult s bp
  let s₁ := (Memory.spec 0).clientState s bp
  let vOff := ie.payloadBitOff + a.sc * (ie.quotBits + ie.valBits) + ie.quotBits
  let rca : BitAccess × (ℕ × ℕ) := (⟨ie.streamBase, vOff, a.lv, ie.w⟩, (a.opMode, a.highV))
  BuildNodeInnerEnvPre w (((a.ip, a.s3), a.lvl), a.node) s ∧
  Fits w (ie.quotBits + ie.valBits) ∧ Fits w vOff ∧ ReadCombineBitsPre w rca s₁ ∧
  InnerWriteSlotPre w (ie, ⟨a.sc, a.k, a.q, (Memory.spec 0).clientResult s₁
    (readCombineBitsProg rca)⟩) ((Memory.spec 0).clientState s₁ (readCombineBitsProg rca))

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3WriteInnerItemProg`. -/
theorem realizesBounded_pass3WriteInnerItem :
    RealizesBounded .exact pass3WriteInnerItemProg encode encode
      Pass3WriteInnerItemPre (fun _ _ => 0) := by
  realize [realizesBounded_buildNodeInnerEnvGen, realizesBounded_readCombineBits,
    realizesBounded_innerWriteSlotGen]
  all_goals
    obtain ⟨hbd, _, _, hrc, hwr⟩ := h
    first | exact hbd | exact hrc | exact hwr | wram_omega

private def pass3LeafKPowProg : LeafStageEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (ls, (node, k)) => do
    let subOff ← leafSubBitOffGenProg (ls, node)
    let subIdx ← readBitsAtGenProg ⟨ls.mm.streamBase, subOff, ls.subBits, ls.mm.w⟩
    let entry ← readBitsAtGenProg ⟨ls.mm.streamBase,
      ls.mm.subTabOff + (subIdx * ls.mm.uLeaf + k) * ls.mm.subEntryBits,
      ls.mm.subEntryBits, ls.mm.w⟩
    let rRank ← pure ((entry - 1) % ls.mm.nLeaf)
    readBitsAtGenProg ⟨ls.mm.streamBase,
      ls.mm.mmTabBitOff + rRank * ls.mm.hdrBits, ls.mm.hdrBits, ls.mm.w⟩

private def Pass3LeafKPowPre (w : ℕ) : LeafStageEnv × (ℕ × ℕ) → Memory.State → Prop
  | (ls, (node, k)), s =>
    let subOff := leafSubBitOff ls node
    let subIdx := readBitsAt ls.mm.streamBase subOff ls.subBits ls.mm.w s.mem
    let eOff := ls.mm.subTabOff + (subIdx * ls.mm.uLeaf + k) * ls.mm.subEntryBits
    let entry := readBitsAt ls.mm.streamBase eOff ls.mm.subEntryBits ls.mm.w s.mem
    let rRank := (entry - 1) % ls.mm.nLeaf
    let pOff := ls.mm.mmTabBitOff + rRank * ls.mm.hdrBits
    LeafSubBitOffPre w (ls, node) s ∧
    BitAccessPre w ⟨ls.mm.streamBase, subOff, ls.subBits, ls.mm.w⟩ s ∧
    Fits w (subIdx * ls.mm.uLeaf + k) ∧ Fits w eOff ∧
    BitAccessPre w ⟨ls.mm.streamBase, eOff, ls.mm.subEntryBits, ls.mm.w⟩ s ∧
    Fits w 1 ∧ 1 ≤ entry ∧ 1 ≤ ls.mm.nLeaf ∧ Fits w pOff ∧
    BitAccessPre w ⟨ls.mm.streamBase, pOff, ls.mm.hdrBits, ls.mm.w⟩ s

private theorem realizesBounded_pass3LeafKPow :
    RealizesBounded .exact pass3LeafKPowProg encode encode Pass3LeafKPowPre (fun _ _ => 0) := by
  realize [realizesBounded_leafSubBitOffGen, realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨ls, node, k⟩
    obtain ⟨hso, hr1, _, _, hr2, _, _, _, _, hr3⟩ := h
    simp only [leafSubBitOffGenProg_eq_pure, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg] at *
    first | exact hso | exact hr1 | exact hr2 | exact hr3 | omega

private def pass3CommitLeafSlotProg :
    (BitAccess × BitAccess) × (LeafSpillWord × ℕ) → Memory.Prog Unit
  | ((sa, ha), (out, kPowR)) => do
    let curAcc ← readBitsAtGenProg ha
    writeLeafSlotGenProg (sa, (out.mLo, out.mHi))
    writeBitsAtGenProg (ha, curAcc + out.spill * kPowR)

private def Pass3CommitLeafSlotPre (w : ℕ) :
    (BitAccess × BitAccess) × (LeafSpillWord × ℕ) → Memory.State → Prop
  | ((sa, ha), (out, kPowR)), s =>
    let curAcc := (Memory.spec 0).clientResult s (readBitsAtGenProg ha)
    let s₁ := (Memory.spec 0).clientState s (readBitsAtGenProg ha)
    let s₂ := (Memory.spec 0).clientState s₁ (writeLeafSlotGenProg (sa, (out.mLo, out.mHi)))
    BitAccessPre w ha s ∧ LeafSlotPre w sa s₁ ∧
    Fits w (curAcc + out.spill * kPowR) ∧ BitAccessPre w ha s₂

private theorem realizesBounded_pass3CommitLeafSlot :
    RealizesBounded .exact pass3CommitLeafSlotProg encode encode
      Pass3CommitLeafSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeLeafSlotGen,
    realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨sa, ha⟩, out, kPowR⟩
    obtain ⟨hrh, hws, _, hwh⟩ := h
    first | exact hrh | exact hws | exact hwh | wram_omega

private structure P3LeafItemArgs where
  ls : LeafStageEnv
  sp : LeafSpillParams
  (node sc k q highV lv opMode : ℕ)
  deriving DecidableEq
private word_enc_structure encP3LeafItemArgs : P3LeafItemArgs where
  ls : encLeafStageEnv, sp : encLeafSpillParams, node : wordWords, sc : wordWords,
  k : wordWords, q : wordWords, highV : wordWords, lv : wordWords, opMode : wordWords
private instance : WordEncoding P3LeafItemArgs := ⟨34, encP3LeafItemArgs⟩

private def pass3WriteLeafItemProg (a : P3LeafItemArgs) : Memory.Prog Unit := do
  let kPowR ← pass3LeafKPowProg (a.ls, (a.node, a.k))
  let slotOff := a.ls.leafSlotsBaseOff + (a.node * a.ls.mm.nLeaf + a.sc) * a.sp.memBits
  let v ← readCombineBitsProg (⟨a.ls.mm.streamBase, slotOff, a.lv, a.ls.mm.w⟩,
    (a.opMode, a.highV))
  let out ← packLeafSpilloverGenProg (a.sp, (a.q, v))
  let hdrOff := a.ls.leafSpillHdrBaseOff + a.node * a.ls.leafSpillHdrBits
  pass3CommitLeafSlotProg
    ((⟨a.ls.mm.streamBase, slotOff, a.sp.memBits, a.ls.mm.w⟩,
      ⟨a.ls.mm.streamBase, hdrOff, a.ls.leafSpillHdrBits, a.ls.mm.w⟩), (out, kPowR))

private def Pass3WriteLeafItemPre (w : ℕ) (a : P3LeafItemArgs) (s : Memory.State) : Prop :=
  let kp := pass3LeafKPowProg (a.ls, (a.node, a.k))
  let kPowR := (Memory.spec 0).clientResult s kp
  let s₁ := (Memory.spec 0).clientState s kp
  let slotOff := a.ls.leafSlotsBaseOff + (a.node * a.ls.mm.nLeaf + a.sc) * a.sp.memBits
  let rca : BitAccess × (ℕ × ℕ) :=
    (⟨a.ls.mm.streamBase, slotOff, a.lv, a.ls.mm.w⟩, (a.opMode, a.highV))
  let v := (Memory.spec 0).clientResult s₁ (readCombineBitsProg rca)
  let s₂ := (Memory.spec 0).clientState s₁ (readCombineBitsProg rca)
  let pp := packLeafSpilloverGenProg (a.sp, (a.q, v))
  let out := (Memory.spec 0).clientResult s₂ pp
  let s₃ := (Memory.spec 0).clientState s₂ pp
  let hdrOff := a.ls.leafSpillHdrBaseOff + a.node * a.ls.leafSpillHdrBits
  Pass3LeafKPowPre w (a.ls, (a.node, a.k)) s ∧
  Fits w (a.node * a.ls.mm.nLeaf + a.sc) ∧ Fits w slotOff ∧ Fits w hdrOff ∧
  ReadCombineBitsPre w rca s₁ ∧ PackLeafSpilloverPre w (a.sp, (a.q, v)) s₂ ∧
  Pass3CommitLeafSlotPre w
    ((⟨a.ls.mm.streamBase, slotOff, a.sp.memBits, a.ls.mm.w⟩,
      ⟨a.ls.mm.streamBase, hdrOff, a.ls.leafSpillHdrBits, a.ls.mm.w⟩), (out, kPowR)) s₃

private theorem realizesBounded_pass3WriteLeafItem :
    RealizesBounded .exact pass3WriteLeafItemProg encode encode
      Pass3WriteLeafItemPre (fun _ _ => 0) := by
  realize [realizesBounded_pass3LeafKPow, realizesBounded_readCombineBits,
    realizesBounded_packLeafSpilloverGen, realizesBounded_pass3CommitLeafSlot]
  all_goals
    obtain ⟨hkp, _, _, _, hrc, hpk, hcm⟩ := h
    first | exact hkp | exact hrc | exact hpk | exact hcm | wram_omega

attribute [irreducible] pass3WriteRootItemProg pass3WriteInnerItemProg pass3WriteLeafItemProg

/-! ## Section 2: Top-Level `pass3SubGenProg`, Footprint, and Realization -/

/-- `52`-word argument record for `pass3SubGenProg`. -/
structure Pass3SubArgs where
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Non-root node environment (`33` words; `sp.valBound = V` requires `V < 2 ^ w`). -/
  ns : NodeSubEnv
  /-- Starting bit offset of the packed subtree-item buffer. -/
  itemsBitOff : ℕ
  /-- Root level `ℓ₀` of the rebuilt subtree (`1 ≤ ℓ₀ ≤ depth`). -/
  lvl0 : ℕ
  /-- Target level-1 root index `u₁` (written for all `lc = 1` items, ignoring `f3`). -/
  rootU1 : ℕ
  /-- Number of packed items (`len ≤ workMaxSubtreeItems P`). -/
  len : ℕ
  /-- Operation mode: `0` takes low value bits as `0`; every `opMode ≠ 0` (including `1`, `2`, `3`,
  and any `opMode ≥ 4`) reads relocated low bits from the target slot. -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `52`-word register encoding of `Pass3SubArgs`. -/
word_enc_structure encPass3SubArgs : Pass3SubArgs where
  fe : encRootForestEnv, ns : encNodeSubEnv, itemsBitOff : wordWords, lvl0 : wordWords,
  rootU1 : wordWords, len : wordWords, opMode : wordWords

instance : WordEncoding Pass3SubArgs := ⟨52, encPass3SubArgs⟩

/-- Single-root `CoreRegion` write footprint of a level-1 Pass-3 write: root `u₁`'s `.keys` and
`.quots` slots plus `rootPoolValSpan h`. -/
@[expose] def pass3SubRootFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    ((rootSpanWith h .seeds u₁ .keys).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ .keys).bits) ∨
    ((rootSpanWith h .seeds u₁ .quots).port = rg ∧ i ∈ (rootSpanWith h .seeds u₁ .quots).bits) ∨
    ((rootPoolValSpan h).port = rg ∧ i ∈ (rootPoolValSpan h).bits), ∅⟩

/-- Single-node `CoreRegion` write footprint of a non-root Pass-3 write at `(j, u)`: `.payload`
plus `.nodeMeta` (when `j < depth`) or `.spillHdr` (when `j = depth`). -/
@[expose] def pass3SubNodeFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (j u : ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i =>
    ∃ f : NodeSlot,
      (f = .payload ∨ (j < (canonicalSchedule h).depth ∧ f = .nodeMeta) ∨
        (j = (canonicalSchedule h).depth ∧ f = .spillHdr)) ∧
      (nodeSpanWith h .seeds j u f).port = rg ∧ i ∈ (nodeSpanWith h .seeds j u f).bits, ∅⟩

private structure P3SubLoopEnv where
  a : Pass3SubArgs
  (qB lv : ℕ)
  deriving DecidableEq
private word_enc_structure encP3SubLoopEnv : P3SubLoopEnv where
  a : encPass3SubArgs, qB : wordWords, lv : wordWords
private instance : WordEncoding P3SubLoopEnv := ⟨54, encP3SubLoopEnv⟩

private def pass3SubStepProg : P3SubLoopEnv × ℕ → Memory.Prog Unit
  | (e, i) => do
    let fb := e.a.ns.ip.descFieldBits
    let it ← readItemTupleGenProg
      (⟨e.a.ns.ip.w, e.a.ns.ip.streamBase, e.a.itemsBitOff, fb, 6 * fb + 1⟩, i)
    let lc ← pure (it.f1 >>> (2 * e.qB))
    let sc ← pure (it.f1 &&& ((1 <<< e.qB) - 1))
    if lc = 1 then
      pass3WriteRootItemProg ⟨e.a.fe, e.a.rootU1, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩
    else if lc < e.a.ns.ls.depth then
      pass3WriteInnerItemProg
        ⟨e.a.ns.ip, sub3ParamsOfSub e.a.ns, lc, it.f3, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩
    else if lc = e.a.ns.ls.depth then
      pass3WriteLeafItemProg
        ⟨e.a.ns.ls, e.a.ns.sp, it.f3, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩
    else pure ()

private def Pass3SubStepPre (w : ℕ) : P3SubLoopEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    let fb := e.a.ns.ip.descFieldBits
    let buf : ItemBufEnv := ⟨e.a.ns.ip.w, e.a.ns.ip.streamBase, e.a.itemsBitOff, fb, 6 * fb + 1⟩
    let it := (Memory.spec 0).clientResult s (readItemTupleGenProg (buf, i))
    let s₁ := (Memory.spec 0).clientState s (readItemTupleGenProg (buf, i))
    let lc := it.f1 >>> (2 * e.qB)
    let sc := it.f1 &&& ((1 <<< e.qB) - 1)
    Fits w 6 ∧ Fits w (6 * fb + 1) ∧ 2 * e.qB < w ∧ ReadItemTuplePre w (buf, i) s ∧
    (lc = 1 → Pass3WriteRootItemPre w
      ⟨e.a.fe, e.a.rootU1, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩ s₁) ∧
    (lc ≠ 1 → lc < e.a.ns.ls.depth → Pass3WriteInnerItemPre w
      ⟨e.a.ns.ip, sub3ParamsOfSub e.a.ns, lc, it.f3, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩
        s₁) ∧
    (lc ≠ 1 → lc = e.a.ns.ls.depth → Pass3WriteLeafItemPre w
      ⟨e.a.ns.ls, e.a.ns.sp, it.f3, sc, it.f0, it.f2, it.f5, e.lv, e.a.opMode⟩ s₁)

private theorem realizesBounded_pass3SubStep :
    RealizesBounded .exact pass3SubStepProg encode encode Pass3SubStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readItemTupleGen, realizesBounded_pass3WriteRootItem,
    realizesBounded_pass3WriteInnerItem, realizesBounded_pass3WriteLeafItem]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨_, _, hqb, hrd, hrt, hin, hlf⟩ := h
    have _ : w < 2 ^ w := Nat.lt_two_pow_self
    have _ : 2 ^ e.qB < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have _ : 1 ≤ 2 ^ e.qB := Nat.one_le_two_pow
    first
    | exact hrd | exact hrt (by omega) | exact hin (by omega) (by omega)
    | exact hlf (by omega) (by omega)
    | (try rw [Nat.one_shiftLeft]
       wram_omega)

/-- Non-exposed parameter-free (`¬ReadsWidth`) Pass-3 subtree materialization program
(`cost ≤ 48 + 76 * a.len`). Treats `a.opMode = 0` as zero-low-bit initialization and every
`a.opMode ≠ 0` (including `a.opMode ≥ 4`) as reading relocated low bits from target slots. -/
def pass3SubGenProg (a : Pass3SubArgs) : Memory.Prog Unit := do
  let d0 ← readDescCbbCapProg
    ⟨a.ns.ip.streamBase, a.ns.ip.descBaseOff, a.ns.ip.descFieldBits, a.ns.ip.w, a.lvl0⟩
  let qB ← pure (d0.idBits >>> 2)
  if a.fe.valBits < a.ns.sp.memBits then
    forRangeProg pass3SubStepProg ⟨a, qB, a.fe.valBits⟩ a.len
  else
    forRangeProg pass3SubStepProg ⟨a, qB, a.ns.sp.memBits⟩ a.len

/-- Safety domain for `pass3SubGenProg`, discharged by `pass3Sub_of_rules` and `pass3Sub_spec`. -/
def Pass3SubPre (w : ℕ) (a : Pass3SubArgs) (s : Memory.State) : Prop :=
  let loc : LevelDescLoc :=
    ⟨a.ns.ip.streamBase, a.ns.ip.descBaseOff, a.ns.ip.descFieldBits, a.ns.ip.w, a.lvl0⟩
  let qB := ((Memory.spec 0).clientResult s (readDescCbbCapProg loc)).idBits >>> 2
  let s₁ := (Memory.spec 0).clientState s (readDescCbbCapProg loc)
  Fits w 2 ∧ LevelDescAccessPre w loc s ∧
  (a.fe.valBits < a.ns.sp.memBits →
    forRangeSafe pass3SubStepProg Pass3SubStepPre w ⟨a, qB, a.fe.valBits⟩ a.len s₁) ∧
  (¬ a.fe.valBits < a.ns.sp.memBits →
    forRangeSafe pass3SubStepProg Pass3SubStepPre w ⟨a, qB, a.ns.sp.memBits⟩ a.len s₁)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3SubGenProg`. -/
theorem realizesBounded_pass3Sub :
    RealizesBounded .exact pass3SubGenProg encode encode Pass3SubPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeProg realizesBounded_pass3SubStep fun ⟨_, _⟩ _ => by
    dsimp only [pass3SubStepProg]
    rw [memoryCost_bind', memoryCost_readItemTupleGenProg]
    omega
  realize [realizesBounded_readDescCbbCap, hLoop]
  all_goals
    obtain ⟨_, hrd, hlt, hge⟩ := h
    first | exact hrd | exact hlt (by omega) | exact hge (by omega) | wram_omega

/-! ## Section 3: Bundled Precondition and Step-Rule Interface -/

/-- Pack leaf quotient `q < P.quotUniv depth` and value `v : Fin V` into `Fin (Q * P.valBound)`. -/
@[expose] def pass3SubPackQV {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (q : ℕ) (v : Fin V) (hq : q < (canonicalSchedule h).quotUniv (canonicalSchedule h).depth) :
    Fin ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth *
      (canonicalSchedule h).valBound) :=
  ⟨q * (canonicalSchedule h).valBound + v.val,
    Nat.mul_comm q _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hq
      (v.isLt.trans_eq (canonicalSchedule_valBound h).symm)⟩

/-- Post-state effect of one level-1 root-slot write in `pass3SubGenProg`. -/
@[expose] def Pass3SubRootEffect {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ sc k q val : ℕ)
    (cnts : ℕ → ℕ) (vs : ℕ → ℕ → ℕ) (s t : Memory.State) : Prop :=
  let fe := (canonicalTreeLayout h w base).fe
  t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
  ModifiesStore (pass3SubRootFp h u₁) (coreView h w base s.mem) (coreView h w base t.mem) ∧
  RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts
    (Function.update vs u₁ (Function.update (vs u₁) sc val)) t.mem ∧
  readRootKey fe t.mem u₁ sc = k ∧ readRootQuot fe t.mem u₁ sc = q ∧
  (∀ s' < fe.tableCap1, s' ≠ sc →
    readRootKey fe t.mem u₁ s' = readRootKey fe s.mem u₁ s' ∧
    readRootQuot fe t.mem u₁ s' = readRootQuot fe s.mem u₁ s')

/-- Post-state effect of one inner-node slot write in `pass3SubGenProg`. -/
@[expose] def Pass3SubInnerEffect {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base j u sc k q val : ℕ)
    (s t : Memory.State) : Prop :=
  let tl := canonicalTreeLayout h w base
  let ie := nodeInnerTableEnv h w tl.mm.streamBase j u
  t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
  ModifiesStore (pass3SubNodeFp h j u) (coreView h w base s.mem) (coreView h w base t.mem) ∧
  (∀ o wd, forestBitOffOf (canonicalSchedule h) ≤ o → o + wd ≤ payloadBaseOffOf h →
    readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem) ∧
  readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w t.mem =
    wordUpdateAt (ie.idBits + 4) sc (k + 1)
      (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w s.mem) ∧
  readBitsAt ie.streamBase (ie.payloadBitOff + sc * innerSlotBits ie) ie.quotBits w t.mem = q ∧
  readBitsAt ie.streamBase (ie.payloadBitOff + sc * innerSlotBits ie + ie.quotBits)
    ie.valBits w t.mem = val ∧
  (∀ s' < ie.cap, s' ≠ sc → ∀ o wd,
    ie.payloadBitOff + s' * innerSlotBits ie ≤ o →
    o + wd ≤ ie.payloadBitOff + s' * innerSlotBits ie + innerSlotBits ie →
    readBitsAt ie.streamBase o wd w t.mem = readBitsAt ie.streamBase o wd w s.mem)

/-- Post-state effect of one leaf-slot and spillover-header write in `pass3SubGenProg`. -/
@[expose] def Pass3SubLeafEffect {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u sc newVal slotVal : ℕ)
    (s t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let mSp := tl.sp.memBits
  t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
  ModifiesStore (pass3SubNodeFp h P.depth u) (coreView h w base s.mem) (coreView h w base t.mem) ∧
  (∀ o wd, forestBitOffOf P ≤ o → o + wd ≤ payloadBaseOffOf h →
    readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem) ∧
  readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u)
    (leafSpillHdrBitsOf P) w t.mem = newVal ∧
  readLeafSlotVal tl.mm.streamBase (leafSlotsBitOff tl.leafStageEnv mSp u + sc * mSp)
    mSp w t.mem = slotVal ∧
  (∀ s' < leafN P, s' ≠ sc → ∀ o wd,
    leafSlotsBitOff tl.leafStageEnv mSp u + s' * mSp ≤ o →
    o + wd ≤ leafSlotsBitOff tl.leafStageEnv mSp u + s' * mSp + mSp →
    readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem)

/-- Bundled canonical precondition for `pass3SubGenProg`. Level-1 slot and ID injectivity
(`root_inj`) applies across all `lc = 1` items without conditioning on `f3` (every `lc = 1` item
writes to `u₁`). Leaf slot injectivity is omitted because it follows from `leaf_id_inj` and
`DynamicMatching.matching`. Every `opMode ≠ 0` (including `opMode ≥ 4`) requires `item_low`. -/
structure Pass3SubCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len opMode c1 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (valOf : Fin len → Fin V)
    (leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      Finset (Fin (leafU (canonicalSchedule h))))
    (s₀ : Memory.State) : Prop where
  /-- Key universe fits weakly in `2 ^ w`. -/
  univ_le : U ≤ 2 ^ w
  /-- Value universe fits strictly in `2 ^ w` (required by `packLeafSpilloverGenProg`). -/
  val_lt : V < 2 ^ w
  /-- Full canonical layout fits below `s₀.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Initial state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Subtree root level is at least `1`. -/
  lvl0_pos : 1 ≤ ℓ₀
  /-- Subtree root level is at most `depth`. -/
  lvl0_le : ℓ₀ ≤ (canonicalSchedule h).depth
  /-- When `ℓ₀ = 1`, `u₁` is a valid level-1 root index. -/
  root_lt : ℓ₀ = 1 → u₁ < (canonicalTreeLayout h w base).fe.numRoots
  /-- Item count fits within `workMaxSubtreeItems P`. -/
  len_le : len ≤ workMaxSubtreeItems (canonicalSchedule h)
  /-- Canonical `LevelDesc` table holds in `s₀.mem`. -/
  desc_rep : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
    (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem
  /-- Shared leaf minimap lookup tables (`powK` and `subTab`) hold in `s₀.mem`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  /-- Post-Pass-2 raw shared root-pool invariant at widened bound `2 ^ fe.valBits`. -/
  pool_rep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts rawVals s₀.mem
  /-- When `ℓ₀ = 1`, the target active root count `c1` fits inside `cnts u₁`. -/
  c1_le : ℓ₀ = 1 → c1 ≤ cnts u₁
  /-- Every inner node in the subtree starts with empty SWAR metadata. -/
  inner_empty :
    let P := canonicalSchedule h
    ∀ j, 2 ≤ j → j < P.depth → ∀ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v →
      InnerTableMetaRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
        (StorageTableMeta.empty (P.idBits j) (P.tableCap j)) s₀.mem
  /-- Every leaf in the subtree starts with cardinality `leafN P`, zeroed spillover header, and
  `subsetEquiv` index matching `leafSet v`. -/
  leaf_init :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      ∃ hcard : (leafSet v).card = leafN P,
        readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv v.val)
          (leafSpillHdrBitsOf P) w s₀.mem = 0 ∧
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val)
          (leafSubBitsOf P) w s₀.mem =
          (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨leafSet v, hcard⟩).val
  /-- Placement classification of every item's destination slot code `f1`. -/
  item_place :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let lc := slotCodeLevel qB it.f1
      let sc := slotCodeSlot qB it.f1
      (lc = 1 ∧ ℓ₀ = 1 ∧ sc < c1) ∨
      (2 ≤ lc ∧ lc < P.depth ∧ sc < P.tableCap lc ∧
        ∃ hv : it.f3 < P.numNodes lc, P.InSubtree ℓ₀ u₀ lc ⟨it.f3, hv⟩) ∨
      (lc = P.depth ∧
        ∃ (hv : it.f3 < P.numNodes P.depth) (hk : it.f0 < leafU P)
          (hcard : (leafSet ⟨it.f3, hv⟩).card = leafN P)
          (hmem : (⟨it.f0, hk⟩ : Fin (leafU P)) ∈ leafSet ⟨it.f3, hv⟩),
          P.InSubtree ℓ₀ u₀ P.depth ⟨it.f3, hv⟩ ∧
          sc = (DynamicMatching.matching scheme (leafSet ⟨it.f3, hv⟩) hcard.le
            ⟨⟨it.f0, hk⟩, hmem⟩).val) ∨
      lc = P.depth + 1
  /-- ID, quotient, high-value, and `opMode = 0` zero-low-bit bounds for in-subtree items. -/
  item_fields :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let lc := slotCodeLevel qB it.f1
      lc ≤ P.depth →
        it.f0 < 2 ^ P.idBits lc ∧ it.f2 < P.quotUniv lc ∧
        it.f5 = (valOf i).val >>> valLowBitsOf h ∧
        (opMode = 0 → (valOf i).val % 2 ^ valLowBitsOf h = 0)
  /-- Relocated low `valLowBitsOf h` bits in `s₀` for every `opMode ≠ 0` (including
  `opMode ≥ 4`). -/
  item_low :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let qB := P.idBits ℓ₀ / 4
    let lv := valLowBitsOf h
    ∀ i : Fin len, opMode ≠ 0 →
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let lc := slotCodeLevel qB it.f1
      let sc := slotCodeSlot qB it.f1
      (lc = 1 → rawVals u₁ sc % 2 ^ lv = (valOf i).val % 2 ^ lv) ∧
      (2 ≤ lc → lc < P.depth →
        let ie := nodeInnerTableEnv h w tl.mm.streamBase lc it.f3
        readBitsAt tl.mm.streamBase
          (ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits) lv w s₀.mem =
          (valOf i).val % 2 ^ lv) ∧
      (lc = P.depth →
        readBitsAt tl.mm.streamBase
          (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits it.f3 + sc * tl.sp.memBits)
          lv w s₀.mem = (valOf i).val % 2 ^ lv)
  /-- Slot and ID injectivity across all `lc = 1` items, ignoring `f3`. -/
  root_inj :
    let qB := (canonicalSchedule h).idBits ℓ₀ / 4
    ∀ i j : Fin len,
      let ii := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let ij := readItemTuple (canonicalItemBuf h w base) s₀.mem j.val
      slotCodeLevel qB ii.f1 = 1 → slotCodeLevel qB ij.f1 = 1 →
      (slotCodeSlot qB ii.f1 = slotCodeSlot qB ij.f1 ∨ ii.f0 = ij.f0) → i = j
  /-- Slot and ID injectivity within each inner node `(lc, f3)`. -/
  inner_inj :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ i j : Fin len,
      let ii := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let ij := readItemTuple (canonicalItemBuf h w base) s₀.mem j.val
      2 ≤ slotCodeLevel qB ii.f1 → slotCodeLevel qB ii.f1 < P.depth →
      slotCodeLevel qB ii.f1 = slotCodeLevel qB ij.f1 → ii.f3 = ij.f3 →
      (slotCodeSlot qB ii.f1 = slotCodeSlot qB ij.f1 ∨ ii.f0 = ij.f0) → i = j
  /-- ID injectivity within each leaf `f3` (slot injectivity follows from `matching`). -/
  leaf_id_inj :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ i j : Fin len,
      let ii := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      let ij := readItemTuple (canonicalItemBuf h w base) s₀.mem j.val
      slotCodeLevel qB ii.f1 = P.depth → slotCodeLevel qB ij.f1 = P.depth →
      ii.f3 = ij.f3 → ii.f0 = ij.f0 → i = j
  /-- Every element of each subtree leaf's `leafSet v` is covered by an item targeting leaf `v`
  (the converse follows from `item_place`). -/
  leaf_set_eq :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      ∀ x : Fin (leafU P), x ∈ leafSet v →
        ∃ i : Fin len,
          let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
          slotCodeLevel qB it.f1 = P.depth ∧ it.f3 = v.val ∧ it.f0 = x.val
  /-- When `ℓ₀ = 1`, level-1 item slots cover `[0, c1)`. -/
  root_cover :
    let qB := (canonicalSchedule h).idBits ℓ₀ / 4
    ℓ₀ = 1 → ∀ s < c1, ∃ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
      slotCodeLevel qB it.f1 = 1 ∧ slotCodeSlot qB it.f1 = s

/-- Four-branch invariant-step obligations supplied to `pass3Sub_of_rules`. -/
structure Pass3SubStepRules {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len opMode : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (cnts : ℕ → ℕ) (valOf : Fin len → Fin V)
    (leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      Finset (Fin (leafU (canonicalSchedule h))))
    (s₀ : Memory.State) (inv : ℕ → Memory.State → Prop) : Prop where
  /-- Initial invariant at index `0`. -/
  init : inv 0 s₀
  /-- Frontier, well-formedness, and static-table preservation extracted from `inv k s`. -/
  static :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ (k : Fin len) (s : Memory.State), inv k.val s →
      s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap s.mem ∧
      MinimapTablesRep tl.mm (leafX P) scheme s.mem ∧
      readItemTuple (canonicalItemBuf h w base) s.mem k.val =
        readItemTuple (canonicalItemBuf h w base) s₀.mem k.val ∧
      (∀ v : Fin (P.numNodes P.depth),
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val)
          (leafSubBitsOf P) w s.mem =
          readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val)
            (leafSubBitsOf P) w s₀.mem)
  /-- Root-branch obligation (`lc = 1`). -/
  on_root :
    let fe := (canonicalTreeLayout h w base).fe
    let qB := (canonicalSchedule h).idBits ℓ₀ / 4
    ∀ (k : Fin len) (s : Memory.State), inv k.val s →
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
      let sc := slotCodeSlot qB it.f1
      slotCodeLevel qB it.f1 = 1 → ℓ₀ = 1 →
      ∃ vs, RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vs s.mem ∧
        (opMode ≠ 0 → vs u₁ sc % 2 ^ valLowBitsOf h = (valOf k).val % 2 ^ valLowBitsOf h) ∧
        ∀ t, Pass3SubRootEffect h w base u₁ sc it.f0 it.f2 (valOf k).val cnts vs s t →
          inv (k.val + 1) t
  /-- Inner-branch obligation (`2 ≤ lc < depth`). -/
  on_inner :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ (k : Fin len) (s : Memory.State), inv k.val s →
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
      let lc := slotCodeLevel qB it.f1
      let sc := slotCodeSlot qB it.f1
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase lc it.f3
      2 ≤ lc → lc < P.depth → sc < P.tableCap lc → ∀ hv : it.f3 < P.numNodes lc,
        P.InSubtree ℓ₀ u₀ lc ⟨it.f3, hv⟩ →
        (opMode ≠ 0 → readBitsAt ie.streamBase
          (ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits)
          (valLowBitsOf h) w s.mem = (valOf k).val % 2 ^ valLowBitsOf h) ∧
        ∀ t, Pass3SubInnerEffect h w base lc it.f3 sc it.f0 it.f2 (valOf k).val s t →
          inv (k.val + 1) t
  /-- Leaf-branch obligation (`lc = depth`). -/
  on_leaf :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let qB := P.idBits ℓ₀ / 4
    ∀ (k : Fin len) (s : Memory.State), inv k.val s →
      let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
      let sc := slotCodeSlot qB it.f1
      slotCodeLevel qB it.f1 = P.depth →
      ∀ (hv : it.f3 < P.numNodes P.depth) (hk0 : it.f0 < leafU P)
        (hq : it.f2 < P.quotUniv P.depth) (hcard : (leafSet ⟨it.f3, hv⟩).card = leafN P)
        (hmem : (⟨it.f0, hk0⟩ : Fin (leafU P)) ∈ leafSet ⟨it.f3, hv⟩),
        P.InSubtree ℓ₀ u₀ P.depth ⟨it.f3, hv⟩ →
        let r := ((leafSet ⟨it.f3, hv⟩).orderIsoOfFin hcard).symm ⟨⟨it.f0, hk0⟩, hmem⟩
        let enc := Spillover.encode (leafN P) (pass3SubPackQV h it.f2 (valOf k) hq)
        ∃ sv : Fin (leafN P) → Fin (leafSpillRadix P),
          readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv it.f3)
            (leafSpillHdrBitsOf P) w s.mem = (finFunctionFinEquiv sv).val ∧
          (sv r).val = 0 ∧
          (opMode ≠ 0 → readBitsAt tl.mm.streamBase
            (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits it.f3 + sc * tl.sp.memBits)
            (valLowBitsOf h) w s.mem = (valOf k).val % 2 ^ valLowBitsOf h) ∧
          ∀ t, Pass3SubLeafEffect h w base it.f3 sc
            (finFunctionFinEquiv (Function.update sv r enc.1)).val enc.2.val s t →
            inv (k.val + 1) t
  /-- External-sentinel skip obligation (`lc = depth + 1`). -/
  on_skip :
    let P := canonicalSchedule h
    ∀ (k : Fin len) (s : Memory.State), inv k.val s →
      slotCodeLevel (P.idBits ℓ₀ / 4)
        (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 = P.depth + 1 →
      inv (k.val + 1) s

/-! ## Section 4: `coreView` Framing Helpers -/

section Frames

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev p3s_reg (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w base).mm.streamBase
    ((canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w)

/-- The canonical minimap lookup tables (`powK` and `subTab`) lie inside
`[schemeBitOffOf P, descBaseOffOf P)`. -/
theorem pass3Sub_mm_in_tabs (P : TreeSchedule) :
    schemeBitOffOf P ≤ mmTabBitOffOf P ∧
      mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ descBaseOffOf P :=
  let mm := canonicalMinimapEnv P 0 0
  let rl := canonicalMinimapReplaceLayout P
  ⟨Nat.le_add_right _ _,
    (Nat.le_add_right (mmLookupEndOff mm) _).trans <|
    (Nat.le_add_right (mmTransMetaOff mm rl) _).trans <|
    (Nat.le_add_right (mmRelocOff mm rl) _).trans <|
    (Nat.le_add_right (chooseTabOffOf P) _).trans <|
    (Nat.le_add_right (elemTabOffOf P) _).trans <|
    (Nat.le_add_right (mmActOffOf P) _).trans (Nat.le_add_right (mmBufOffOf P) _)⟩

/-- Preserve a `readBitsAt` slice inside `CoreRegion` `r` across a `coreView` modification between
well-formed states when every bit of the slice lies outside `F.bits r`. -/
theorem pass3Sub_read_fits {w base off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State} (r : CoreRegion)
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1))
    (hout : ∀ j < k, off + j - coreStreamCut h r.toFin.val ∉ F.bits r) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s'.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s.mem :=
  readBitsAt_eq_of_coreModifies_of_fits (tot := layoutTotalBits h) h r hmod
    (hwf.mem_fits _) (hwf'.mem_fits _) hlo hhi
    (hhi.trans (coreStreamCut_le_layoutTotalBits h _))
    (canonical_streamBase_add_eq (w := w) (base := base) h).le hout

/-- Global bitstream offset and length alignment of `nodeSpanWith h .seeds` for inner `.payload`,
leaf `.payload`, and leaf `.spillHdr` slots. -/
theorem pass3Sub_node_spans_eq {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    (∀ j u, j < P.depth →
      let p := nodeSpanWith h .seeds j u .payload
      let ie := nodeInnerTableEnv h w tl.mm.streamBase j u
      coreStreamCut h p.port.toFin.val + p.off = ie.payloadBitOff ∧
        p.len = innerPayloadBits ie) ∧
    (∀ u,
      let p := nodeSpanWith h .seeds P.depth u .payload
      coreStreamCut h p.port.toFin.val + p.off =
          leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u ∧
        p.len = leafN P * tl.sp.memBits) ∧
    (∀ u,
      let p := nodeSpanWith h .seeds P.depth u .spillHdr
      coreStreamCut h p.port.toFin.val + p.off = leafSpillHdrBitOff tl.leafStageEnv u ∧
        p.len = leafSpillHdrBitsOf P) := by
  intro P tl
  have hvp := rootPoolVal_add_eq h
  dsimp only at hvp
  refine ⟨fun j u hlt => ?_, fun u => ?_, fun u => ?_⟩
  · dsimp only [nodeSpanWith]
    rw [ite_eq_left hlt]
    refine ⟨?_, rfl⟩
    change rootPoolValOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) + _ =
      payloadBaseOffOf h + cumPayloadQuotBitsOf P j +
        cumPayloadSlotsOf P j * Nat.clog 2 P.valBound +
        u * (P.tableCap j * (Nat.clog 2 (P.quotUniv j) + Nat.clog 2 P.valBound))
    dsimp only [P] at hvp ⊢
    omega
  · dsimp only [nodeSpanWith]
    rw [ite_eq_right (Nat.lt_irrefl _)]
    refine ⟨?_, rfl⟩
    change rootPoolValOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) + _ =
      leafSlotsBaseOffOf h + u * (leafN P * Spillover.memBits (leafX P) (leafN P))
    dsimp only [leafSlotsBaseOffOf, P] at hvp ⊢
    omega
  · dsimp only [nodeSpanWith]
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl, rfl⟩

/-- Dense key and quotient slots `sc < fe.tableCap1` of root `u₁` lie inside
`rootSpanWith h .seeds u₁ .keys` and `rootSpanWith h .seeds u₁ .quots`. -/
theorem pass3Sub_rootKQ_in_span {w base u₁ sc : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hsc : sc < (canonicalTreeLayout h w base).fe.tableCap1) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let pk := rootSpanWith h .seeds u₁ .keys
    let pq := rootSpanWith h .seeds u₁ .quots
    (forestBitOffOf P + pk.off ≤ rootKeySlotOff fe u₁ sc ∧
      rootKeySlotOff fe u₁ sc + fe.fpBits ≤ forestBitOffOf P + pk.off + pk.len) ∧
    (forestBitOffOf P + pq.off ≤ rootQuotSlotOff fe u₁ sc ∧
      rootQuotSlotOff fe u₁ sc + fe.quot1Bits ≤ forestBitOffOf P + pq.off + pq.len) := by
  intro P fe pk pq
  obtain ⟨_, hk, hq, _⟩ :=
    rootOff_shift h w (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf P)
  have hslot (arr arr0 wd : ℕ) (hs : arr = forestBitOffOf P + arr0) :
      forestBitOffOf P + (arr0 + u₁ * (fe.tableCap1 * wd)) ≤
          arr + (u₁ * fe.tableCap1 + sc) * wd ∧
        arr + (u₁ * fe.tableCap1 + sc) * wd + wd ≤
          forestBitOffOf P + (arr0 + u₁ * (fe.tableCap1 * wd)) + fe.tableCap1 * wd := by
    have hm : sc * wd + wd ≤ fe.tableCap1 * wd := Cslib.Tactic.StrideOmega.mul_add_le_of_lt hsc
    rw [hs, Nat.add_mul, Nat.mul_assoc]
    exact ⟨by omega, by omega⟩
  exact ⟨hslot _ _ fe.fpBits hk, hslot _ _ fe.quot1Bits hq⟩

private theorem p3s_node_mod_two {w base j u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s s' : Memory.State}
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) (f : NodeSlot)
    (hf : (j < (canonicalSchedule h).depth ∧ f = .nodeMeta) ∨
      (j = (canonicalSchedule h).depth ∧ f = .spillHdr))
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies (p3s_reg h w base) s s')
    (hdis :
      let pm := nodeSpanWith h .seeds j u f
      let pp := nodeSpanWith h .seeds j u .payload
      ∀ o, (o + 1 ≤ coreStreamCut h pm.port.toFin.val + pm.off ∨
          coreStreamCut h pm.port.toFin.val + pm.off + pm.len ≤ o) →
        (o + 1 ≤ coreStreamCut h pp.port.toFin.val + pp.off ∨
          coreStreamCut h pp.port.toFin.val + pp.off + pp.len ≤ o) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s'.mem =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s.mem) :
    ModifiesStore (pass3SubNodeFp h j u) (coreView h w base s.mem) (coreView h w base s'.mem) :=
  coreModifies_of_stream_bits h (pass3SubNodeFp h j u) hmod hfr fun o _ hcb =>
    hdis o
      (coreSpan_disj_of_cb h hcb (nodeSpanWith h .seeds j u f)
        (nodeSpanWith_fit h (.inl rfl) h2 hjd hu f) fun _ hj => ⟨f, .inr hf, rfl, hj⟩)
      (coreSpan_disj_of_cb h hcb (nodeSpanWith h .seeds j u .payload)
        (nodeSpanWith_fit h (.inl rfl) h2 hjd hu .payload)
        fun _ hj => ⟨.payload, .inl rfl, rfl, hj⟩)

/-! ## Section 5: Branch Specifications -/

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem p3s_rootLow_spec {w totalBits u₁ sc lv opMode val : ℕ} {pe : RootPoolEnv}
    {cnts : ℕ → ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (hpv : RootPoolEnvValid w totalBits (2 ^ pe.valBits) pe)
    (hfr : pe.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep (2 ^ pe.valBits) pe cnts vs s.mem)
    (hu : u₁ < pe.numRoots) (hsc : sc < cnts u₁)
    (hz : opMode = 0 → val % 2 ^ lv = 0)
    (hlo : opMode ≠ 0 → vs u₁ sc % 2 ^ lv = val % 2 ^ lv) :
    Memory.FramedTriple w s (readRootLowProg ⟨pe, u₁, sc, lv, opMode⟩) 6 ∅
      fun r t => r < 2 ^ w ∧ r % 2 ^ lv = val % 2 ^ lv ∧ t = s := by
  dsimp only [readRootLowProg]
  by_cases hop : opMode = 0
  · rw [ite_eq_left hop]
    exact Memory.FramedTriple.pure ⟨Nat.two_pow_pos w, (Nat.zero_mod _).trans (hz hop).symm, rfl⟩
  · rw [ite_eq_right hop]
    by_cases h0 : lv = 0
    · rw [ite_eq_left h0]
      refine Memory.FramedTriple.pure ⟨Nat.two_pow_pos w, ?_, rfl⟩
      rw [h0, pow_zero, Nat.mod_one, Nat.mod_one]
    · rw [ite_eq_right h0]
      obtain ⟨_, _, _, hbd⟩ := hrep.root_bounds u₁ hu
      exact (poolReadVal_framedTriple hpv hfr hrep hu hsc).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
        ⟨hr ▸ (hbd sc hsc).trans_le (Nat.pow_le_pow_right Nat.two_pos hpv.hval_w),
          hr ▸ hlo hop, ht⟩

/-- Paired safety and `Memory.FramedTriple` specification (`cost ≤ 22`) for
`pass3WriteRootItemProg`, deriving `V ≤ 2 ^ w` and the canonical frontier bound from `hv`. -/
theorem pass3WriteRootItem_spec {w base u₁ sc k q highV opMode val : ℕ}
    {cnts : ℕ → ℕ} {vs : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s)
    (hwf : Memory.WellFormed w s)
    (hu : u₁ < (canonicalTreeLayout h w base).fe.numRoots)
    (hrep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vs s.mem)
    (hsc : sc < cnts u₁) (hk : k < 2 ^ (canonicalSchedule h).idBits 1)
    (hq : q < (canonicalSchedule h).quotUniv 1) (hval : val < V)
    (hhi : highV = val >>> valLowBitsOf h) (hz : opMode = 0 → val % 2 ^ valLowBitsOf h = 0)
    (hlo : opMode ≠ 0 → vs u₁ sc % 2 ^ valLowBitsOf h = val % 2 ^ valLowBitsOf h) :
    let fe := (canonicalTreeLayout h w base).fe
    let a : P3RootItemArgs := ⟨fe, u₁, sc, k, q, highV, valLowBitsOf h, opMode⟩
    Pass3WriteRootItemPre w a s ∧
    Memory.FramedTriple w s (pass3WriteRootItemProg a) 22
      (Set.Ico fe.streamBase (fe.streamBase + packedWords (layoutTotalBits h) 1 w)) fun _ t =>
      Pass3SubRootEffect h w base u₁ sc k q val cnts vs s t := by
  intro fe a
  have hV : V ≤ 2 ^ w := hv.pool.hV_vb.trans (Nat.pow_le_pow_right Nat.two_pos hv.pool.hval_w)
  have hfr := (canonical_streamBase_add_eq (w := w) (base := base) h).symm.trans_le hv.frontier_le
  let hpv : RootPoolEnvValid w (layoutTotalBits h) (2 ^ fe.valBits) (rootPoolEnv fe) :=
    { hv.pool with hV_vb := le_rfl }
  have hu2 : u₁ < 2 * fe.numRoots := lt_rootPoolEnv_numRoots hu
  have hsc_tc : sc < fe.tableCap1 := hsc.trans_le (hrep.root_bounds u₁ hu2).1
  have hval_p : val < 2 ^ fe.valBits := hval.trans_le hv.pool.hV_vb
  obtain ⟨rl, s₁, hr1, hs1, hft1, _, hrl_lt, hrl_m, hs1e⟩ :=
    (p3s_rootLow_spec (pe := rootPoolEnv fe) hpv hv.frontier_le hrep hu2 hsc hz hlo).exists_eq
  obtain ⟨hcp, hc_raw⟩ :=
    combineVal_spec s (valLowBitsOf_le_w h hV) hrl_lt (hval.trans_le hV) hrl_m hhi
  obtain ⟨rv, s₂, hr2, hs2, hft2, _, hrve, hs2e⟩ := hc_raw.exists_eq
  obtain ⟨_, s₃, _, hs3, hft3, hm₃, hwf₃, hfr₃, hk₃, hq₃, hoth₃, hdis₃⟩ :=
    (writeRootKeyQuot_framedTriple hv hwf hu hsc_tc hk
      (hq.trans_le (Nat.le_pow_clog Nat.one_lt_two _))).exists_eq
  have hrep₃ := rootPool_mem_congr hrep fun o wd ho => hdis₃ o wd (.inr ho)
  obtain ⟨_, s₄, _, _, hft4, hm₄, ⟨hfr₄, hrep₄, hdis₄⟩, hwf₄⟩ := ((poolWriteVal_framedTriple hpv
    hwf₃ (hv.frontier_le.trans_eq hfr₃.symm) hrep₃ hu2 hsc hval_p).wellFormed hwf₃).exists_eq
  have hkq4 (s' : ℕ) (hs' : s' < fe.tableCap1) :
      readRootKey fe s₄.mem u₁ s' = readRootKey fe s₃.mem u₁ s' ∧
      readRootQuot fe s₄.mem u₁ s' = readRootQuot fe s₃.mem u₁ s' := by
    obtain ⟨⟨_, hk2⟩, ⟨_, hq2⟩⟩ := pass3Sub_rootKQ_in_span (w := w) (base := base) (u₁ := u₁) h hs'
    obtain ⟨_, _, _, _, h45, _⟩ := rootOff_le fe
    exact ⟨hdis₄ _ _ (.inl ((hk2.trans (rootSpanWith_fit h (.inl rfl) hu .keys)).trans h45)),
      hdis₄ _ _ (.inl ((hq2.trans (rootSpanWith_fit h (.inl rfl) hu .quots)).trans h45))⟩
  have hfw : fe.w = w := rfl
  unfold pass3WriteRootItemProg
  dsimp only [Pass3WriteRootItemPre, a]
  refine ⟨?_, ?_⟩
  · rw [hr1, hs1, hs1e, hfw, hr2, hs2, hrve, hs2e, hs3]
    exact ⟨⟨layoutTotalBits h, V, hv⟩,
      fun _ _ => ⟨layoutTotalBits h, 2 ^ fe.valBits, cnts, vs, hpv, hv.frontier_le, hrep, hu2, hsc⟩,
      hcp, ⟨layoutTotalBits h, V, hv, hu, hsc_tc⟩,
      ⟨layoutTotalBits h, 2 ^ fe.valBits, cnts, vs, hpv, hv.frontier_le.trans_eq hfr₃.symm,
        hrep₃, hu2, hsc, hval_p⟩⟩
  · rw [mkRootPoolEnvGenProg_eq, pure_bind]
    refine hft1.call_eq (c₂ := 16) (Set.empty_subset _) ?_
    rw [hs1e, hfw]
    refine hft2.call_eq (c₂ := 16) (Set.empty_subset _) ?_
    rw [hrve, hs2e]
    refine hft3.call_eq (c₂ := 8) subset_rfl (hft4.call_eq_tail subset_rfl
      ⟨hfr₄.trans hfr₃, hwf₄, ?_, hrep₄, (hkq4 sc hsc_tc).1.trans hk₃,
        (hkq4 sc hsc_tc).2.trans hq₃, fun s' hs' hne =>
          ⟨(hkq4 s' hs').1.trans (hoth₃ u₁ hu s' hs' (.inr hne)).1,
            (hkq4 s' hs').2.trans (hoth₃ u₁ hu s' hs' (.inr hne)).2⟩⟩)
    obtain ⟨⟨k1, k2⟩, q1, q2⟩ := pass3Sub_rootKQ_in_span (w := w) (base := base) (u₁ := u₁) h hsc_tc
    have hw0 : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
    refine coreModifies_of_stream_bits h (pass3SubRootFp h u₁) (hm₃.trans hm₄) hfr fun o _ hcb => ?_
    have sk := coreSpan_disj_of_cb h hcb (rootSpanWith h .seeds u₁ .keys)
      (rootSpanWith_fit h (.inl rfl) hu .keys) fun _ hj => .inl ⟨rfl, hj⟩
    have sq := coreSpan_disj_of_cb h hcb (rootSpanWith h .seeds u₁ .quots)
      (rootSpanWith_fit h (.inl rfl) hu .quots) fun _ hj => .inr (.inl ⟨rfl, hj⟩)
    have sv := coreSpan_disj_of_cb h hcb (rootPoolValSpan h) (rootPoolValSpan_fit h)
      fun _ hj => .inr (.inr ⟨rfl, hj⟩)
    refine (hdis₄ o 1 (sv.imp (·.trans_eq (Nat.add_zero _)) fun hx =>
      (Nat.add_le_add_right (Nat.le_add_right (rootPoolValOff fe) 0) _).trans hx)).trans ?_
    rw [hs3.symm.trans (clientState_writeRootKeyQuotGenProg fe u₁ sc k q s)]
    exact (readBitsAt_writeBitsAt_of_disjoint hw0 (sq.symm.imp q2.trans (·.trans q1)) _ _).trans
      (readBitsAt_writeBitsAt_of_disjoint hw0 (sk.symm.imp k2.trans (·.trans k1)) _ _)

/-- Paired safety and `Memory.FramedTriple` specification (`cost ≤ 64`) for
`pass3WriteInnerItemProg` under the weak bounds `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. -/
theorem pass3WriteInnerItem_spec {w base j u sc k q highV opMode val : ℕ}
    {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) (hsc : sc < (canonicalSchedule h).tableCap j)
    (hk : k < 2 ^ (canonicalSchedule h).idBits j) (hq : q < (canonicalSchedule h).quotUniv j)
    (hval : val < V) (hhi : highV = val >>> valLowBitsOf h)
    (hz : opMode = 0 → val % 2 ^ valLowBitsOf h = 0)
    (hlo : opMode ≠ 0 →
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
      readBitsAt ie.streamBase (ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits)
        (valLowBitsOf h) w s.mem = val % 2 ^ valLowBitsOf h) :
    let tl := canonicalTreeLayout h w base
    let a : P3InnerItemArgs :=
      ⟨innerParamsOf tl, sub3ParamsOf tl, j, u, sc, k, q, highV, valLowBitsOf h, opMode⟩
    Pass3WriteInnerItemPre w a s ∧
    Memory.FramedTriple w s (pass3WriteInnerItemProg a) 64
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w)) fun _ t =>
      Pass3SubInnerEffect h w base j u sc k q val s t := by
  intro tl a
  let ie := nodeInnerTableEnv h w tl.mm.streamBase j u
  have hctx := canonical_preForest_ctx h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hfr_tb := (canonical_streamBase_add_eq (w := w) (base := base) h).trans_le hfr
  obtain ⟨hbd_p, hbd_raw, hm_wth, hp_tb⟩ :=
    buildNodeInnerEnv_raw_spec hU hV (canonical_forest_frontier hfr) hdesc h2 hlt ⟨u, hu⟩
  obtain ⟨rie, s₁, hbr, hbs, hb_ft, _, hrie, hs₁e⟩ := hbd_raw.exists_eq
  have hp_tb' : ie.payloadBitOff + innerPayloadBits ie < layoutTotalBits h := hp_tb
  have hm_lt : ie.cap * (ie.idBits + 4) < w :=
    (Nat.mul_lt_mul_of_pos_right (by omega : ie.cap < 2 * (ie.cap + 1)) (Nat.succ_pos
      (ie.idBits + 3))).trans_le (canonical_swar_width_bounds h hU h2 hlt.le).two_table_keys_le_w
  have h2q := (two_mul_quotUniv_lt_univ h (by omega) hlt.le).trans_le hU
  have hq_w : ie.quotBits ≤ w := Nat.clog_le_of_le_pow (by omega)
  have hv_w : ie.valBits ≤ w :=
    Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).trans_le hV)
  have hm_pay : ie.metaBitOff + innerMetaBits ie < payloadBaseOffOf h :=
    (hm_wth.trans hctx.wth_lt_fbo).trans_le (Nat.le_add_right _ _)
  have hpay_le : payloadBaseOffOf h ≤ ie.payloadBitOff :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hsl_le : sc * innerSlotBits ie + innerSlotBits ie ≤ innerPayloadBits ie :=
    Cslib.Tactic.StrideOmega.mul_add_le_of_lt hsc
  have hsl_le' : sc * (ie.quotBits + ie.valBits) + (ie.quotBits + ie.valBits) ≤ _ := hsl_le
  have hsm_eq : (sc + 1) * innerSlotBits ie = _ := Nat.succ_mul sc (innerSlotBits ie)
  have htb_lt : layoutTotalBits h < 2 ^ w := hfit_tb
  obtain ⟨hrc_p, hrc_raw⟩ := readCombineBits_spec (sb := ie.streamBase)
    (off := ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits) hctx.w_pos
    (valLowBitsOf_le_w h hV) (by omega) hfr_tb (hval.trans_le hV) hhi hz hlo
  obtain ⟨rv, s₂, hrr, hrs, hrc_ft, _, hrve, hs₂e⟩ := hrc_raw.exists_eq
  have hval_p : val < 2 ^ ie.valBits :=
    (hval.trans_eq (canonicalSchedule_valBound h).symm).trans_le (Nat.le_pow_clog Nat.one_lt_two _)
  have hwr_raw := (innerWriteSlot_framedTriple (w := w) (e := ie) rfl hwf sc hsc ⟨k, hk⟩ q val
    (hq.trans_le (Nat.le_pow_clog Nat.one_lt_two _)) hval_p hm_lt.le hq_w hv_w
    (.inl (by omega)) (by omega) hp_tb' hfr_tb).wellFormed hwf
  have hrie' : rie = ie := hrie
  refine ⟨?_, ?_⟩
  · dsimp only [Pass3WriteInnerItemPre, a]
    rw [hbr, hbs, hrie', hs₁e, show ie.w = w from rfl, hrr, hrs, hrve, hs₂e]
    exact ⟨hbd_p, show _ < 2 ^ w by omega, show _ < 2 ^ w by omega, hrc_p,
      ⟨layoutTotalBits h, rfl, hsc, hk, hm_lt, hq_w, hv_w, by omega, hp_tb', hfit_tb, hfr_tb⟩⟩
  · unfold pass3WriteInnerItemProg
    dsimp only [a]
    refine hb_ft.call_eq (c₂ := 16) (Set.empty_subset _) ?_
    rw [hrie', hs₁e, show ie.w = w from rfl]
    refine hrc_ft.call_eq (c₂ := 14) (Set.empty_subset _) ?_
    rw [hrve, hs₂e]
    refine hwr_raw.weaken subset_rfl fun _ t ⟨⟨hfr_t, hmw, hqr, hvr, hdis⟩, hwf_t⟩ hmod =>
      ⟨hfr_t, hwf_t, ?_, fun o wd h1 _ =>
          hdis o wd (.inr ((hm_wth.trans hctx.wth_lt_fbo).le.trans h1)) (.inl (by omega)),
        hmw, hqr, hvr, fun s' _ _ o wd (_ : ie.payloadBitOff + s' * innerSlotBits ie ≤ o)
            (_ : o + wd ≤ ie.payloadBitOff + s' * innerSlotBits ie + innerSlotBits ie) =>
          have := Cslib.Tactic.StrideOmega.mul_trichotomy s' sc (innerSlotBits ie)
          hdis o wd (.inr (by omega)) (by omega)⟩
    obtain ⟨hmo, hml⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w tl.mm.streamBase hlt u
    obtain ⟨hpo, hpl⟩ := (pass3Sub_node_spans_eq (w := w) (base := base) h).1 j u hlt
    refine p3s_node_mod_two h h2 hlt.le hu .nodeMeta (.inl ⟨hlt, rfl⟩) hfr hmod fun o sm sp => ?_
    have sp' : o + 1 ≤ ie.payloadBitOff ∨ ie.payloadBitOff + innerPayloadBits ie ≤ o :=
      sp.imp (·.trans_eq hpo) (congrArg₂ (· + ·) hpo hpl).symm.trans_le
    exact hdis o 1 (sm.imp (·.trans_eq hmo) (congrArg₂ (· + ·) hmo hml).symm.trans_le) (by omega)

private theorem p3s_subTab_entry {e : MinimapEnv} {X : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    {S : Finset (Fin e.uLeaf)} {k : ℕ} (htab : MinimapTablesRep e X scheme mem)
    (hcard : S.card = e.nLeaf) (hk : k < e.uLeaf) (hmem : (⟨k, hk⟩ : Fin e.uLeaf) ∈ S) :
    let sIdx := Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf ⟨S, hcard⟩
    let r := (S.orderIsoOfFin hcard).symm ⟨⟨k, hk⟩, hmem⟩
    let b := DynamicMatching.matching scheme S hcard.le ⟨⟨k, hk⟩, hmem⟩
    readBitsAt e.streamBase (e.subTabOff + (sIdx.val * e.uLeaf + k) * e.subEntryBits)
        e.subEntryBits e.w mem = 1 + r.val + e.nLeaf * b.val ∧
      (1 + r.val + e.nLeaf * b.val - 1) % e.nLeaf = r.val := by
  intro sIdx r b
  have hent := htab.subTab_eq sIdx ⟨k, hk⟩
  dsimp only [sIdx] at hent
  rw [Equiv.symm_apply_apply] at hent
  dsimp only at hent
  rw [dite_eq_left hmem] at hent
  refine ⟨hent, ?_⟩
  rw [show 1 + r.val + e.nLeaf * b.val - 1 = e.nLeaf * b.val + r.val by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private theorem pass3LeafKPow_spec {w base u k : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {S : Finset (Fin (leafU (canonicalSchedule h)))} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s.mem)
    (hu : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hcard : S.card = leafN (canonicalSchedule h)) (hk : k < leafU (canonicalSchedule h))
    (hmem : (⟨k, hk⟩ : Fin (leafU (canonicalSchedule h))) ∈ S)
    (hsub_eq : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u)
      (leafSubBitsOf (canonicalSchedule h)) w s.mem =
      (Cslib.BitString.subsetEquiv (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
        ⟨S, hcard⟩).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let r := (S.orderIsoOfFin hcard).symm ⟨⟨k, hk⟩, hmem⟩
    Pass3LeafKPowPre w (tl.leafStageEnv, (u, k)) s ∧
    Memory.FramedTriple w s (pass3LeafKPowProg (tl.leafStageEnv, (u, k))) 6 ∅
      fun out t => out = (leafSpillRadix P) ^ r.val ∧ t = s := by
  intro P tl r
  have hctx := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr
  have hrl := canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase
  obtain ⟨_, hsub_end, _, _, hso_p⟩ := canonical_leaf_stage_bounds (base := base) h hU s ⟨u, hu⟩
  have hsub_lt : leafSubBitOff tl.leafStageEnv u < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt hsub_end
  have htab_fbo : mmLookupEndOff tl.mm ≤ forestBitOffOf P :=
    (pass3Sub_mm_in_tabs P).2.trans ((Nat.le_add_right _ _).trans hctx.desc_le_fbo)
  let sIdx : Fin (tl.mm.uLeaf.choose tl.mm.nLeaf) :=
    Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨S, hcard⟩
  have hseb1 : 1 ≤ tl.mm.subEntryBits := le_max_left 1 _
  have hlin : sIdx.val * tl.mm.uLeaf + k < tl.mm.uLeaf.choose tl.mm.nLeaf * tl.mm.uLeaf :=
    Nat.mul_comm sIdx.val tl.mm.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt sIdx.isLt hk
  let eOff := tl.mm.subTabOff + (sIdx.val * tl.mm.uLeaf + k) * tl.mm.subEntryBits
  have he_lt : eOff < forestBitOffOf P := by
    have hm := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := tl.mm.subEntryBits) hlin
    have hso := htab.subTabOff_eq
    dsimp only [mmLookupEndOff, eOff, tl] at htab_fbo hm hseb1 ⊢
    omega
  have hlin_fit : sIdx.val * tl.mm.uLeaf + k < 2 ^ w :=
    ((Nat.le_mul_of_pos_right _ hseb1).trans (Nat.le_add_left _ _)).trans_lt
      (he_lt.trans hctx.fit_fbo)
  let b := DynamicMatching.matching scheme S hcard.le ⟨⟨k, hk⟩, hmem⟩
  obtain ⟨hent₀, hrk₀⟩ := p3s_subTab_entry htab hcard hk hmem
  have hent' : readBitsAt tl.mm.streamBase eOff tl.mm.subEntryBits w s.mem =
      1 + r.val + leafN P * b.val := hent₀
  have hrk : (1 + r.val + leafN P * b.val - 1) % tl.leafStageEnv.mm.nLeaf = r.val := hrk₀
  have hp_lt : tl.mm.mmTabBitOff + r.val * tl.mm.hdrBits < forestBitOffOf P :=
    minimap_powK_off_lt htab.hdrBits_pos r.isLt.le htab_fbo
  have hsub' : readBitsAt tl.leafStageEnv.mm.streamBase (leafSubBitOff tl.leafStageEnv u)
      tl.leafStageEnv.subBits tl.leafStageEnv.mm.w s.mem = sIdx.val := hsub_eq
  have hent'' : readBitsAt tl.leafStageEnv.mm.streamBase
      (tl.leafStageEnv.mm.subTabOff +
        (sIdx.val * tl.leafStageEnv.mm.uLeaf + k) * tl.leafStageEnv.mm.subEntryBits)
      tl.leafStageEnv.mm.subEntryBits tl.leafStageEnv.mm.w s.mem =
      1 + r.val + leafN P * b.val := hent'
  refine ⟨?_, ?_⟩
  · dsimp only [Pass3LeafKPowPre]
    rw [hsub', hent'', hrk]
    exact ⟨hso_p, ⟨forestBitOffOf P, rfl, hctx.w_pos, hrl.subBits_le_w, hsub_lt, hfr_f⟩,
      hlin_fit, he_lt.trans hctx.fit_fbo,
      ⟨forestBitOffOf P, rfl, hctx.w_pos, htab.subEntryBits_le_w, he_lt, hfr_f⟩,
      Nat.one_lt_two_pow hctx.w_pos.ne', by omega, htab.nLeaf_pos, hp_lt.trans hctx.fit_fbo,
      ⟨forestBitOffOf P, rfl, hctx.w_pos, htab.hdrBits_le_w, hp_lt, hfr_f⟩⟩
  · dsimp only [pass3LeafKPowProg]
    rw [leafSubBitOffGenProg_eq_pure, pure_bind]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hctx.w_pos tl.mm.streamBase
      (leafSubBitOff tl.leafStageEnv u) (leafSubBitsOf P) hsub_lt hfr_f ?_
    rw [hsub_eq]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hctx.w_pos tl.mm.streamBase eOff
      tl.mm.subEntryBits he_lt hfr_f ?_
    rw [hent', pure_bind, hrk]
    exact (readBitsAtGenProg_framedTriple rfl hctx.w_pos hp_lt hfr_f).mono le_rfl
      fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (htab.powK_eq r.val r.isLt.le), ht⟩

private theorem pass3CommitLeafSlot_spec {w base u sc kPowR : ℕ} {out : LeafSpillWord}
    {s : Memory.State} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hu : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hsc : sc < leafN (canonicalSchedule h))
    (hmSp : (canonicalTreeLayout h w base).sp.memBits ≤ 2 * w)
    (hnew_lt : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u)
        (leafSpillHdrBitsOf (canonicalSchedule h)) w s.mem + out.spill * kPowR <
      2 ^ leafSpillHdrBitsOf (canonicalSchedule h))
    (olo : out.mLo < 2 ^ min (canonicalTreeLayout h w base).sp.memBits w)
    (ohi : out.mHi < 2 ^ ((canonicalTreeLayout h w base).sp.memBits - w)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let mSp := tl.sp.memBits
    let sa : BitAccess :=
      ⟨tl.mm.streamBase, leafSlotsBitOff tl.leafStageEnv mSp u + sc * mSp, mSp, w⟩
    let ha : BitAccess :=
      ⟨tl.mm.streamBase, leafSpillHdrBitOff tl.leafStageEnv u, leafSpillHdrBitsOf P, w⟩
    let newAcc := readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u)
      (leafSpillHdrBitsOf P) w s.mem + out.spill * kPowR
    Pass3CommitLeafSlotPre w ((sa, ha), (out, kPowR)) s ∧
    Memory.FramedTriple w s (pass3CommitLeafSlotProg ((sa, ha), (out, kPowR))) 14
      (p3s_reg h w base) fun _ t =>
        Pass3SubLeafEffect h w base u sc newAcc (out.mLo + out.mHi * 2 ^ w) s t := by
  intro P tl mSp sa ha newAcc
  let lsOff := leafSlotsBitOff tl.leafStageEnv mSp u
  let hdrOff := leafSpillHdrBitOff tl.leafStageEnv u
  have hw_pos : 0 < w := (canonical_preForest_ctx h hU).w_pos
  obtain ⟨_, htb_lt, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hfr_tb := (canonical_streamBase_add_eq (w := w) (base := base) h).trans_le hfr
  obtain ⟨hsp_w, _, hsp_end, _, _⟩ := canonical_leaf_stage_bounds (base := base) h hU s ⟨u, hu⟩
  have hsp_e : hdrOff + leafSpillHdrBitsOf P < forestBitOffOf P := hsp_end
  have hhdr_lt : hdrOff < layoutTotalBits h :=
    ((Nat.le_add_right _ _).trans_lt hsp_e).trans (forestBitOff_lt_layoutTotalBits h)
  have hsm : sc * mSp + mSp ≤ leafN P * mSp := Cslib.Tactic.StrideOmega.mul_add_le_of_lt hsc
  have hls_tb : lsOff + leafN P * mSp ≤ layoutTotalBits h :=
    ((Nat.add_assoc (leafSlotsBaseOffOf h) _ _).le.trans (Nat.add_le_add_left
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := leafN P * mSp) hu) _)).trans (Nat.le_succ _)
  have hsl_le : lsOff + sc * mSp + mSp ≤ layoutTotalBits h := by omega
  have hfbo_pay : forestBitOffOf P ≤ payloadBaseOffOf h := Nat.le_add_right _ _
  have hpay_ls : payloadBaseOffOf h ≤ lsOff := ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _)).trans (Nat.le_add_right (leafSlotsBaseOffOf h) _)
  obtain ⟨_, s₁, _, hws_st, hft1, hm₁, ⟨hs₁, hwf₁⟩⟩ := ((writeLeafSlotGenProg_framedTriple (a := sa)
    (mLo := out.mLo) (mHi := out.mHi) rfl hmSp hsl_le hwf hfr_tb).wellFormed hwf).exists_eq
  have hfr₁ : s₁.frontier = s.frontier := by rw [hs₁]
  obtain ⟨_, s₂, _, _, hft2, hm₂, hs₂⟩ := (writeBitsAtGenProg_framedTriple (a := ha) (val := newAcc)
    rfl hsp_w hhdr_lt hwf₁ (hfr_tb.trans_eq hfr₁.symm)).exists_eq
  have hdis (o wd : ℕ) (hd1 : o + wd ≤ hdrOff ∨ hdrOff + leafSpillHdrBitsOf P ≤ o)
      (hd2 : o + wd ≤ lsOff + sc * mSp ∨ lsOff + sc * mSp + mSp ≤ o) :
      readBitsAt tl.mm.streamBase o wd w s₂.mem = readBitsAt tl.mm.streamBase o wd w s.mem := by
    rw [hs₂, hs₁]
    exact (readBitsAt_writeBitsAt_of_disjoint hw_pos hd1.symm _ _).trans
      (readBitsAt_writeLeafSlot_of_disjoint hw_pos hd2.symm s.mem)
  dsimp only [Pass3CommitLeafSlotPre, pass3CommitLeafSlotProg]
  refine ⟨?_, ?_⟩
  · rw [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg, hws_st]
    exact ⟨⟨layoutTotalBits h, rfl, hw_pos, hsp_w, hhdr_lt, hfr_tb⟩,
      ⟨layoutTotalBits h, rfl, hw_pos, hmSp, hsl_le, fun (hwm : w < mSp) =>
        (show lsOff + sc * mSp + w < layoutTotalBits h by omega).trans htb_lt, hfr_tb⟩,
      hnew_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hsp_w),
      ⟨layoutTotalBits h, rfl, hw_pos, hsp_w, hhdr_lt, hfr_tb.trans_eq hfr₁.symm⟩⟩
  · refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos tl.mm.streamBase hdrOff
      (leafSpillHdrBitsOf P) hhdr_lt hfr_tb (hft1.call_eq (c₂ := 4) subset_rfl
        (hft2.call_eq_tail subset_rfl ⟨by rw [hs₂, hs₁], hs₂ ▸ hwf₁.writeBitsAt hsp_w newAcc, ?_,
          fun _ _ h1 h2 => hdis _ _ (.inr (hsp_e.le.trans h1)) (.inl (h2.trans (by omega))), ?_, ?_,
          fun s' _ _ o wd (_ : lsOff + s' * mSp ≤ o) (_ : o + wd ≤ lsOff + s' * mSp + mSp) =>
            have := Cslib.Tactic.StrideOmega.mul_trichotomy s' sc mSp
            hdis o wd (.inr (by omega)) (by omega)⟩))
    · obtain ⟨_, hplf, hps⟩ := pass3Sub_node_spans_eq (w := w) (base := base) h
      exact p3s_node_mod_two h P.two_le_depth le_rfl hu .spillHdr (.inr ⟨rfl, rfl⟩) hfr
        (hm₁.trans hm₂) fun o sm sp => hdis o 1
          (sm.imp (·.trans_eq (hps u).1) (congrArg₂ (· + ·) (hps u).1 (hps u).2).symm.trans_le)
          (sp.imp (fun hx => (hx.trans_eq (hplf u).1).trans (Nat.le_add_right _ _)) fun hx =>
            ((Nat.add_assoc lsOff _ _).le.trans (Nat.add_le_add_left hsm _)).trans
              ((congrArg₂ (· + ·) (hplf u).1 (hplf u).2).symm.trans_le hx))
    · rw [hs₂]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hnew_lt
    · rw [hs₂, hs₁]
      dsimp only [readLeafSlotVal, ha, sa]
      rw [readLeafSlot_writeBitsAt_of_disjoint hw_pos
          (.inl (show hdrOff + leafSpillHdrBitsOf P ≤ lsOff + sc * mSp by omega)),
        readLeafSlot_writeLeafSlot_self hw_pos olo ohi]

private theorem pass3WriteLeafItem_spec {w base u sc k q highV opMode : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {S : Finset (Fin (leafU (canonicalSchedule h)))}
    {sv : Fin (leafN (canonicalSchedule h)) → Fin (leafSpillRadix (canonicalSchedule h))}
    {val : Fin V} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s.mem)
    (hu : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hsc : sc < leafN (canonicalSchedule h)) (hcard : S.card = leafN (canonicalSchedule h))
    (hk : k < leafU (canonicalSchedule h))
    (hmem : (⟨k, hk⟩ : Fin (leafU (canonicalSchedule h))) ∈ S)
    (hq : q < (canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
    (hsub_eq : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u)
      (leafSubBitsOf (canonicalSchedule h)) w s.mem =
      (Cslib.BitString.subsetEquiv (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
        ⟨S, hcard⟩).val)
    (hacc : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u)
      (leafSpillHdrBitsOf (canonicalSchedule h)) w s.mem = (finFunctionFinEquiv sv).val)
    (hsv0 : (sv ((S.orderIsoOfFin hcard).symm ⟨⟨k, hk⟩, hmem⟩)).val = 0)
    (hhi : highV = val.val >>> valLowBitsOf h)
    (hz : opMode = 0 → val.val % 2 ^ valLowBitsOf h = 0)
    (hlo : opMode ≠ 0 → readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
        (canonicalTreeLayout h w base).sp.memBits u +
        sc * (canonicalTreeLayout h w base).sp.memBits)
      (valLowBitsOf h) w s.mem = val.val % 2 ^ valLowBitsOf h) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let r := (S.orderIsoOfFin hcard).symm ⟨⟨k, hk⟩, hmem⟩
    let enc := Spillover.encode (leafN P) (pass3SubPackQV h q val hq)
    let a : P3LeafItemArgs := ⟨tl.leafStageEnv, tl.sp, u, sc, k, q, highV, valLowBitsOf h, opMode⟩
    Pass3WriteLeafItemPre w a s ∧
    Memory.FramedTriple w s (pass3WriteLeafItemProg a) 22 (p3s_reg h w base) fun _ t =>
      Pass3SubLeafEffect h w base u sc
        (finFunctionFinEquiv (Function.update sv r enc.1)).val enc.2.val s t := by
  intro P tl r enc a
  have hw96 := (canonical_rootForestEnvValid (base := base) h hU hV.le hfr).w_ge
  obtain ⟨_, htb_lt, _⟩ := fits_layoutTotalBits_and_space h hU hV.le
  obtain ⟨_, _, hsp_end, _, _⟩ := canonical_leaf_stage_bounds (base := base) h hU s ⟨u, hu⟩
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hidx, hsl_lv⟩ := leafSlot_bounds h hu hsc
  obtain ⟨hnl_nf, hnl_u⟩ := P.nLow_le h1d le_rfl
  have hidx_w := ((hidx.trans_le ((Nat.mul_le_mul_left _ hnl_nf).trans
    (P.numNodes_mul_nFloor_le_cap le_rfl))).trans_eq (canonicalSchedule_cap h)).trans_le
    ((Nat.le_mul_of_pos_left n Nat.two_pos).trans (h.two_mul_n_le_univ.trans hU))
  let slotOff := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u + sc * tl.sp.memBits
  have hso_eq : leafSlotsBaseOffOf h + (u * leafN P + sc) * tl.sp.memBits = slotOff := by
    change _ = leafSlotsBaseOffOf h + u * (leafN P * tl.sp.memBits) + sc * tl.sp.memBits
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc]
  have hsl_lt := (Nat.le_add_right _ _).trans_lt hsl_lv
  obtain ⟨hkp_p, hkp_raw⟩ := pass3LeafKPow_spec hU hfr htab hu hcard hk hmem hsub_eq
  obtain ⟨rk, s₁, hkr, hks, hft1, _, hrke, hs₁e⟩ := hkp_raw.exists_eq
  obtain ⟨hrc_p, hrc_raw⟩ := readCombineBits_spec (w := w) (sb := tl.mm.streamBase)
    (off := slotOff) (by omega) (valLowBitsOf_le_w h hV.le) (hso_eq.symm.trans_lt hsl_lt)
    ((canonical_streamBase_add_eq h).trans_le hfr) (val.isLt.trans hV) hhi hz hlo
  obtain ⟨rv, s₂, hrr, hrs, hrc_ft, _, hrve, hs₂e⟩ := hrc_raw.exists_eq
  obtain ⟨hpk_p, hpk_raw⟩ := packLeafSpillover_framedTriple (w := w) (sp := tl.sp) (s := s)
    (Q := P.quotUniv P.depth) (V := P.valBound) (n' := leafN P) rfl (by omega) rfl
    ((canonicalSchedule_valBound h).trans_lt hV) rfl ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans
      ((two_mul_quotUniv_lt_univ h h1d le_rfl).le.trans hU)) hq
    (val.isLt.trans_eq (canonicalSchedule_valBound h).symm)
    (((Spillover.spillUniv_le_two_mul (X := leafX P) (P.nLow_pos le_rfl)).trans
      (Nat.mul_le_mul_left 2 hnl_u)).trans
      ((two_mul_two_pow_idBits_lt_univ h h1d le_rfl).le.trans hU))
  have ⟨_, _, hmSp_lt, _⟩ := hpk_p
  obtain ⟨out, s₃, hpr, hps, hft3, _, hs₃e, osp, om, olo, ohi⟩ := hpk_raw.exists_eq
  have hu_add := Nat.finFunctionFinEquiv_update_add sv r enc.1
  rw [hsv0, Nat.zero_mul, Nat.add_zero] at hu_add
  have hnew_eq := (congrArg₂ (· + ·) hacc
    (congrArg (· * (leafSpillRadix P) ^ r.val) osp)).trans hu_add.symm
  obtain ⟨hcm_p, hcm_ft⟩ := pass3CommitLeafSlot_spec (out := out) hU hV.le hfr hwf hu hsc hmSp_lt.le
    (hnew_eq.trans_lt ((finFunctionFinEquiv (Function.update sv r enc.1)).isLt.trans_le
      ((Nat.le_pow_clog Nat.one_lt_two _).trans
        (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))))) olo ohi
  have hba (wd : ℕ) : (⟨tl.leafStageEnv.mm.streamBase, tl.leafStageEnv.leafSlotsBaseOff +
      (u * tl.leafStageEnv.mm.nLeaf + sc) * tl.sp.memBits, wd,
      tl.leafStageEnv.mm.w⟩ : BitAccess) = ⟨tl.mm.streamBase, slotOff, wd, w⟩ :=
    congrArg (fun o => (⟨tl.mm.streamBase, o, wd, w⟩ : BitAccess)) hso_eq
  unfold pass3WriteLeafItemProg
  dsimp only [Pass3WriteLeafItemPre, a]
  rw [hba (valLowBitsOf h), hba tl.sp.memBits]
  refine ⟨?_, ?_⟩
  · rw [hkr, hks, hrke, hs₁e, hrr, hrs, hrve, hs₂e, hpr, hps, hs₃e]
    exact ⟨hkp_p, hidx_w, hsl_lt.trans htb_lt, (((Nat.le_add_right _ _).trans_lt hsp_end).trans
      (forestBitOff_lt_layoutTotalBits h)).trans htb_lt, hrc_p, hpk_p, hcm_p⟩
  · refine hft1.call_eq (c₂ := 16) (Set.empty_subset _) ?_
    rw [hrke, hs₁e]
    refine hrc_ft.call_eq (c₂ := 14) (Set.empty_subset _) ?_
    rw [hrve, hs₂e]
    refine hft3.call_eq (c₂ := 14) (Set.empty_subset _) ?_
    rw [hs₃e, ← hnew_eq, ← show out.mLo + out.mHi * 2 ^ w = enc.2.val from om]
    exact hcm_ft

/-! ## Section 6: Four-Branch Loop-Induction Rule -/

section StepRule

variable {w base ℓ₀ u₁ len opMode c1 : ℕ} {s₀ : Memory.State} {inv : ℕ → Memory.State → Prop}
variable {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
variable {scheme :
  DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
variable {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ} {valOf : Fin len → Fin V}
variable {leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
  Finset (Fin (leafU (canonicalSchedule h)))}

private theorem pass3SubStep_spec {k : ℕ} {s : Memory.State}
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (rules : Pass3SubStepRules h w base ℓ₀ u₁ len opMode u₀ scheme cnts valOf leafSet s₀ inv)
    (hk : k < len) (hinv : inv k s) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3SubArgs :=
      ⟨tl.fe, nodeSubEnvOf tl, workSubtreeItemsOffOf P, ℓ₀, u₁, len, opMode⟩
    let env : P3SubLoopEnv := ⟨arg, P.idBits ℓ₀ / 4, valLowBitsOf h⟩
    Pass3SubStepPre w (env, k) s ∧
    Memory.FramedTriple w s (pass3SubStepProg (env, k)) 76 (p3s_reg h w base)
      fun () t => inv (k + 1) t := by
  intro P tl arg env
  let it := readItemTuple (canonicalItemBuf h w base) s₀.mem k
  let lc := slotCodeLevel (P.idBits ℓ₀ / 4) it.f1
  obtain ⟨hfr_s, hwf_s, hdesc_s, hmm_s, hit_s, hsub_s⟩ := rules.static ⟨k, hk⟩ s hinv
  have hctx := canonical_preForest_ctx h ctx.univ_le
  have hfr : base + totalSpaceWords h w ≤ s.frontier := ctx.frontier_le.trans_eq hfr_s.symm
  have hfr_f := canonical_forest_frontier hfr
  have hv := canonical_rootForestEnvValid (base := base) h ctx.univ_le ctx.val_lt.le hfr
  have hw96 := hv.w_ge
  have hd2 := P.two_le_depth
  have hid_w : P.idBits ℓ₀ ≤ w :=
    (canonical_idBits_le_descFieldBits h ctx.lvl0_pos ctx.lvl0_le).2.trans hctx.fb_le_w
  have hib := hctx.itemBuf_valid hfr_f (Nat.succ_le_of_lt (hk.trans_le ctx.len_le))
  have ⟨_, _, _, _, hbd, _, _⟩ := hib
  obtain ⟨rit, s₁, hrr, hrs, hr_ft, _, hrite, hs₁e⟩ := (readItemTupleGenProg_framedTriple
    (e := canonicalItemBuf h w base) rfl hctx.w_pos rfl hbd hfr_f).exists_eq
  have hrit : rit = it := hrite.trans hit_s
  have hlc_e : it.f1 >>> (2 * (P.idBits ℓ₀ / 4)) = lc := Nat.shiftRight_eq_div_pow _ _
  dsimp only [Pass3SubStepPre, pass3SubStepProg, env, arg, nodeSubEnvOf]
  rw [show (⟨(innerParamsOf tl).w, (innerParamsOf tl).streamBase, workSubtreeItemsOffOf P,
      (innerParamsOf tl).descFieldBits, 6 * (innerParamsOf tl).descFieldBits + 1⟩ : ItemBufEnv) =
      canonicalItemBuf h w base from rfl]
  refine And.imp (fun hp => ⟨(show 6 < w by omega).trans Nat.lt_two_pow_self, hctx.fits_stride,
      by omega, ⟨forestBitOffOf P, hib⟩, hp⟩)
    (fun hf => hr_ft.call_eq (c₂ := 64) (Set.empty_subset _) hf) ?_
  rw [hrr, hrs, hrit, hs₁e, pure_bind, pure_bind, hlc_e, Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod, show tl.leafStageEnv.depth = P.depth from rfl]
  rcases ctx.item_place ⟨k, hk⟩ with ⟨hlc, hℓ1, hsc⟩ | ⟨h2₀, hlt, hsc, hv', hin⟩ |
      ⟨hlc, hv', hk0, hcard, hmem, hin, hsc⟩ | hlc
  · obtain ⟨hf0, hf2, hf5, hfz⟩ := ctx.item_fields ⟨k, hk⟩ (hlc.le.trans (Nat.one_le_of_lt hd2))
    obtain ⟨vs, hrep, hlo, hstep⟩ := rules.on_root ⟨k, hk⟩ s hinv hlc hℓ1
    obtain ⟨hp, hft⟩ := pass3WriteRootItem_spec hv hwf_s (ctx.root_lt hℓ1) hrep
      (hsc.trans_le (ctx.c1_le hℓ1)) (hlc ▸ hf0) (hlc ▸ hf2) (valOf ⟨k, hk⟩).isLt hf5 hfz hlo
    rw [ite_eq_left hlc]
    exact ⟨⟨fun _ => hp, fun hx => (hx hlc).elim, fun hx => (hx hlc).elim⟩,
      hft.mono (by decide) fun _ t => hstep t⟩
  · have ⟨h2, hlt'⟩ : 2 ≤ lc ∧ lc < P.depth := ⟨h2₀, hlt⟩
    obtain ⟨hf0, hf2, hf5, hfz⟩ := ctx.item_fields ⟨k, hk⟩ hlt.le
    obtain ⟨hlo, hstep⟩ := rules.on_inner ⟨k, hk⟩ s hinv h2 hlt hsc hv' hin
    obtain ⟨hp, hft⟩ := pass3WriteInnerItem_spec ctx.univ_le ctx.val_lt.le hfr hwf_s hdesc_s
      h2 hlt hv' hsc hf0 hf2 (valOf ⟨k, hk⟩).isLt hf5 hfz hlo
    rw [ite_eq_right (by omega), ite_eq_left hlt']
    exact ⟨⟨fun _ => by omega, fun _ _ => hp, fun _ _ => by omega⟩,
      hft.mono le_rfl fun _ t => hstep t⟩
  · have hlc' : lc = P.depth := hlc
    obtain ⟨_, hf2, hf5, hfz⟩ := ctx.item_fields ⟨k, hk⟩ hlc.le
    have hq : it.f2 < P.quotUniv P.depth := hlc ▸ hf2
    obtain ⟨_, _, hsub0⟩ := ctx.leaf_init ⟨it.f3, hv'⟩ hin
    obtain ⟨sv, hacc, hsv0, hlo, hstep⟩ :=
      rules.on_leaf ⟨k, hk⟩ s hinv hlc hv' hk0 hq hcard hmem hin
    obtain ⟨hp, hft⟩ := pass3WriteLeafItem_spec ctx.univ_le ctx.val_lt hfr hwf_s hmm_s hv'
      (hsc ▸ Fin.isLt _) hcard hk0 hmem hq ((hsub_s ⟨it.f3, hv'⟩).trans hsub0) hacc hsv0
      hf5 hfz hlo
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlc']
    exact ⟨⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => hp⟩,
      hft.mono (by decide) fun _ t => hstep t⟩
  · have hlc' : lc = P.depth + 1 := hlc
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩,
      Memory.FramedTriple.pure (rules.on_skip ⟨k, hk⟩ s hinv hlc)⟩

/-- Paired `Pass3SubPre` and `Memory.FramedTriple` (`cost ≤ 48 + 76 * len`) four-branch
loop-induction rule for `pass3SubGenProg`. -/
theorem pass3Sub_of_rules
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (rules : Pass3SubStepRules h w base ℓ₀ u₁ len opMode u₀ scheme cnts valOf leafSet s₀ inv) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3SubArgs :=
      ⟨tl.fe, nodeSubEnvOf tl, workSubtreeItemsOffOf P, ℓ₀, u₁, len, opMode⟩
    Pass3SubPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3SubGenProg arg) (48 + 76 * len)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => inv len t := by
  intro P tl arg
  have hctx := canonical_preForest_ctx h ctx.univ_le
  have hw96 := (canonical_rootForestEnvValid (base := base) h ctx.univ_le ctx.val_lt.le
    ctx.frontier_le).w_ge
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  let loc : LevelDescLoc := ⟨(innerParamsOf tl).streamBase, (innerParamsOf tl).descBaseOff,
    (innerParamsOf tl).descFieldBits, (innerParamsOf tl).w, ℓ₀⟩
  obtain ⟨hdp, hd_raw⟩ := readDescCbbCap_spec (loc := loc) rfl hctx.fb_le_w ctx.desc_rep
    hctx.desc_le_fbo hctx.fit_fbo (canonical_forest_frontier ctx.frontier_le) ctx.lvl0_le
  obtain ⟨d0, s₁, hdr, hds, hd_ft, _, hd0e, hs₁e⟩ := hd_raw.exists_eq
  dsimp only [loc] at hdr hds
  have hqb : d0.idBits >>> 2 = P.idBits ℓ₀ / 4 := by
    rw [hd0e]
    dsimp only [loc]
    rw [ite_eq_left ctx.lvl0_pos, Nat.shiftRight_eq_div_pow]
  obtain ⟨hsafe, hloop⟩ := forRangeProg_framed (body := pass3SubStepProg)
    (bodySafe := Pass3SubStepPre) (c := 76) (S := p3s_reg h w base)
    (env := ⟨arg, P.idBits ℓ₀ / 4, valLowBitsOf h⟩) (n := len) (s := s₀) (Q := inv len)
    inv rules.init (fun _ hk _ hi _ => pass3SubStep_spec ctx rules hk hi) (fun _ hi _ => hi)
  have hlt_eq (hlt : tl.fe.valBits < tl.sp.memBits) : tl.fe.valBits = valLowBitsOf h :=
    (Nat.min_eq_left hlt.le).symm
  have hge_eq (hge : ¬ tl.fe.valBits < tl.sp.memBits) : tl.sp.memBits = valLowBitsOf h :=
    (Nat.min_eq_right (Nat.le_of_not_lt hge)).symm
  refine ⟨?_, ?_⟩
  · dsimp only [Pass3SubPre, arg, nodeSubEnvOf]
    rw [hdr, hds, hs₁e, hqb]
    exact ⟨show 2 < 2 ^ w by omega, hdp,
      fun hlt => by rwa [hlt_eq hlt], fun hge => by rwa [hge_eq hge]⟩
  · dsimp only [pass3SubGenProg, arg, nodeSubEnvOf]
    refine hd_ft.call_eq (c₂ := 76 * len) (Set.empty_subset _) ?_
    rw [hs₁e, pure_bind, hqb]
    by_cases hlt : tl.fe.valBits < tl.sp.memBits
    · rw [ite_eq_left hlt, hlt_eq hlt]
      exact hloop.mono le_rfl fun _ _ => id
    · rw [ite_eq_right hlt, hge_eq hlt]
      exact hloop.mono le_rfl fun _ _ => id

end StepRule

end Frames

private example :
    let s : Memory.State := ⟨fun _ => 0, 0⟩
    (CombineValPre 8 ⟨8, 0, 99, 42⟩ s ∧
      Memory.FramedTriple 8 s (combineValProg ⟨8, 0, 99, 42⟩) 0 ∅ fun r t => r = 42 ∧ t = s) ∧
    (CombineValPre 8 ⟨8, 8, 42, 0⟩ s ∧
      Memory.FramedTriple 8 s (combineValProg ⟨8, 8, 42, 0⟩) 0 ∅ fun r t => r = 42 ∧ t = s) ∧
    (CombineValPre 8 ⟨8, 3, 2, 5⟩ s ∧
      Memory.FramedTriple 8 s (combineValProg ⟨8, 3, 2, 5⟩) 0 ∅ fun r t => r = 42 ∧ t = s) :=
  ⟨combineVal_spec _ (by decide) (by decide) (by decide) (by decide) (by decide),
    combineVal_spec _ (by decide) (by decide) (by decide) (by decide) (by decide),
    combineVal_spec _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
