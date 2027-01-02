/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ScanAct
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

/-!
# Native Word-RAM Tests for `MinimapInit.ScanAct`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`clearSubActProg`, `setActBinsProg`, `setActBallsProg`, and `scanCircleNextProg` on
`U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`, certifying row clearing, active-bitmask
updates, native output register `y.regs (res 0) = 5` matching `DynamicMatching.roundMatchOpt`,
`y.mem ≠ x.mem` / `y ≠ x` on mutating routines, and sentinel `y.mem 80 = 42`.
-/

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Succinct
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

public section

/-- Concrete `MinimapElemEnv` fixture reusing `testInitEnv` (`idBits = 2, elemOff = 3200`). -/
abbrev testElemEnv : MinimapElemEnv :=
  { base := testInitEnv, idBits := 2, elemOff := 3200 }

/-- Concrete `MinimapScanEnv` fixture reusing `testElemEnv` (`schemeOff = 3584, actOff = 3300`). -/
abbrev testScanEnv : MinimapScanEnv :=
  { elem := testElemEnv, schemeOff := 3584, actOff := 3300 }

/-- Shared validity witness for `testScanEnv` at `X = 2, frontier = 90`. -/
theorem testScanValid : testScanEnv.Valid 2 90 where
  nLeaf_pos := by decide
  nLeaf_le_uLeaf := by decide
  spillRadix_eq := rfl
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subTabOff_eq := by decide
  two_nLeaf_lt_slotBits := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  two_mul_nLeaf_le_uLeaf := by decide
  chooseUn_eq := by decide
  chooseUn_lt_pow := by decide
  tables_choose_disjoint := by
    simp only [DisjointIntervals]
    decide
  writeEndBit_fits := by decide
  frontier_le := by decide
  uLeaf_le_pow_idBits := by decide
  idBits_le_w := by decide
  pow_elem_disjoint := by
    simp only [DisjointIntervals]
    decide
  choose_elem_disjoint := by
    simp only [DisjointIntervals]
    decide
  elemWriteEndBit_fits := by decide
  elemFrontier_le := by decide
  uLeaf_eq := by decide
  subEntry_lt_pow := by decide
  idBits_succ_le_w := by decide
  tables_act_disjoint := by
    simp only [DisjointIntervals]
    decide
  elem_act_disjoint := by
    simp only [DisjointIntervals]
    decide
  scanEndBit_fits := by decide
  scanFrontier_le := by decide

/-- Helper writing `n` contiguous `width`-bit values `f 0, ..., f (n - 1)` from `startBit`. -/
def writeSlice (base startBit width w : ℕ) (f : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    writeBitsAt base (startBit + k * width) width w (writeSlice base startBit width w f k mem) (f k)

/-- Reading index `i < n` back from `writeSlice` returns `f i`. -/
theorem readBitsAt_writeSlice_self {base startBit width w n i : ℕ} {f mem : ℕ → ℕ}
    (hw : 0 < w) (hf : ∀ j < n, f j < 2 ^ width) (hi : i < n) :
    readBitsAt base (startBit + i * width) width w (writeSlice base startBit width w f n mem) =
      f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [writeSlice]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have := Nat.succ_mul i width ▸ Nat.mul_le_mul_right width hlt
      rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hlt
    · exact readBitsAt_writeBitsAt_self base _ width w _ (hf i hi)

/-- `writeSlice` preserves `readBitsAt` on bit intervals disjoint from
`[startBit, startBit + n * width)`. -/
theorem readBitsAt_writeSlice_disjoint {base startBit width w n off k : ℕ}
    {f mem : ℕ → ℕ} (hw : 0 < w) (hd : off + k ≤ startBit ∨ startBit + n * width ≤ off) :
    readBitsAt base off k w (writeSlice base startBit width w f n mem) =
      readBitsAt base off k w mem := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeSlice]
    rw [Nat.succ_mul] at hd
    rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega)]
    exact ih (by omega)

/-- `writeSlice` preserves the `w`-bit word bound `mem a < 2 ^ w`. -/
theorem writeSlice_lt_two_pow {base startBit width w n : ℕ} {f mem : ℕ → ℕ}
    (hkw : width ≤ w) (hmem : ∀ a, mem a < 2 ^ w) (a : ℕ) :
    writeSlice base startBit width w f n mem a < 2 ^ w := by
  induction n generalizing a with
  | zero => exact hmem a
  | succ m ih => exact writeBitsAt_lt_two_pow hkw ih (f m) a

/-- `writeSlice` leaves addresses outside `[base, base + packedWords totalBits 1 w)` unchanged. -/
theorem writeSlice_outside {base startBit width w n totalBits a : ℕ}
    {f mem : ℕ → ℕ} (hw : 0 < w) (hw0 : 0 < width) (hbd : startBit + n * width ≤ totalBits)
    (ha : ¬(base ≤ a ∧ a < base + packedWords totalBits 1 w)) :
    writeSlice base startBit width w f n mem a = mem a := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeSlice]
    rw [Nat.succ_mul] at hbd
    rw [writeBitsAt_outside hw (by omega : startBit + m * width < totalBits) _ _ ha]
    exact ih (by omega)

private theorem not_mem_scanWriteRegion_80 : (80 : ℕ) ∉ testScanEnv.writeRegion := by
  have hwr : packedWords testScanEnv.writeEndBit 1 64 < 75 := by decide
  intro h
  change 80 ∈ Set.Ico 5 (5 + packedWords testScanEnv.writeEndBit 1 64) at h
  rw [Set.mem_Ico] at h
  omega

/-- Expected `elemTab` entry `(k / 2, k % 2)` for `U' = 4, n' = 2`. -/
@[expose] noncomputable def elemEntryVal (k : ℕ) : ℕ :=
  if h : k / 2 < 6 then
    let si : Fin 6 := ⟨k / 2, h⟩
    let S := (Cslib.BitString.subsetEquiv 4 2).symm si
    (S.val.orderEmbOfFin S.property ⟨k % 2, Nat.mod_lt k (by decide)⟩).val
  else 0

/-- `elemEntryVal k` fits strictly in `2` bits. -/
theorem elemEntryVal_lt (k : ℕ) : elemEntryVal k < 2 ^ 2 := by
  dsimp only [elemEntryVal]
  split_ifs with hk
  · exact ((Cslib.BitString.subsetEquiv 4 2).symm ⟨k / 2, hk⟩).val.orderEmbOfFin _
      ⟨k % 2, Nat.mod_lt k (by decide)⟩ |>.isLt
  · decide

/-- Base memory holding sentinel word `42` at address `80` and `0` elsewhere. -/
@[expose] def baseSentinelMem : ℕ → ℕ := fun a => if a = 80 then 42 else 0

private noncomputable def scanMem0 : ℕ → ℕ :=
  writeSlice 5 3584 3 64 (fun j => j % 6) 24
    (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem)

private theorem scanMem0_wf : Memory.WellFormed 64 ⟨scanMem0, 90⟩ where
  frontier_fits := by decide
  mem_fits a := writeSlice_lt_two_pow (by decide)
    (writeSlice_lt_two_pow (by decide) (fun _ => by
      dsimp only [baseSentinelMem]
      split_ifs
      all_goals decide)) a

private theorem scanMem0_80 : scanMem0 80 = 42 := by
  dsimp only [scanMem0]
  rw [writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem scanMem0_elemTabRep : ElemTabRep testScanEnv.elem scanMem0 := by
  intro si r
  have hch :
      testScanEnv.elem.base.ctx.env.uLeaf.choose testScanEnv.elem.base.ctx.env.nLeaf = 6 := by
    decide
  have hsi : si.val < 6 := hch ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  have hlt : si.val * 2 + r.val < 12 := by omega
  dsimp only [scanMem0]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) hlt]
  have hdiv : (si.val * 2 + r.val) / 2 = si.val := by omega
  have hmod : (si.val * 2 + r.val) % 2 = r.val := by omega
  dsimp only [elemEntryVal]
  simp only [hdiv, hmod, hsi, ↓reduceDIte]
  rfl

private theorem baseSentinelMem_read_zero {off k : ℕ} (h51 : 5 + off / 64 = 56) :
    readBitsAt 5 off k 64 baseSentinelMem = 0 := by
  dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
  rw [h51]
  simp only [show (56 : ℕ) ≠ 80 by decide, show (56 : ℕ) + 1 ≠ 80 by decide, ↓reduceIte,
    Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

private theorem scanMem0_act_zero (u : ℕ) (hu : u < 4) :
    readBitsAt 5 (3300 + u) 1 64 scanMem0 = 0 := by
  dsimp only [scanMem0]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega))]
  exact baseSentinelMem_read_zero (by omega)

private def dirtyActMem : ℕ → ℕ :=
  writeBitsAt 5 3300 1 64 (writeBitsAt 5 248 8 64 baseSentinelMem 1) 1

private theorem dirtyActMem_wf : Memory.WellFormed 64 ⟨dirtyActMem, 90⟩ := by
  have h0 : Memory.WellFormed 64 ⟨baseSentinelMem, 90⟩ :=
    ⟨by decide, fun _ => by
      dsimp only [baseSentinelMem]
      split_ifs
      all_goals decide⟩
  dsimp only [dirtyActMem]
  exact (h0.writeBitsAt (base := 5) (bitPos := 248) (k := 8) (by decide) 1).writeBitsAt
    (base := 5) (bitPos := 3300) (k := 1) (by decide) 1

private theorem dirtyActMem_80 : dirtyActMem 80 = 42 := by
  dsimp only [dirtyActMem]
  rw [writeBitsAt_outside (totalBits := 3306) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 256) (by decide) (by decide) _ _ (by decide)]
  decide

private theorem testScanEnv_fits :
    ∀ i, Fits testScanEnv.elem.base.ctx.env.w (WordEncoding.encode testScanEnv i) := by
  intro i
  fin_cases i
  all_goals decide

/-- Product `Fits` helper lifting component word bounds across `WordEncoding (α × β)`. -/
theorem fits_prod {α β : Type} [WordEncoding α] [WordEncoding β] {w : ℕ}
    {a : α} {b : β}
    (ha : ∀ i, Fits w (WordEncoding.encode a i))
    (hb : ∀ j, Fits w (WordEncoding.encode b j)) :
    ∀ k, Fits w (WordEncoding.encode (a, b) k) :=
  Fin.addCases
    (fun i => by simpa [WordEncoding.encode, Fin.appendEquiv] using ha i)
    (fun j => by simpa [WordEncoding.encode, Fin.appendEquiv] using hb j)

/-- Word-width `Fits` helper for a single `ℕ` register value. -/
theorem fits_nat {w n : ℕ} (hn : n < 2 ^ w := by decide) :
    ∀ i, Fits w (WordEncoding.encode n i) :=
  Fin.forall_fin_one.mpr hn

end

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test for `clearSubActProg`, verifying zeroing of
`subTab[0]` and `act[0..4)`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`. -/
private theorem test_native_clearSubAct :
    let env := testScanEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 21 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (env, 0) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (clearSubActProg (env, 0)) s₀ + 1)) ∧
      (∀ u < 4, readBitsAt 5 (248 + u * 8) 8 64 y.mem = 0) ∧
      (∀ u < 4, readBitsAt 5 (3300 + u) 1 64 y.mem = 0) ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := clearSubActProg_ft (X := 2) (subIdx := 0) (env := testScanEnv)
    (s := ⟨dirtyActMem, 90⟩) testScanValid dirtyActMem_wf (by decide)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_clearSubAct.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testScanEnv.elem.base.ctx.env.w
    (testScanEnv, 0) ⟨dirtyActMem, 90⟩
    (fits_prod testScanEnv_fits (fits_nat (by decide)))
    dirtyActMem_wf ⟨2, rfl, testScanValid, dirtyActMem_wf, by decide⟩ hft.validHistory
  have hw_eq : testScanEnv.elem.base.ctx.env.w = 64 := rfl
  rw [hw_eq] at hex
  have hmy := congrArg Memory.State.mem hm
  have ⟨_, _, hsub0, hact0, _⟩ := hft.post
  have hsub_y : ∀ u < 4, readBitsAt 5 (248 + u * 8) 8 64 y.mem = 0 := fun u hu => by
    have hs := (congrArg (fun m => readBitsAt _ _ _ _ m) hmy).trans (hsub0 u hu)
    dsimp only [testScanEnv, testElemEnv, testInitEnv, testInitMm] at hs
    rw [Nat.zero_mul, Nat.zero_add] at hs
    exact hs
  have hact_y : ∀ u < 4, readBitsAt 5 (3300 + u) 1 64 y.mem = 0 := fun u hu => by
    have ha := (congrArg (fun m => readBitsAt _ _ _ _ m) hmy).trans (hact0 u hu)
    dsimp only [testScanEnv, testElemEnv, testInitEnv, testInitMm] at ha
    exact ha
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = dirtyActMem := heq.trans (congrArg Memory.State.mem hms)
    have h0 := (hact_y 0 (by decide)).symm.trans
      (congrArg (fun m => readBitsAt 5 (3300 + 0) 1 64 m) hmeq)
    have hd : readBitsAt 5 (3300 + 0) 1 64 dirtyActMem = 1 :=
      readBitsAt_writeBitsAt_self 5 3300 1 64 _ (by decide)
    omega
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans
      ((hft.modifies.2 80 (by decide) not_mem_scanWriteRegion_80).trans dirtyActMem_80)
  exact ⟨⟨dirtyActMem, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    hsub_y, hact_y, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test for `setActBinsProg`, setting `act[4..6) = 1`
and verifying `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`. -/
private theorem test_native_setActBins :
    let env := testScanEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 20 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode env ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (setActBinsProg env) s₀ + 1)) ∧
      (∀ b < 2, readBitsAt 5 (3300 + 4 + b) 1 64 y.mem = 1) ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := setActBinsProg_ft (X := 2) (env := testScanEnv) (s := ⟨scanMem0, 90⟩)
    testScanValid scanMem0_wf
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_setActBins.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testScanEnv.elem.base.ctx.env.w
    testScanEnv ⟨scanMem0, 90⟩ testScanEnv_fits
    scanMem0_wf ⟨2, rfl, testScanValid, scanMem0_wf⟩ hft.validHistory
  have hw_eq : testScanEnv.elem.base.ctx.env.w = 64 := rfl
  rw [hw_eq] at hex
  have hmy : y.mem = ((Memory.spec testScanEnv.elem.base.ctx.env.w).clientState ⟨scanMem0, 90⟩
      (setActBinsProg testScanEnv)).mem :=
    congrArg Memory.State.mem hm
  have ⟨_, _, hbins, _⟩ := hft.post
  have hbins_y : ∀ b < 2, readBitsAt 5 (3300 + 4 + b) 1 64 y.mem = 1 := fun b hb => by
    have hb1 := (congrArg (fun m => readBitsAt _ _ _ _ m) hmy).trans (hbins b hb)
    dsimp only [testScanEnv, testElemEnv, testInitEnv, testInitMm] at hb1
    exact hb1
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = scanMem0 := heq.trans (congrArg Memory.State.mem hms)
    have h1 := (hbins_y 0 (by decide)).symm.trans
      (congrArg (fun m => readBitsAt 5 (3300 + 4 + 0) 1 64 m) hmeq)
    have h0 : readBitsAt 5 (3300 + 4 + 0) 1 64 scanMem0 = 0 := by
      dsimp only [scanMem0]
      rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
      exact baseSentinelMem_read_zero (by decide)
    omega
  have h80 : y.mem 80 = 42 := by
    rw [congrFun hmy 80, hft.modifies.2 80 (by decide) not_mem_scanWriteRegion_80]
    dsimp only
    exact scanMem0_80
  exact ⟨⟨scanMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    hbins_y, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test for `setActBallsProg`, marking subset `0` from
`ElemTabRep` into `act[0..4)` and verifying `y.mem ≠ x.mem`, `y ≠ x`, and `y.mem 80 = 42`. -/
private theorem test_native_setActBalls :
    let env := testScanEnv
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 21 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (env, 0) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (setActBallsProg (env, 0)) s₀ + 1)) ∧
      (∀ u : Fin 4, readBitsAt 5 (3300 + u.val) 1 64 y.mem = if u ∈ S₀.val then 1 else 0) ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := setActBallsProg_ft (X := 2) (subIdx := 0) (env := testScanEnv)
    (s := ⟨scanMem0, 90⟩) testScanValid scanMem0_wf (by decide) scanMem0_elemTabRep
    scanMem0_act_zero
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_setActBalls.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testScanEnv.elem.base.ctx.env.w
    (testScanEnv, 0) ⟨scanMem0, 90⟩
    (fits_prod testScanEnv_fits (fits_nat (by decide)))
    scanMem0_wf ⟨2, rfl, testScanValid, scanMem0_wf, by decide, scanMem0_elemTabRep,
      scanMem0_act_zero⟩
    hft.validHistory
  have hw_eq : testScanEnv.elem.base.ctx.env.w = 64 := rfl
  rw [hw_eq] at hex
  have hmy : y.mem = ((Memory.spec testScanEnv.elem.base.ctx.env.w).clientState ⟨scanMem0, 90⟩
      (setActBallsProg (testScanEnv, 0))).mem :=
    congrArg Memory.State.mem hm
  have ⟨_, _, hballs, _⟩ := hft.post
  have hballs_y : ∀ u : Fin 4, readBitsAt 5 (3300 + u.val) 1 64 y.mem =
      if u ∈ ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).val then 1 else 0 := by
    intro u
    have hb := (congrArg (fun m => readBitsAt _ _ _ _ m) hmy).trans (hballs u)
    dsimp only [testScanEnv, testElemEnv, testInitEnv, testInitMm] at hb
    exact hb
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = scanMem0 := heq.trans (congrArg Memory.State.mem hms)
    set S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let u₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
    have hu_mem : u₀ ∈ S₀.val := S₀.val.orderEmbOfFin_mem S₀.property ⟨0, by decide⟩
    have h1 := (hballs_y u₀).symm.trans
      (congrArg (fun m => readBitsAt 5 (3300 + u₀.val) 1 64 m) hmeq)
    simp only [hu_mem, ↓reduceIte, scanMem0_act_zero u₀.val u₀.isLt] at h1
    omega
  have h80 : y.mem 80 = 42 := by
    rw [congrFun hmy 80, hft.modifies.2 80 (by decide) not_mem_scanWriteRegion_80]
    dsimp only
    exact scanMem0_80
  exact ⟨⟨scanMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    hballs_y, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

private noncomputable def scanCircleMem : ℕ → ℕ :=
  writeBitsAt 5 3305 1 64 (writeBitsAt 5 3301 1 64 scanMem0 1) 1

private theorem scanCircleMem_wf : Memory.WellFormed 64 ⟨scanCircleMem, 90⟩ where
  frontier_fits := by decide
  mem_fits a := by
    dsimp only [scanCircleMem]
    exact writeBitsAt_lt_two_pow (base := 5) (bitPos := 3305) (k := 1) (w := 64) (by decide)
      (writeBitsAt_lt_two_pow (base := 5) (bitPos := 3301) (k := 1) (w := 64) (by decide)
        scanMem0_wf.mem_fits 1) 1 a

private theorem scanCircleMem_actA (u : Fin 4) :
    readBitsAt 5 (3300 + u.val) 1 64 scanCircleMem =
      if u ∈ ({1} : Finset (Fin 4)) then 1 else 0 := by
  dsimp only [scanCircleMem]
  fin_cases u
  all_goals dsimp only
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide))]
    exact scanMem0_act_zero 0 (by decide)
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)]
    decide
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide))]
    exact scanMem0_act_zero 2 (by decide)
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide))]
    exact scanMem0_act_zero 3 (by decide)

private theorem scanCircleMem_actB (b : Fin 2) :
    readBitsAt 5 (3300 + 4 + b.val) 1 64 scanCircleMem =
      if b ∈ ({1} : Finset (Fin 2)) then 1 else 0 := by
  dsimp only [scanCircleMem]
  fin_cases b
  all_goals dsimp only
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide))]
    dsimp only [scanMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
    exact baseSentinelMem_read_zero (by decide)
  · rw [show (3300 : ℕ) + 4 + (⟨1, by decide⟩ : Fin 2).val = 3305 by decide,
      readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)]
    decide

private theorem scanCircleMem_perm (z : Fin 6) :
    readBitsAt 5 (3584 + z.val * 3) 3 64 scanCircleMem = ((Equiv.refl (Fin 6)) z).val := by
  have hz : z.val < 6 := z.isLt
  dsimp only [scanCircleMem, scanMem0]
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_self (by decide)
      (fun j _ => (Nat.mod_lt j (by decide)).trans (by decide)) (by omega : z.val < 24)]
  exact Nat.mod_eq_of_lt hz

private theorem scanCircleMem_roundMatch :
    DynamicMatching.roundMatchOpt (Equiv.refl (Fin 6))
      ({1} : Finset (Fin 4)) ({1} : Finset (Fin 2)) 1 = some 1 := by
  rw [DynamicMatching.roundMatchOpt_eq_some_iff]
  refine ⟨by decide, by decide, .inl ⟨by decide, fun z hz hlt => ?_⟩⟩
  rcases hz with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
  · simp only [Finset.mem_singleton] at ha'
    subst ha'
    exact absurd hlt (lt_irrefl _)
  · simp only [Finset.mem_singleton] at hb'
    subst hb'
    exact le_rfl

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test for `scanCircleNextProg` on `roundIdx = 0`,
`pa = 1` with `act = {1, 5}`, certifying `y.regs (res 0) = 5`, `y.mem = x.mem`, and
`y.mem 80 = 42`. -/
private theorem test_native_scanCircleNext :
    let env := testScanEnv
    let perm₀ : DynamicMatching.RoundPerm 4 2 := Equiv.refl (Fin 6)
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 22 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (env, 0, 1) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (scanCircleNextProg (env, 0, 1)) s₀ + 1)) ∧
      y.regs (res 0) = 5 ∧
      some (⟨5 - 4, by decide⟩ : Fin 2) =
        DynamicMatching.roundMatchOpt perm₀ ({1} : Finset (Fin 4)) ({1} : Finset (Fin 2)) 1 ∧
      y.mem = x.mem ∧ y.mem 80 = 42 := by
  have hft := scanCircleNextProg_ft (X := 2) (roundIdx := 0) (pa := 1) (env := testScanEnv)
    (s := ⟨scanCircleMem, 90⟩) testScanValid (by decide) (by decide)
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_scanCircleNext.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, hres⟩ := hrun testScanEnv.elem.base.ctx.env.w
    (testScanEnv, 0, 1) ⟨scanCircleMem, 90⟩ (fun i => by
      fin_cases i
      all_goals decide)
    scanCircleMem_wf
    ⟨2, rfl, testScanValid, by decide, by decide⟩ hft.validHistory
  have hw_eq : testScanEnv.elem.base.ctx.env.w = 64 := rfl
  rw [hw_eq] at hex
  have hmy : y.mem = scanCircleMem := congrArg Memory.State.mem (hm.trans hft.post.2)
  have hsp := scanCircleStepPure_spec (Equiv.refl (Fin 6)) {1} {1} 1 (by decide)
    (fun z => readBitsAt 5 (3300 + z) 1 64 scanCircleMem)
    (fun z => readBitsAt 5 (3584 + z * 3) 3 64 scanCircleMem)
    (round_act_mem_iff (U' := 4) (n' := 2) {1} {1}
      (act := fun z => readBitsAt 5 (3300 + z) 1 64 scanCircleMem)
      scanCircleMem_actA fun (b : Fin 2) => by
        rw [← Nat.add_assoc]
        exact scanCircleMem_actB b) scanCircleMem_perm
  rw [scanCircleMem_roundMatch] at hsp
  dsimp only at hsp
  have hcong : ∀ (actF permF : ℕ → ℕ),
      scanCircleNextIdx ((scanCircleStepPure actF permF
        ↑((Equiv.refl (Fin 6)) (Fin.castAdd 2 1)))^[4 + 2] ⟨0, 0, 4 + 2, 0, 4 + 2, 0⟩) =
      scanCircleNextIdx ((scanCircleStepPure actF permF 1)^[6] ⟨0, 0, 6, 0, 6, 0⟩) :=
    fun _ _ => rfl
  have hnz_eq : scanCircleNextIdx
      ((scanCircleStepPure (fun z => readBitsAt 5 (3300 + z) 1 64 scanCircleMem)
        (fun z => readBitsAt 5 (3584 + z * 3) 3 64 scanCircleMem) 1)^[6]
        ⟨0, 0, 6, 0, 6, 0⟩) = 5 := by
    split_ifs at hsp with hge
    have h5 := congrArg Fin.val (Option.some.inj hsp)
    dsimp only at h5
    rw [hcong _ _] at h5
    omega
  have hreg0 : y.regs (res 0) = 5 := by
    have h0 := hres 0
    have hpost1 : (Memory.spec 64).clientResult ⟨scanCircleMem, 90⟩
        (scanCircleNextProg (testScanEnv, 0, 1)) = 5 := by
      have hp := hft.post.1
      dsimp only [testScanEnv, testElemEnv, testInitEnv, testInitMm] at hp
      simp only [Nat.zero_mul, Nat.zero_add] at hp
      rw [show (2 : ℕ) + 1 = 3 from rfl, show (4 : ℕ) + 2 = 6 from rfl] at hp
      exact hp.trans hnz_eq
    change y.regs (res 0) = WordEncoding.encode ((Memory.spec 64).clientResult ⟨scanCircleMem, 90⟩
      (scanCircleNextProg (testScanEnv, 0, 1))) 0 at h0
    rw [hpost1] at h0
    exact h0
  have h80 : y.mem 80 = 42 := by
    rw [hmy]
    dsimp only [scanCircleMem]
    rw [writeBitsAt_outside (totalBits := 3306) (by decide) (by decide) _ _ (by decide),
      writeBitsAt_outside (totalBits := 3302) (by decide) (by decide) _ _ (by decide)]
    exact scanMem0_80
  exact ⟨⟨scanCircleMem, 90⟩, r, C, frontier, src, res, c, x, y, hnw, hsrc, hms, hex,
    hreg0, scanCircleMem_roundMatch.symm, hmy.trans (congrArg Memory.State.mem hms).symm, h80⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct
