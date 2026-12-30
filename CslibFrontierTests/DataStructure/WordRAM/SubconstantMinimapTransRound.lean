/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransBuild
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.TransRound`, `TransEmit`, and `TransBuild`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`transRunRoundLoopProg` (at `row = 0`), `transEmitRowProg` (at canonical row
`transRow testBaseEnv 0 1 1 = 5`), and `initMinimapTablesGenProg` on `U' = 4, n' = 2, idBits = 2,
chooseUn = 6, X = 2`, certifying nonzero writes, `0 < out.1`, the concrete micro-op write in
`relocTab[5, 0]`, `RowTransRep` via `rowTransRep_of_emit` and `RowTransRep.congr`, full
`MinimapTablesRep` / `MinimapTransRep` / `ChooseTabRep` with nonzero `transSub[1]`,
`y.mem ≠ x.mem`, `y ≠ x`, and `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransRound

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Bitstream SchemeSampler LeafMinimap LeafMinimapReplace
open Cslib.DataStructure.Succinct
open CslibFrontierTests.DataStructure.WordRAM KickTreeTestSupport SubconstantMinimapPowChoose
open SubconstantMinimapScanAct

private abbrev testBaseEnv : MinimapBaseSubEnv := { scan := testScanEnv, bufOff := 3400 }

private theorem dj {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a := by decide) :
    DisjointIntervals a b c d := h

private theorem testBaseValid : testBaseEnv.Valid 2 90 :=
  { toScanValid := testScanValid
    scheme_tables_disjoint := dj, scheme_choose_disjoint := dj, scheme_elem_disjoint := dj,
    scheme_act_disjoint := dj, scheme_buf_disjoint := dj, tables_elem_disjoint := dj,
    tables_buf_disjoint := dj, choose_act_disjoint := dj, choose_buf_disjoint := dj,
    elem_buf_disjoint := dj, act_buf_disjoint := dj,
    baseEndBit_fits := by decide, baseFrontier_le := by decide }

private theorem not_mem_baseWriteRegion_80 : (80 : ℕ) ∉ testBaseEnv.writeRegion := fun h =>
  absurd (Set.mem_Ico.mp (show (80 : ℕ) ∈ Set.Ico _ _ from h)).2 (by decide)

private noncomputable def roundMem0 : ℕ → ℕ :=
  writeSlice 5 3303 1 64 (fun _ => 1) 3
    (writeBitsAt 5 3301 1 64
      (writeSlice 5 3584 3 64 (fun j => j % 6) 24
        (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem)) 1)

private theorem roundMem0_wf : Memory.WellFormed 64 ⟨roundMem0, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a =>
    writeSlice_lt_two_pow (by decide) (fun b =>
      writeBitsAt_lt_two_pow (by decide)
        (writeSlice_lt_two_pow (by decide) (writeSlice_lt_two_pow (by decide) (fun x =>
          if h : x = 80 then h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64)
          else by simp [baseSentinelMem, h]))) 1 b) a⟩

private theorem roundMem0_80 : roundMem0 80 = 42 := by
  dsimp only [roundMem0]
  rw [writeSlice_outside (totalBits := 3306) (by decide) (by decide) (by decide) (by decide),
    writeBitsAt_outside (totalBits := 3302) (by decide) (by decide) _ _ (by decide),
    writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem elemTabRep_of_memReads {mem : ℕ → ℕ}
    (hmem : ∀ j < 12, readBitsAt 5 (3200 + j * 2) 2 64 mem = elemEntryVal j) :
    ElemTabRep testBaseEnv.scan.elem mem := fun si r => by
  have hch : testScanEnv.elem.base.ctx.env.uLeaf.choose testScanEnv.elem.base.ctx.env.nLeaf = 6 :=
    by decide
  have hsi : si.val < 6 := hch ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  have hlt : si.val * 2 + r.val < 12 := by omega
  have hdiv : (si.val * 2 + r.val) / 2 = si.val := by omega
  have hmod : (si.val * 2 + r.val) % 2 = r.val := by omega
  have h := hmem (si.val * 2 + r.val) hlt
  dsimp only [elemEntryVal] at h
  simp only [hdiv, hmod, hsi, ↓reduceDIte] at h
  dsimp only [testBaseEnv, testScanEnv, testElemEnv]
  exact h

private theorem roundMem0_elem : ElemTabRep testBaseEnv.scan.elem roundMem0 :=
  elemTabRep_of_memReads fun j hj => by
    dsimp only [roundMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeSlice_self (by decide) (fun k _ => elemEntryVal_lt k) hj]

private theorem roundMem0_sch (i : Fin testBaseEnv.mm.uLeaf) :
    IsPermSlice testBaseEnv.mm.streamBase
      (testBaseEnv.schemeOff + i.val * ((testBaseEnv.mm.uLeaf + testBaseEnv.mm.nLeaf) *
        (testBaseEnv.idBits + 1))) (testBaseEnv.idBits + 1) testBaseEnv.mm.w
      (testBaseEnv.mm.uLeaf + testBaseEnv.mm.nLeaf) (Equiv.refl (Fin 6)) roundMem0 := by
  intro z
  dsimp only [roundMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
    MinimapBaseSubEnv.mm, MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits] at *
  have hi : i.val < 4 := i.isLt
  have hz : z.val < 6 := z.isLt
  have hlt : i.val * 6 + z.val < 24 := by omega
  have hmod : (i.val * 6 + z.val) % 6 = z.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt z.isLt
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    show 3584 + i.val * ((4 + 2) * (2 + 1)) + z.val * (2 + 1) =
      3584 + (i.val * 6 + z.val) * 3 by omega,
    readBitsAt_writeSlice_self (by decide)
      (fun j _ => (Nat.mod_lt j (by decide)).trans (by decide)) hlt, hmod]
  rfl

private theorem roundMem0_act0 (off : ℕ) (ho : off = 3300 ∨ off = 3302) :
    readBitsAt 5 off 1 64 roundMem0 = 0 := by
  dsimp only [roundMem0]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (by
      rcases ho with rfl | rfl
      all_goals decide),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega))]
  rcases ho with rfl | rfl
  all_goals
    dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
    decide

private theorem roundMem0_actA (u : Fin 4) :
    readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.actOff + u.val) 1 testBaseEnv.mm.w
      roundMem0 = if u ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0 := by
  fin_cases u
  · exact roundMem0_act0 3300 (Or.inl rfl)
  · dsimp only [roundMem0, testBaseEnv, testScanEnv]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)]
    decide
  · exact roundMem0_act0 3302 (Or.inr rfl)
  · dsimp only [roundMem0, testBaseEnv, testScanEnv, MinimapBaseSubEnv.actOff]
    rw [show (3300 : ℕ) + 3 = 3303 + 0 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]
    decide

private theorem roundMem0_actB (b : Fin 2) :
    readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.actOff + testBaseEnv.mm.uLeaf + b.val) 1
      testBaseEnv.mm.w roundMem0 = 1 := by
  fin_cases b
  all_goals
    dsimp only [roundMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
      MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.mm]
  · rw [show (3300 : ℕ) + 4 + 0 = 3303 + 1 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]
  · rw [show (3300 : ℕ) + 4 + 1 = 3303 + 2 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]

private theorem roundMem0_reloc_zero (j : ℕ) (hj : j = 1208 ∨ j = 1218) :
    readBitsAt 5 j 4 64 roundMem0 = 0 := by
  rcases hj with rfl | rfl
  all_goals
    dsimp only [roundMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))]
    dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
    decide

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testRowArgs_fits :
    ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs) i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testRoundInput_fits :
    ∀ i, Fits testBaseEnv.mm.w
      (WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) i) :=
  fits_prod (fits_prod (fits_prod testBaseEnv_fits testRowArgs_fits) fits_nat) fits_nat

private theorem test_S0_props :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
    S₀.val = {2, 3} ∧ a₀ = 2 ∧ S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ = 3 ∧
      insert (1 : Fin 4) (S₀.val.erase a₀) = {1, 3} ∧ (1 : Fin 4) ∉ S₀.val.erase a₀ := by
  intro S₀ a₀
  have hS0 : S₀.val = ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val
    ((Cslib.BitString.subsetEquiv 4 2).symm_apply_eq.mpr (Fin.ext
      ((Cslib.BitString.val_subsetEquiv ⟨{2, 3}, by decide⟩).trans (by decide)).symm))
  have ha0_mem : a₀ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨0, by decide⟩
  have ha1_mem : S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨1, by decide⟩
  have hlt01 : a₀ < S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ :=
    (S₀.val.orderEmbOfFin S₀.property).strictMono (by decide : (0 : Fin 2) < 1)
  have hx01 : a₀ = (2 : Fin 4) ∧ S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ = (3 : Fin 4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
      at ha0_mem ha1_mem hlt01 ⊢
    omega
  have hS'_eq : insert (1 : Fin 4) (S₀.val.erase a₀) = {1, 3} := by
    rw [hS0, hx01.1]
    decide
  have hxn : (1 : Fin 4) ∉ S₀.val.erase a₀ := by
    rw [hS0, hx01.1]
    decide
  exact ⟨hS0, hx01.1, hx01.2, hS'_eq, hxn⟩

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `transRunRoundLoopProg` on
`testBaseEnv` with `(subIdx = 0, rOld = 0, xNew = 1, row = 0)`, certifying nonzero `relocTab`
writes, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_transRunRoundLoop :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 27 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src =
        WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (transRunRoundLoopProg
        (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4)) s₀ + 1)) ∧
      (readBitsAt 5 1208 4 64 y.mem ≠ 0 ∨ readBitsAt 5 1218 4 64 y.mem ≠ 0) ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let S₀ : { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
    (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm ⟨0, by decide⟩
  let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
  obtain ⟨_, _, _, hS'_eq, hxn⟩ := test_S0_props
  have hft := transRunRoundLoopProg_ft (X := 2) (subIdx := 0) (row := 0) (env := testBaseEnv)
    (scheme := fun _ => Equiv.refl (Fin 6)) (rOld := ⟨0, by decide⟩) (xNew := ⟨1, by decide⟩)
    (s := ⟨roundMem0, 90⟩) testBaseValid roundMem0_wf (by decide) (by decide) roundMem0_elem
    roundMem0_sch hxn (fun u => hS'_eq ▸ roundMem0_actA u) roundMem0_actB
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_transRunRoundLoop.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w
    (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) ⟨roundMem0, 90⟩ testRoundInput_fits
    roundMem0_wf hft.1 hft.2.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨roundMem0, 90⟩
      (transRunRoundLoopProg (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hrel, _⟩ := hft.2.post
  have hr0 := congrArg (readBitsAt 5 1208 4 64 ·) hmy |>.trans (hrel ⟨0, by decide⟩)
  have hr1 := congrArg (readBitsAt 5 1218 4 64 ·) hmy |>.trans (hrel ⟨1, by decide⟩)
  have hne : DynamicMatching.matching (fun _ : Fin 4 => Equiv.refl (Fin 6))
      (insert (1 : Fin 4) (S₀.val.erase a₀)) (sPrime_card_eq S₀.property ⟨0, by decide⟩ hxn).le
      (sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn ⟨0, by decide⟩) ≠
      DynamicMatching.matching (fun _ : Fin 4 => Equiv.refl (Fin 6))
      (insert (1 : Fin 4) (S₀.val.erase a₀)) (sPrime_card_eq S₀.property ⟨0, by decide⟩ hxn).le
      (sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn ⟨1, by decide⟩) :=
    (DynamicMatching.matching _ _ _).injective.ne
      ((sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn).injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have hnz : readBitsAt 5 1208 4 64 y.mem ≠ 0 ∨ readBitsAt 5 1218 4 64 y.mem ≠ 0 := by
    by_cases h0 : readBitsAt 5 1208 4 64 y.mem = 0
    · refine Or.inr fun h1 => hne (Fin.ext ?_)
      exact (hr0.symm.trans h0).trans (hr1.symm.trans h1).symm
    · exact Or.inl h0
  have hmn : y.mem ≠ x.mem := fun heq => hnz.elim
    (fun h => h ((congrArg (readBitsAt 5 1208 4 64 ·)
      (heq.trans (congrArg Memory.State.mem hms))).trans (roundMem0_reloc_zero 1208 (Or.inl rfl))))
    (fun h => h ((congrArg (readBitsAt 5 1218 4 64 ·)
      (heq.trans (congrArg Memory.State.mem hms))).trans (roundMem0_reloc_zero 1218 (Or.inr rfl))))
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans
      ((hft.2.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans roundMem0_80)
  exact ⟨⟨roundMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hnz, hmn,
    fun heq => hmn (congrArg Data.mem heq), h80⟩

private abbrev testScheme : DynamicMatching.Scheme 4 2 := fun _ => Equiv.refl (Fin 6)

private noncomputable def subTabEntry (si : Fin (Nat.choose 4 2)) (u : Fin 4) : ℕ :=
  let S := (Cslib.BitString.subsetEquiv 4 2).symm si
  if hu : u ∈ S.val then
    1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
      2 * (DynamicMatching.matching testScheme S.val S.property.le ⟨u, hu⟩).val
  else 0

private noncomputable def subTabVal (j : ℕ) : ℕ :=
  if hj : j < 24 then
    subTabEntry ⟨j / 4, Nat.div_lt_of_lt_mul hj⟩ ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  else 0

private theorem subTabVal_lt (j : ℕ) : subTabVal j < 2 ^ 8 := by
  dsimp only [subTabVal]
  split_ifs with hj
  · dsimp only [subTabEntry]
    split_ifs with hu
    · exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (Nat.le_pred_of_lt (Fin.isLt _)) 1)
        (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt (Fin.isLt _)))) (by decide)
    · decide
  · decide

private theorem powKVal_lt (r : ℕ) (hr : r < 3) : testInitMm.spillRadix ^ r < 2 ^ 16 := by
  interval_cases r <;> decide

private theorem test_S1_props :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let a₁ := S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩
    (2 : Fin 4) ∈ S₀.val.erase a₁ ∧ insert (1 : Fin 4) (S₀.val.erase a₁) = {1, 2} ∧
      (1 : Fin 4) ∉ S₀.val.erase a₁ := by
  intro S₀ a₁
  have her : S₀.val.erase a₁ = ({2} : Finset (Fin 4)) := by
    rw [show a₁ = 3 from test_S0_props.2.2.1, test_S0_props.1]
    decide
  rw [her]
  exact ⟨by decide, by decide, by decide⟩

private noncomputable abbrev sPrime1 : { S : Finset (Fin 4) // S.card = 2 } :=
  let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
  ⟨insert (1 : Fin 4) (S₀.val.erase (S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩)),
    test_S1_props.2.1 ▸ (by decide : ({1, 2} : Finset (Fin 4)).card = 2)⟩

private theorem test_1_mem_sPrime1 : (1 : Fin 4) ∈ sPrime1.val := by
  rw [show sPrime1.val = ({1, 2} : Finset (Fin 4)) from test_S1_props.2.1]
  decide

private noncomputable def relocSlot5 (r : Fin 2) : ℕ :=
  (DynamicMatching.matching testScheme sPrime1.val sPrime1.property.le
    ⟨if r = 0 then (2 : Fin 4) else (1 : Fin 4), by
      have hset : sPrime1.val = ({1, 2} : Finset (Fin 4)) := test_S1_props.2.1
      rw [hset]
      fin_cases r <;> decide⟩).val

private noncomputable def emitMem0 : ℕ → ℕ :=
  writeBitsAt 5 1418 4 64
    (writeBitsAt 5 1408 4 64
      (writeSlice 5 3200 2 64 elemEntryVal 12
        (writeSlice 5 248 8 64 subTabVal 24
          (writeSlice 5 200 16 64 (fun r => testInitMm.spillRadix ^ r) 3 baseSentinelMem)))
      (relocSlot5 0))
    (relocSlot5 1)

private theorem emitMem0_wf : Memory.WellFormed 64 ⟨emitMem0, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a => by
    dsimp only [emitMem0]
    exact writeBitsAt_lt_two_pow (by decide)
      (writeBitsAt_lt_two_pow (by decide)
        (writeSlice_lt_two_pow (by decide)
          (writeSlice_lt_two_pow (by decide)
            (writeSlice_lt_two_pow (by decide) (fun x => by
              dsimp only [baseSentinelMem]
              split_ifs <;> decide)))) (relocSlot5 0)) (relocSlot5 1) a⟩

private theorem emitMem0_80 : emitMem0 80 = 42 := by
  dsimp only [emitMem0]
  rw [writeBitsAt_outside (totalBits := 1422) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 1412) (by decide) (by decide) _ _ (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 440) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 248) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem emitMem0_elem : ElemTabRep testBaseEnv.scan.elem emitMem0 :=
  elemTabRep_of_memReads fun j hj => by
    dsimp only [emitMem0]
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeSlice_self (by decide) (fun k _ => elemEntryVal_lt k) hj]

private theorem emitMem0_tables : MinimapTablesRep testBaseEnv.mm 2 testScheme emitMem0 :=
  { testScanValid.toEnvValid with
    powK_eq := fun r hr => by
      dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.mm, MinimapScanEnv.elem, MinimapElemEnv.base, MinimapInitEnv.ctx,
        MinimapTablesCtx.env] at *
      rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_self (by decide) powKVal_lt (by omega)]
    subTab_eq := fun subIdx u => by
      dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.mm, MinimapScanEnv.elem, MinimapElemEnv.base, MinimapInitEnv.ctx,
        MinimapTablesCtx.env] at *
      have hsi : subIdx.val < 6 := (by decide : Nat.choose 4 2 = 6) ▸ subIdx.isLt
      have hu : u.val < 4 := u.isLt
      have hlt : subIdx.val * 4 + u.val < 24 := by omega
      have hdiv : (subIdx.val * 4 + u.val) / 4 = subIdx.val := by omega
      have hmod : (subIdx.val * 4 + u.val) % 4 = u.val := by omega
      have hsi' : (⟨(subIdx.val * 4 + u.val) / 4, Nat.div_lt_of_lt_mul hlt⟩ :
          Fin (Nat.choose 4 2)) = subIdx := Fin.ext hdiv
      have hu' : (⟨(subIdx.val * 4 + u.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u :=
        Fin.ext hmod
      rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_self (by decide) (fun j _ => subTabVal_lt j) hlt]
      dsimp only [subTabVal]
      rw [dite_eq_left hlt, hsi', hu']
      rfl }

private theorem emitMem0_transSub5_zero : readBitsAt 5 460 4 64 emitMem0 = 0 := by
  dsimp only [emitMem0]
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
  dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
  decide

private theorem emitMem0_reloc5
    (hxn : (1 : Fin 4) ∉
      ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).val.erase
        (((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).val.orderEmbOfFin
          ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).property ⟨1, by decide⟩)) :
    ∀ r : Fin testBaseEnv.mm.nLeaf,
      readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.rep.relocOff +
        (5 * (2 * testBaseEnv.mm.nLeaf) + r.val) * (2 + 2 * testBaseEnv.rep.slotBits))
        testBaseEnv.rep.slotBits testBaseEnv.mm.w emitMem0 =
      (DynamicMatching.matching testScheme
        (insert (1 : Fin 4)
          (((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).val.erase _))
        (sPrime_card_eq ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩).property
          ⟨1, by decide⟩ hxn).le
        (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩)
          ⟨1, by decide⟩ hxn r)).val := fun r => by
  have hsp : (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩)
      ⟨1, by decide⟩ hxn r).val = if r = 0 then (2 : Fin 4) else (1 : Fin 4) := by
    rw [sPrimeElemEquiv_apply_val]
    fin_cases r <;> dsimp only
    · rw [ite_eq_right (by decide)]
      exact test_S0_props.2.1
    · rfl
  dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
    testInitRep, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapScanEnv.elem,
    MinimapElemEnv.base, MinimapInitEnv.ctx, MinimapTablesCtx.env, MinimapTablesCtx.layout]
  fin_cases r
  · change readBitsAt 5 1408 4 64 _ = _
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_self 5 1408 4 64 _ (show relocSlot5 0 < 2 ^ 4 from
        (Fin.isLt _).trans (by decide))]
    exact congrArg Fin.val (congrArg (DynamicMatching.matching testScheme sPrime1.val
      sPrime1.property.le) (Subtype.ext hsp.symm))
  · change readBitsAt 5 1418 4 64 _ = _
    rw [readBitsAt_writeBitsAt_self 5 1418 4 64 _ (show relocSlot5 1 < 2 ^ 4 from
      (Fin.isLt _).trans (by decide))]
    exact congrArg Fin.val (congrArg (DynamicMatching.matching testScheme sPrime1.val
      sPrime1.property.le) (Subtype.ext hsp.symm))

private theorem matching_max_eq_zero {S : Finset (Fin 4)} (hcard : S.card = 2)
    {a b : Fin 4} (hS : S = {a, b}) (hab : a < b) (hb : b ∈ S) :
    DynamicMatching.matching testScheme S hcard.le ⟨b, hb⟩ = 0 := by
  have hrm : DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.refl (Fin 6))
      S Finset.univ b = some 0 := by
    rw [DynamicMatching.roundMatchOpt_eq_some_iff]
    refine ⟨hb, Finset.mem_univ _, .inl ⟨Fin.lt_def.mpr b.isLt, fun z hz hlt => ?_⟩⟩
    dsimp only [Equiv.refl_apply] at hlt
    rcases hz with ⟨a', ha', rfl⟩ | ⟨b', _, rfl⟩
    · rw [hS] at ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl <;>
        exact absurd hlt (Fin.not_lt.mpr (Fin.le_def.mpr (by dsimp; omega)))
    · exact Fin.le_def.mpr (by have := b'.isLt; dsimp; omega)
  exact Fin.ext <| congrArg Fin.val <| Option.some.inj <|
    (DynamicMatching.matching_apply testScheme S hcard.le ⟨b, hb⟩).symm.trans <|
      (congrFun (DynamicMatching.matchOpt_eq_matchOptOn testScheme S) b).trans
        (DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt testScheme S Finset.univ
          (i := 0) (b := (0 : Fin 2)) (by decide)
          (by simpa [DynamicMatching.stateAt_zero] using hrm))

private theorem emit_out_pos :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let hxn : (1 : Fin 4) ∉ S₀.val.erase (S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩) :=
      test_S1_props.2.2
    0 < (emitRelocPure 2 (relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn)).1 := by
  intro S₀ hxn
  have h2_mem : (2 : Fin 4) ∈ S₀.val := by rw [test_S0_props.1]; decide
  have h3_mem : (3 : Fin 4) ∈ S₀.val := by rw [test_S0_props.1]; decide
  have hS0_3 := matching_max_eq_zero S₀.property test_S0_props.1 (by decide) h3_mem
  have hm2 : (DynamicMatching.matching testScheme S₀.val S₀.property.le ⟨2, h2_mem⟩).val = 1 := by
    have hlt := (DynamicMatching.matching testScheme S₀.val S₀.property.le ⟨2, h2_mem⟩).isLt
    have hne : (DynamicMatching.matching testScheme S₀.val S₀.property.le ⟨2, h2_mem⟩).val ≠ 0 := by
      intro hv
      have hinj := (DynamicMatching.matching testScheme S₀.val S₀.property.le).injective
        ((Fin.ext hv).trans hS0_3.symm)
      exact absurd (congrArg (fun x => x.val.val) hinj) (by simp)
    omega
  have hs1 : sPrime1.val = ({1, 2} : Finset (Fin 4)) := test_S1_props.2.1
  have hm2' := congrArg Fin.val <|
    matching_max_eq_zero sPrime1.property hs1 (by decide) (by rw [hs1]; decide)
  have htar := relocTargetPure_eq_slot testScheme S₀ ⟨1, by decide⟩ hxn test_S1_props.1
  change relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn _ = _ at htar
  rw [hm2', hm2] at htar
  have ht0 : relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn 0 = 2 := by simpa using htar
  have hprop := (relocTarget_props testScheme S₀ ⟨1, by decide⟩ hxn).1
  let slots : ℕ → ℕ := fun k => if k = 0 then 10 else 20
  have hsp := emitRelocPure_spec hprop slots 0 0 (by decide) (by omega)
  rw [ht0] at hsp
  change (evalRelocOps 2 _ (emitRelocPure 2 (relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn)).1
    0 (slots, 0)).1 0 = 20 at hsp
  by_contra hz
  rw [show (emitRelocPure 2 (relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn)).1 = 0 by omega]
    at hsp
  exact absurd hsp (by simp [evalRelocOps, slots])

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `transEmitRowProg` on `testBaseEnv`
at canonical row `transRow testBaseEnv 0 1 1 = 5`, certifying `transSub[5]`, `transMeta[5]`,
`0 < out.1`, the concrete micro-op write in `relocTab[5, 0]`, `RowTransRep` (via
`rowTransRep_of_emit` and `RowTransRep.congr`), `y.mem ≠ x.mem`, `y ≠ x`, and `y.mem 80 = 42`. -/
example :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let hxn : (1 : Fin 4) ∉ S₀.val.erase (S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩) :=
      test_S1_props.2.2
    let newSub := (Cslib.BitString.subsetEquiv 4 2 sPrime1).val
    let newRankX := ((sPrime1.val.orderIsoOfFin sPrime1.property).symm
      ⟨(1 : Fin 4), test_1_mem_sPrime1⟩).val
    let row := transRow testBaseEnv 0 1 1
    let inp : MinimapBaseSubEnv × TransEmitArgs := (testBaseEnv, ⟨0, 1, row, newSub, newRankX⟩)
    let out := emitRelocPure 2 (relocTargetPure testScheme S₀ ⟨1, by decide⟩ hxn)
    let sx := DynamicMatching.matching testScheme sPrime1.val sPrime1.property.le
      ⟨(1 : Fin 4), test_1_mem_sPrime1⟩
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 26 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode inp ∧ memoryState frontier x = s₀ ∧
      row = 5 ∧ ExecWithin 64 c x y (C * (memoryCost (transEmitRowProg inp) s₀ + 1)) ∧
      readBitsAt 5 460 4 64 y.mem = newSub ∧ newSub ≠ 0 ∧
      readBitsAt 5 692 12 64 y.mem = newRankX + 5 * (sx.val + 5 * out.1) ∧
      0 < out.1 ∧ readBitsAt 5 1408 10 64 y.mem = out.2 0 ∧
      (∀ t < out.1, readBitsAt 5 (1408 + t * 10) 10 64 y.mem = out.2 t) ∧
      RowTransRep testBaseEnv testScheme ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ hxn y.mem ∧
      RowTransRep testBaseEnv testScheme ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ hxn
        (writeBitsAt 5 4800 64 64 y.mem 99) ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  intro S₀ hxn newSub newRankX row inp out sx
  have hrow_eq : row = 5 := by decide
  have hft := transEmitRowProg_ft (X := 2) (env := testBaseEnv)
    (args := ⟨0, 1, row, newSub, newRankX⟩) (scheme := testScheme) (rOld := ⟨1, by decide⟩)
    (xNew := ⟨1, by decide⟩) (s := ⟨emitMem0, 90⟩) testBaseValid emitMem0_wf (by decide) rfl
    (by decide) emitMem0_elem emitMem0_tables hxn (Fin.isLt _) (Fin.isLt _) (emitMem0_reloc5 hxn)
  have hinp : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode inp i) := fits_prod testBaseEnv_fits
    fun i => by fin_cases i <;> first | decide | exact (Fin.isLt _).trans (by decide)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_transEmitRow.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w inp ⟨emitMem0, 90⟩ hinp
    emitMem0_wf ⟨2, testScheme, by decide, by decide, ⟨1, by decide⟩, testBaseValid, rfl,
      by decide, Fin.isLt _, emitMem0_elem, emitMem0_tables, hxn, emitMem0_reloc5 hxn⟩
    hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨emitMem0, 90⟩ (transEmitRowProg inp)).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hts, htm, hcd_p, _⟩ := hft.post
  rw [← hmy, hrow_eq] at hts htm hcd_p
  dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm, testInitRep,
    MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hts htm hcd_p
  have hout_eq : ∀ {S : { S : Finset (Fin 4) // S.card = 2 }} {rOld' : Fin 2} {xNew' : Fin 4}
      {hxn' : xNew' ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld')},
      S = S₀ → rOld' = ⟨1, by decide⟩ → xNew' = ⟨1, by decide⟩ →
      emitRelocPure 2 (relocTargetPure testScheme S rOld' hxn') = out := by
    rintro _ _ _ _ rfl rfl rfl
    rfl
  rw [hout_eq (congrArg (Cslib.BitString.subsetEquiv 4 2).symm (Fin.ext rfl)) (Fin.ext rfl)
    (Fin.ext rfl)] at htm hcd_p
  have hcd : ∀ t < out.1, readBitsAt 5 (1408 + t * 10) 10 64 y.mem = out.2 t := fun t ht =>
    (show 1208 + (5 * (2 * 2) + t) * (2 + 2 * 4) = 1408 + t * 10 from by omega) ▸ hcd_p t ht
  have hrep : RowTransRep testBaseEnv testScheme ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      hxn y.mem := by
    refine rowTransRep_of_emit hxn hts htm fun t ht => ?_
    dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm, testInitRep,
      MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, transRow]
    rw [hout_eq (congrArg (Cslib.BitString.subsetEquiv 4 2).symm (Fin.ext rfl)) (Fin.ext rfl)
      (Fin.ext rfl)] at ht ⊢
    exact (show 1208 + (((0 * 2 + 1) * 4 + 1) * (2 * 2) + t) * (2 + 2 * 4) = 1408 + t * 10
      from by omega) ▸ hcd t ht
  have hrep_upd : RowTransRep testBaseEnv testScheme ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
      hxn (writeBitsAt 5 4800 64 64 y.mem 99) := by
    refine hrep.congr ⟨?_, ?_, fun t (ht : t < 4) => ?_⟩
    all_goals
      dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm, testInitRep,
        MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, transRow]
      exact readBitsAt_writeBitsAt_of_disjoint (by decide)
        (Or.inr (by first | decide | omega)) y.mem 99
  have hns_nz : newSub ≠ 0 := fun h0 => by
    have hsp : sPrime1 = S₀ := (Cslib.BitString.subsetEquiv 4 2).injective (Fin.ext (h0.trans
      (congrArg Fin.val ((Cslib.BitString.subsetEquiv 4 2).apply_symm_apply ⟨0, by decide⟩)).symm))
    exact absurd (test_S0_props.1 ▸ (hsp ▸ test_1_mem_sPrime1 : (1 : Fin 4) ∈ S₀.val)) (by decide)
  have hmn : y.mem ≠ x.mem := fun heq => hns_nz (hts.symm.trans
    ((congrArg (readBitsAt 5 460 4 64 ·) (heq.trans (congrArg Memory.State.mem hms))).trans
      emitMem0_transSub5_zero))
  exact ⟨⟨emitMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hrow_eq, hex, hts,
    hns_nz, htm, emit_out_pos, hcd 0 emit_out_pos, hcd, hrep, hrep_upd, hmn,
    fun heq => hmn (congrArg Data.mem heq), (congrFun hmy 80).trans
      ((hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans emitMem0_80)⟩

private def initMem0 : ℕ → ℕ :=
  writeSlice 5 3584 3 64 (fun j => j % 6) 24 baseSentinelMem

private theorem initMem0_facts :
    Memory.WellFormed 64 ⟨initMem0, 90⟩ ∧ initMem0 80 = 42 ∧
    readBitsAt 5 444 4 64 initMem0 = 0 ∧
    ∀ i : Fin 4, IsPermSlice 5 (3584 + i.val * (6 * 3)) 3 64 6 (testScheme i) initMem0 := by
  refine ⟨⟨by decide, fun a => writeSlice_lt_two_pow (by decide) (fun x => by
    dsimp only [baseSentinelMem]
    split_ifs <;> decide) a⟩, ?_, ?_, fun i z => ?_⟩
  · dsimp only [initMem0]
    rw [writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide)]
    decide
  · dsimp only [initMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide))]
    decide
  · have hi := i.isLt
    have hz_lt := z.isLt
    have hz : i.val * 6 + z.val < 24 := by omega
    dsimp only [initMem0]
    rw [show 3584 + i.val * (6 * 3) + z.val * 3 = 3584 + (i.val * 6 + z.val) * 3 by omega,
      readBitsAt_writeSlice_self (by decide)
        (fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide)) hz,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz_lt]
    rfl

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) end-to-end test for
`initMinimapTablesGenProg` on `testBaseEnv` (`U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`),
certifying `MinimapTablesRep`, `MinimapTransRep`, `ChooseTabRep`, nonzero `transSub[1]` output for
`(subIdx = 0, rOld = 0, xNew = 1)`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`. -/
theorem test_native_initMinimapTablesGen :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 21 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode testBaseEnv ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (initMinimapTablesGenProg testBaseEnv) s₀ + 1)) ∧
      readBitsAt 5 444 4 64 y.mem ≠ 0 ∧
      MinimapTablesRep testBaseEnv.mm 2 testScheme y.mem ∧
      MinimapTransRep testBaseEnv.mm testBaseEnv.rep testScheme y.mem ∧
      ChooseTabRep testBaseEnv.mm testBaseEnv.rep testBaseEnv.scan.elem.base.chooseOff y.mem ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let S₀ : { S : Finset (Fin 4) // S.card = 2 } :=
    (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
  obtain ⟨hwf, h80, hts_zero, hsch⟩ := initMem0_facts
  obtain ⟨hS0, _, _, hS'_eq, hxn⟩ := test_S0_props
  have hft := initMinimapTablesGenProg_framedTriple testBaseEnv 2 testScheme ⟨initMem0, 90⟩
    testBaseValid hwf hsch
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_initMinimapTablesGen.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w testBaseEnv ⟨initMem0, 90⟩
    testBaseEnv_fits hwf ⟨2, testScheme, rfl, testBaseValid, hwf, hsch⟩ hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec testBaseEnv.mm.w).clientState ⟨initMem0, 90⟩
      (initMinimapTablesGenProg testBaseEnv)).mem := congrArg Memory.State.mem hm
  obtain ⟨_, _, hrep, htr, hch, _⟩ := hft.post
  have hS'_card : (insert (1 : Fin 4)
      (S₀.val.erase (S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩))).card = 2 := by
    rw [hS'_eq]
    decide
  have hts0 := htr.trans_eq ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ hxn
  have hts_nz : readBitsAt 5 444 4 64 y.mem ≠ 0 := by
    intro h0
    have heq := (congrArg (readBitsAt 5 444 4 64 ·) hmy).trans hts0.1
    have hsp : (⟨insert (1 : Fin 4)
        (S₀.val.erase (S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩)),
        hS'_card⟩ : { S : Finset (Fin 4) // S.card = 2 }) = S₀ :=
      (Cslib.BitString.subsetEquiv 4 2).injective (Fin.ext
        ((heq.symm.trans h0).trans (congrArg Fin.val
          ((Cslib.BitString.subsetEquiv 4 2).apply_symm_apply ⟨0, by decide⟩)).symm))
    have hmem : (1 : Fin 4) ∈ S₀.val := congrArg Subtype.val hsp ▸ Finset.mem_insert_self _ _
    exact absurd (hS0 ▸ hmem) (by decide)
  have hmn : y.mem ≠ x.mem := fun heq => hts_nz
    (heq ▸ (congrArg (readBitsAt 5 444 4 64 ·) (congrArg Memory.State.mem hms)).trans hts_zero)
  exact ⟨⟨initMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hts_nz,
    hmy ▸ hrep, hmy ▸ htr, hmy ▸ hch, hmn, fun heq => hmn (congrArg Data.mem heq),
    (congrFun hmy 80).trans ((hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans h80)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransRound
