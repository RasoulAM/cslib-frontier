/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegion

/-!
# Reading the static region of the diagonal verifier

`packStaticRegion` lays out the headers and tables of the diagonal verifier as one block of words
from `topPtr`. This file reads the block back: if memory holds these words from `topPtr`, then it
holds each header and each table at the address that the headers store for it.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionBounds`: the header, every
  table except the field table of the tally (bounded by `StaticRegionInput.table_end`), the table
  of layout pointers and each layout end within the region.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionRead`: memory holds each header
  and table of the static region at its address.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.packStaticRegion_bounds`: the header,
  every table except the field table of the tally (bounded by `StaticRegionInput.table_end`), the
  table of layout pointers and each layout end within the region.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.packStaticRegion_read`: memory that holds
  the words of the region holds each header and table.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.packStaticRegion_mem_fits`: every word of
  the region fits in `w` bits once its end, the addresses of the memory map, the header words
  that these do not bound and the table rows do, and there is an output base.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.Block Cslib.WordRAM.RegisterTrace.Jobs Cslib.Encoding
open NativeFixedTallyCartier

/-- The header, every table except the field table of the tally (bounded by
`StaticRegionInput.table_end`), the table of layout pointers and each layout end within the static
region, which ends at `inp.topPtr + (packStaticRegion inp).rawWords.length`. -/
structure StaticRegionBounds (inp : StaticRegionInput) : Prop where
  /-- The 95 header words. -/
  hdrEnd : inp.topPtr + 95 ≤ inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The initial registers of the admission. -/
  initTabEnd : (packStaticRegion inp).acfg.initTab + inp.initTab.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The stage table of the admission. -/
  stageTabEnd : (packStaticRegion inp).acfg.stageTab + 2 * inp.stages.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The scalars of the tally. -/
  scalarsEnd : (packStaticRegion inp).tallyCfg.scalarsPtr + inp.scalars.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The table of link subtree widths. -/
  argTblEnd : (packStaticRegion inp).wcfg.argTblPtr + 2 * inp.argTbl.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The table of gate subtree widths. -/
  gateTblEnd : (packStaticRegion inp).wcfg.gateTblPtr + 2 * inp.gateTbl.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The constant prefix of the window. -/
  prefEnd : (packStaticRegion inp).wcfg.winConstPtr + inp.prefBits.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The descriptor table of the bit frame. -/
  bitTblEnd : (packStaticRegion inp).cartierCfg.bitTbl + 2 * inp.pinsBit.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The descriptor table of the guess frame. -/
  guessTblEnd : (packStaticRegion inp).cartierCfg.guessTbl + 2 * inp.pinsGuess.length ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The table of layout pointers. -/
  layoutTblEnd : (packStaticRegion inp).gcfg.layoutTblPtr + inp.numLayouts ≤
    inp.topPtr + (packStaticRegion inp).rawWords.length
  /-- The base entries of each layout, and the bits, seeds, halo entries and received blocks of
  each of its bases. -/
  layoutEnd : ∀ lam : Fin inp.numLayouts,
    (packStaticRegion inp).layoutPtrs lam + 7 * inp.outB ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length ∧
    ∀ b : Fin inp.outB,
      ((packStaticRegion inp).baseEntries lam b).baseTagPtr +
        ((packStaticRegion inp).baseEntries lam b).baseTagLen ≤
          inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).seedTblPtr + 2 * (inp.seeds lam b).length ≤
        inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).haloTblPtr + 3 * (inp.halos lam b).length ≤
        inp.topPtr + (packStaticRegion inp).rawWords.length ∧
      ((packStaticRegion inp).baseEntries lam b).recvTblPtr + 2 * (inp.recvs lam b).length ≤
        inp.topPtr + (packStaticRegion inp).rawWords.length

/-- Memory `mem` holds each header and table of the static region at its address. -/
structure StaticRegionRead (inp : StaticRegionInput) (mem : ℕ → ℕ) : Prop where
  /-- The header of the guard tail, at `topPtr`. -/
  tcfgMem : HoldsList inp.topPtr (packStaticRegion inp).tcfg.words mem
  /-- The header of the admission. -/
  acfgMem : HoldsList (packStaticRegion inp).tcfg.admCfgPtr (packStaticRegion inp).acfg.words mem
  /-- The header of the gather. -/
  gcfgMem : HoldsList (packStaticRegion inp).tcfg.gatherHdr (packStaticRegion inp).gcfg.toList mem
  /-- The header of the window. -/
  wcfgMem : HoldsList (packStaticRegion inp).gcfg.winCfgBase (packStaticRegion inp).wcfg.toList mem
  /-- The header of the tally. -/
  tallyCfgMem : HoldsList (packStaticRegion inp).tcfg.tallyCfgPtr
    (packStaticRegion inp).tallyCfg.words mem
  /-- The first seven words of the header of the Cartier entry. -/
  cartierCfgMem : HoldsList (packStaticRegion inp).tcfg.cartierCfgPtr
    (packStaticRegion inp).cartierCfg.words mem
  /-- The six evaluator words of the Cartier entry. -/
  pipeWordsMem :
    HoldsList (packStaticRegion inp).cartierCfg.pipeCfg (packStaticRegion inp).pipeWords mem
  /-- The bit list `[1, 0]` of the gather. -/
  midMem : HoldsList (packStaticRegion inp).gcfg.midPtr ([true, false].map Bool.toNat) mem
  /-- The bit list `[1, 0, 0]` of the gather. -/
  postMem : HoldsList (packStaticRegion inp).gcfg.postPtr ([true, false, false].map Bool.toNat) mem
  /-- The initial registers of the admission. -/
  initTabMem : HoldsList (packStaticRegion inp).acfg.initTab inp.initTab mem
  /-- The stage table of the admission, two words per stage. -/
  stageTabMem : HoldsList (packStaticRegion inp).acfg.stageTab (pairWords inp.stages) mem
  /-- The scalars of the tally. -/
  scalarsMem : HoldsList (packStaticRegion inp).tallyCfg.scalarsPtr inp.scalars mem
  /-- The field table of the tally. -/
  fieldTblMem : HoldsList (packStaticRegion inp).tallyCfg.powPtr inp.fieldTbl mem
  /-- The table of link subtree widths. -/
  argTblMem : HoldsList (packStaticRegion inp).wcfg.argTblPtr (pairWords inp.argTbl) mem
  /-- The table of gate subtree widths. -/
  gateTblMem : HoldsList (packStaticRegion inp).wcfg.gateTblPtr (pairWords inp.gateTbl) mem
  /-- The constant prefix of the window, one `0`/`1` word per bit. -/
  prefMem : HoldsList (packStaticRegion inp).wcfg.winConstPtr (inp.prefBits.map Bool.toNat) mem
  /-- The descriptor table of the bit frame. -/
  bitTblMem : BitFrame.Loop.Table mem (packStaticRegion inp).cartierCfg.bitTbl inp.pinsBit
  /-- The descriptor table of the guess frame. -/
  guessTblMem : GuessFrame.Loop.Table mem (packStaticRegion inp).cartierCfg.guessTbl inp.pinsGuess
  /-- The table of layout pointers. -/
  layoutTblMem : ∀ lam : Fin inp.numLayouts,
    mem ((packStaticRegion inp).gcfg.layoutTblPtr + lam.val) = (packStaticRegion inp).layoutPtrs lam
  /-- The entry of base `b` of layout `lam`. -/
  layoutBaseMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    HoldsList ((packStaticRegion inp).layoutPtrs lam + 7 * b.val)
      ((packStaticRegion inp).baseEntries lam b).toList mem
  /-- The bits of base `b` of layout `lam`, one `0`/`1` word per bit. -/
  layoutBaseTagMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    HoldsList ((packStaticRegion inp).baseEntries lam b).baseTagPtr
      ((WordEmitter.stream true (delimit (eLocalJobBase (inp.baseObjs lam b)))).map Bool.toNat) mem
  /-- The seed table of base `b` of layout `lam`. -/
  layoutSeedsMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    HoldsList ((packStaticRegion inp).baseEntries lam b).seedTblPtr (pairWords (inp.seeds lam b))
      mem
  /-- The halo table of base `b` of layout `lam`. -/
  layoutHalosMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    HoldsList ((packStaticRegion inp).baseEntries lam b).haloTblPtr (tripleWords (inp.halos lam b))
      mem
  /-- The table of received blocks of base `b` of layout `lam`. -/
  layoutRecvsMem : ∀ (lam : Fin inp.numLayouts) (b : Fin inp.outB),
    HoldsList ((packStaticRegion inp).baseEntries lam b).recvTblPtr (pairWords (inp.recvs lam b))
      mem

/-- The header, every table except the field table of the tally (bounded by
`StaticRegionInput.table_end`), the table of layout pointers and each layout end within the static
region. -/
theorem packStaticRegion_bounds (inp : StaticRegionInput) : StaticRegionBounds inp where
  hdrEnd := by rw [packStaticRegion_length]; omega
  initTabEnd := inp.leaf_end 0
  stageTabEnd := pairWords_length _ ▸ inp.leaf_end 1
  scalarsEnd := (Nat.le_add_right _ _).trans inp.table_end
  argTblEnd := pairWords_length _ ▸ inp.leaf_end 4
  gateTblEnd := pairWords_length _ ▸ inp.leaf_end 5
  prefEnd := List.length_map (f := Bool.toNat) ▸ inp.leaf_end 6
  bitTblEnd := BitFrame.Loop.tableWords_length _ ▸ inp.leaf_end 7
  guessTblEnd := GuessFrame.Loop.tableWords_length _ ▸ inp.leaf_end 8
  layoutTblEnd := inp.layoutTbl_end
  layoutEnd lam :=
    have h := inp.layout_end lam
    ⟨(Nat.add_le_add_left (packOneLayout_length ▸ Nat.le_add_right _ _) _).trans h, fun b =>
      have ⟨tag, seed, halo, recv⟩ := packOneLayout_end b
      ⟨tag.trans h, seed.trans h, halo.trans h, recv.trans h⟩⟩

/-- If memory holds the words of the static region from `topPtr`, then it holds each header and
table of the region at its address. -/
theorem packStaticRegion_read (inp : StaticRegionInput) (mem : ℕ → ℕ)
    (hRead : HoldsList inp.topPtr (packStaticRegion inp).rawWords mem) :
    StaticRegionRead inp mem := by
  obtain ⟨header, leaf, layout⟩ := inp.rawWords_read hRead
  simp only [StaticRegionInput.hdrWords, List.append_assoc, holdsList_append_iff] at header
  obtain ⟨tail, adm, gather, win, tally, cartier, pipe, mid, post⟩ := header
  exact
    { tcfgMem := tail
      acfgMem := adm
      gcfgMem := gather
      wcfgMem := win
      tallyCfgMem := tally
      cartierCfgMem := cartier
      pipeWordsMem := pipe
      midMem := mid
      postMem := post
      initTabMem := leaf 0
      stageTabMem := leaf 1
      scalarsMem := (congrArg (HoldsList · inp.scalars mem) inp.leaf_ptrs.1).mp (leaf 2)
      fieldTblMem := (congrArg (HoldsList · inp.fieldTbl mem) inp.leaf_ptrs.2).mp (leaf 3)
      argTblMem := leaf 4
      gateTblMem := leaf 5
      prefMem := leaf 6
      bitTblMem := BitFrame.Loop.table_iff.mpr (leaf 7)
      guessTblMem := GuessFrame.Loop.table_iff.mpr (leaf 8)
      layoutTblMem := fun lam => (layout lam).1
      layoutBaseMem := fun lam => packOneLayout_entry (layout lam).2
      layoutBaseTagMem := fun lam b => (packOneLayout_blobs (layout lam).2 b).1
      layoutSeedsMem := fun lam b => (packOneLayout_blobs (layout lam).2 b).2.1
      layoutHalosMem := fun lam b => (packOneLayout_blobs (layout lam).2 b).2.2.1
      layoutRecvsMem := fun lam b => (packOneLayout_blobs (layout lam).2 b).2.2.2 }

/-- If there is at least one output base, every word of the static region fits in `w` bits if
these do: the end of the region, the end `arenaBase` of the memory map, the end of the frames of
the Cartier entry, the address of the output table of the tally, the header words `qDir`,
`digits`, `srcAddr`, `prefZeros` and `oneCode`, the window words that `wcfg` takes from the `win`
inputs, with `2 ^ winDSub1` for `winDSub1`, and the rows of every table. -/
theorem packStaticRegion_mem_fits {w : ℕ} (inp : StaticRegionInput)
    (hEnd : Fits w (inp.topPtr + (packStaticRegion inp).rawWords.length))
    (hArena : Fits w inp.arenaBase)
    (hEntry : Fits w (inp.tier3Base + inp.pinsBit.length +
      entryReservation inp.pinsGuess.length inp.sdN inp.uN inp.seU))
    (hPhi : Fits w (packStaticRegion inp).tallyCfg.phiPtr)
    (hB0 : 0 < inp.outB) (hQDir : Fits w inp.qDir)
    (hDigits : Fits w inp.digits) (hSrc : Fits w inp.srcAddr)
    (hPrefZeros : Fits w inp.prefZeros) (hOne : Fits w inp.oneCode)
    (hWin : ∀ x ∈ [inp.winMLit, inp.winPad, inp.winTwoLow, inp.winLitBase, inp.winNVal,
      inp.winHeadLen, inp.winInputs, inp.winGOff, inp.winKOff, inp.winZPad, 2 ^ inp.winDSub1,
      inp.winQBase, inp.winQSpan], Fits w x)
    (hInit : ∀ x ∈ inp.initTab, Fits w x)
    (hStages : ∀ e ∈ inp.stages, Fits w e.1 ∧ Fits w e.2)
    (hScalars : ∀ x ∈ inp.scalars, Fits w x)
    (hField : ∀ x ∈ inp.fieldTbl, Fits w x)
    (hArg : ∀ e ∈ inp.argTbl, Fits w e.1 ∧ Fits w e.2)
    (hGate : ∀ e ∈ inp.gateTbl, Fits w e.1 ∧ Fits w e.2)
    (hBit : ∀ p ∈ inp.pinsBit,
      Fits w (BitFrame.Loop.entryTag p) ∧ Fits w (BitFrame.Loop.entryArg p))
    (hGuess : ∀ p ∈ inp.pinsGuess,
      Fits w (GuessFrame.Loop.pinTag p) ∧ Fits w (GuessFrame.Loop.pinArg p))
    (hSeeds : ∀ lam b, ∀ e ∈ inp.seeds lam b, Fits w e.1 ∧ Fits w e.2)
    (hHalos : ∀ lam b o m s, (o, m, s) ∈ inp.halos lam b → Fits w o ∧ Fits w m ∧ Fits w s)
    (hRecvs : ∀ lam b, ∀ e ∈ inp.recvs lam b, Fits w e.1 ∧ Fits w e.2) :
    ∀ x ∈ (packStaticRegion inp).rawWords, Fits w x := by
  obtain ⟨hHdr, hInitE, hStageE, -, hArgE, hGateE, hPrefE, hBitE, hGuessE, hLTblE, -⟩ :=
    packStaticRegion_bounds inp
  have h1 : Fits w 1 := by fits
  have hdr : ∀ x ∈ inp.hdrWords, Fits w x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      at hWin
    simp only [StaticRegionInput.hdrWords, List.forall_mem_append, List.forall_mem_cons,
      LocalGuardTail.TailCfg.words, LocalGuardTail.AdmCfg.words, List.forall_mem_ofFn_iff,
      Fin.forall_fin_succ, Fin.reduceSucc, GatherCfg.toList, WindowConfig.toList,
      FixedClaimFieldTally.TallyCfg.words, CartierCfg.words, StaticRegionInput.pipeWords,
      List.not_mem_nil, forall_const, and_true, IsEmpty.forall_iff]
    simp only [packStaticRegion, StaticRegionInput.tcfg, StaticRegionInput.acfg,
      StaticRegionInput.gcfg, StaticRegionInput.wcfg, StaticRegionInput.tallyCfg,
      StaticRegionInput.cartierCfg, LocalGuardTail.AdmCfg.valAt, DiagonalLayout.arenaBase,
      DiagonalLayout.recsBase, DiagonalLayout.laneBuf, DiagonalLayout.winBuf,
      DiagonalLayout.tier3Base, DiagonalLayout.startBase, DiagonalLayout.widthBase,
      DiagonalLayout.payBase, DiagonalLayout.dirBase, DiagonalLayout.cBBase, DiagonalLayout.cABase,
      DiagonalLayout.mBase, DiagonalLayout.guardBits, guardBitCount, DiagonalLayout.E,
      DiagonalLayout.J, entryReservation, entryEvalBase, entryRawBase, entryDecodeBase] at *
    and_intros
    all_goals fits
  have tbl : ∀ x ∈ inp.leafBlocks.flatten, Fits w x := by
    rw [List.forall_mem_flatten]
    simp only [StaticRegionInput.leafBlocks, pairWords, BitFrame.Loop.tableWords,
      GuessFrame.Loop.tableWords, List.forall_mem_cons, List.forall_mem_map,
      List.forall_mem_flatMap, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨hInit, hStages, hScalars, hField, hArg, hGate,
      fun bit _ => h1.of_le (Bool.toNat_le bit), hBit, hGuess⟩
  change ∀ x ∈ inp.rawWords, Fits w x
  intro x hx
  rcases inp.mem_rawWords hx with hx | hx | ⟨lam, rfl | hx⟩
  · exact hdr x hx
  · exact tbl x hx
  · exact hEnd.of_le ((Nat.le_add_right ..).trans (inp.layout_end lam))
  · exact packOneLayout_fits (hEnd.of_le (inp.layout_end lam)) (hSeeds lam) (hHalos lam)
      (hRecvs lam) x hx

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
