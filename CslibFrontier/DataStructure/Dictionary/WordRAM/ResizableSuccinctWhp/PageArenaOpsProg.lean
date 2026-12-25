/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Page-Arena Directory/Tail Swaps and Side-Job Launcher (`PageArenaOpsProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and all Word-RAM swap and side-job launcher programs and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` physical page/tail permutation and job scheduling (`#3167`, `#5356`) consume
  `pageSwapPhysPagesDirProg`, `pageSwapTailSlotsProg`, and `pageMaybeStartJobProg` together with
  their `Memory.FramedTriple`, `RealizesBounded .exact`, and `Memory.RWConfined` certificates.

Built atop `PageArenaBaseProg`, all three `Memory.Prog` operations satisfy
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`:

1. **Directory page swap (`pageSwapPhysPagesDirProg`)**: transposes two physical pages `(p₁, p₂)`
   in the packed `offDir` directory (`pageOf`, `ownerSide`, `ownerVp`), refining
   `PagePairState.swapPhysPages` (`≤ 32` memory operations).
2. **Tail-slot swap (`pageSwapTailSlotsProg`)**: transposes two tail slots `(p₁, p₂)` across
   `offTail` (`tailRes`, `tailOwnerSide`, `tailOwnerRing`) and `itemBase` (`pageSwapPhysProg`),
   refining `PagePairState.swapTailSlots` (`≤ 44` memory operations).
3. **Side-job launcher (`pageMaybeStartJobProg`)**: inspects the header job word and hysteresis
   thresholds to launch `.promote`, `.demoteBuild`, or `.demoteSwap`, refining
   `PagePairState.maybeStartJob` (`≤ 14` memory operations).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageSwapPhysPagesDirProg`,
  `pageSwapTailSlotsProg`, `pageMaybeStartJobProg`, `pageWriteJobProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.extractPageUnperm_writePageOf`,
  `extractPageUnperm_writeOwner`, `extractPageUnperm_writeTailRes`,
  `extractPageUnperm_writeTailOwner`, `pageWritePageOf_framed`, `pageWriteOwner_framed`,
  `pageWriteTailEntry_bind`, `pageSwapPhysProg_spec`, `pageRealizeBounds`, `pageSlot_lt_nCap`,
  `readHdrPair_bind`, `rwConfined_pageWriteHdrTriple`, `pageWriteHdrTriple_framedTriple`,
  `pageWriteJobProg_framedTriple`, `pagePrim_frontier_eq`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.rwConfined_pageSwapPhysPagesDirProg`,
  `realizesBounded_pageSwapPhysPagesDir`, `pageSwapPhysPagesDirProg_framedTriple`,
  `pageSwapPhysPagesDirProg_of_valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageSwapTailSlots`,
  `rwConfined_pageSwapTailSlotsProg`, `pageSwapTailSlotsProg_framedTriple`,
  `pageSwapTailSlotsProg_of_valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageMaybeStartJob`,
  `rwConfined_pageMaybeStartJobProg`, `pageMaybeStartJobProg_framedTriple`,
  `pageMaybeStartJobProg_owned`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Packed Write & Header Job Writer Helpers -/

/-- Combined linear word-size, capacity, and header-frontier bounds for `realize` side goals. -/
theorem pageRealizeBounds {L : PageArenaLayout} {w : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    0 < w ∧ 4 ≤ L.maxPages ∧ 4 * L.maxPages < 2 ^ w ∧ 32 ≤ L.pgB ∧ 16 * L.pgB < 2 ^ w ∧
    L.nCap < 2 ^ w ∧ L.nCap / L.pgB < 2 ^ w ∧ L.hdrBase + 14 ≤ s.frontier ∧
    s.frontier < 2 ^ w :=
  ⟨hv.hw_pos, hv.hmaxPages, lt_of_lt_of_le hv.hmaxPagesCap hv.pow_ptrB_le, hv.hpgB,
    lt_of_lt_of_le hv.hpgTail hv.pow_ptrB_le, hv.hnCapFit,
    lt_of_le_of_lt (Nat.div_le_self _ _) hv.hnCapFit, hfr.1, hmem.frontier_fits⟩

/-- Any offset `off < L.pgB` inside a committed page `p < st.totalPages` lies below `L.nCap` and
satisfies the division guards used by background tick and unpermutation steps. -/
theorem pageSlot_lt_nCap {L : PageArenaLayout} {st : PagePairState} {p off : ℕ}
    (hps : st.pageSize = L.pgB) (hti : st.totalItems ≤ L.nCap)
    (hp : p < st.totalPages) (hoff : off < L.pgB) :
    p * L.pgB + off < L.nCap ∧ p ≤ (L.nCap - 1 - off) / L.pgB ∧ p < L.nCap / L.pgB := by
  have hti_eq := hps ▸ st.totalItems_eq
  have hlt : p * L.pgB + off < L.nCap := by stride_omega
  exact ⟨hlt, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by omega)).mpr (by stride_omega)⟩

/-- Step a `pageReadScalarPairProg` of two header slots `i, j < 14` into its continuation. -/
theorem readHdrPair_bind {L : PageArenaLayout} {s : Memory.State} {α : Type}
    {i j c : ℕ} {S : Set ℕ} {k : ℕ × ℕ → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hfr : L.inFrontier s.frontier) (hi : i < 14) (hj : j < 14)
    (hk : Memory.FramedTriple L.w s (k (s.mem (L.hdrBase + i), s.mem (L.hdrBase + j))) c S Q) :
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + i, L.hdrBase + j) >>= k)
      (2 + c) S Q :=
  have hhdr := hfr.1
  Memory.FramedTriple.call_eq (pageReadScalarPairProg_framedTriple (by omega) (by omega))
    (Set.empty_subset _) hk

private theorem writeDir_pres {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < 4 * L.maxPages) (val : ℕ) :
    (∀ k < 13, writePacked (L.metaBase + L.offDir) L.ptrB L.w mem idx val (L.hdrBase + k) =
      mem (L.hdrBase + k)) ∧
    (∀ i < 16 * L.pgB, readPacked (L.metaBase + L.offTail) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem idx val) i =
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem i) :=
  let hw := hvL.hwEq ▸ hvL.hw_pos
  have hdt := hvL.hdirTail
  ⟨fun _ hk => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
   fun _ ht => readPacked_writePacked_disjoint hw ht hidx (Or.inr (by omega))⟩

private theorem writeTail_pres {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < 16 * L.pgB) (val : ℕ) :
    (∀ k < 13, writePacked (L.metaBase + L.offTail) L.ptrB L.w mem idx val (L.hdrBase + k) =
      mem (L.hdrBase + k)) ∧
    (∀ i < 4 * L.maxPages, readPacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem idx val) i =
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem i) :=
  let hw := hvL.hwEq ▸ hvL.hw_pos
  have hdt := hvL.hdirTail
  ⟨fun _ hk => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩,
   fun _ hd => readPacked_writePacked_disjoint hw hd hidx (Or.inl (by omega))⟩

/-- Update `extractPageUnperm` after writing one packed `pageOf` slot in `L.offDir`. -/
theorem extractPageUnperm_writePageOf {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + Bool.rec 0 1 side) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          pageOf := fun s' vp' =>
            if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp' } } := by
  have hpr := writeDir_pres hvL mem
    (by cases side <;> dsimp only <;> omega : 4 * vp + Bool.rec 0 1 side < 4 * L.maxPages) val
  exact extractPageUnperm_of_dir hpr.1
    (extractPagePair_writePageOf (hvL.hwEq ▸ hvL.hw_pos) mem side hvp hval) hpr.2

/-- Update `extractPageUnperm` after writing an owner `(side, vp)` pair in `L.offDir`. -/
theorem extractPageUnperm_writeOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) vp
    extractPageUnperm L m₂ =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          ownerSide := Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0))
          ownerVp := Function.update (extractPagePair L mem).ownerVp P vp } } := by
  have h1 := writeDir_pres hvL mem (by omega : 4 * P + 2 < 4 * L.maxPages) sb
  have h2 := writeDir_pres hvL
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb)
    (by omega : 4 * P + 3 < 4 * L.maxPages) vp
  exact extractPageUnperm_of_dir (fun k hk => (h2.1 k hk).trans (h1.1 k hk))
    (extractPagePair_writeOwner (hvL.hwEq ▸ hvL.hw_pos) mem hP hsb hvp)
    fun i hi => (h2.2 i hi).trans (h1.2 i hi)

/-- Update `extractPageUnperm` after writing one `tailRes` slot in `L.offTail`. -/
theorem extractPageUnperm_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } } := by
  have hpr := writeTail_pres hvL mem
    (by cases side <;> dsimp only <;> omega : 4 * L.pgB * Bool.rec 0 1 side + k < 16 * L.pgB) val
  exact extractPageUnperm_of_tail hpr.1 hpr.2
    (extractPagePair_writeTailRes (hvL.hwEq ▸ hvL.hw_pos) mem side hk hval)

/-- Update `extractPageUnperm` after writing one `tailOwner` slot in `L.offTail`. -/
theorem extractPageUnperm_writeTailOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {res k : ℕ} (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 8 * L.pgB) :
    let enc := 2 * k + if side then 1 else 0
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) enc
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailOwnerSide := Function.update (extractPagePair L mem).tailOwnerSide res side
          tailOwnerRing := Function.update (extractPagePair L mem).tailOwnerRing res k } } := by
  dsimp only
  rw [show (if side then 1 else 0) = Bool.rec 0 1 side by cases side <;> rfl]
  have hpr := writeTail_pres hvL mem (by omega : 8 * L.pgB + res < 16 * L.pgB)
    (2 * k + Bool.rec 0 1 side)
  have := hvL.hpgTail
  exact extractPageUnperm_of_tail hpr.1 hpr.2
    (extractPagePair_writeTailOwner (hvL.hwEq ▸ hvL.hw_pos) mem side hres
      (by cases side <;> dsimp only <;> omega))

/-- Framed `pageWritePageOfProg` updating `extractPageUnperm`'s `pageOf` via `Function.update`. -/
theorem pageWritePageOf_framed {L : PageArenaLayout} {s : Memory.State} {vp val : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hvp : vp < L.maxPages) (hval : val < L.maxPages) :
    Memory.FramedTriple L.w s
      (pageWritePageOfProg ((L, (if side then 1 else 0, vp)), val)) 4 L.dirSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          pageOf := Function.update (extractPageUnperm L s.mem).st.pageOf side
            (Function.update ((extractPageUnperm L s.mem).st.pageOf side) vp val) } } :=
  Memory.FramedTriple.mono (pageWritePageOfProg_framedTriple hwf hvL hfr hvp subset_rfl) le_rfl
    fun _ t ⟨_, ht⟩ => by
      subst t
      refine ⟨wellFormed_writePacked hvL.hptrB hwf, rfl, ?_⟩
      rw [show (if (if side then 1 else 0) = 0 then 0 else 1) = Bool.rec 0 1 side by
            cases side <;> rfl,
        extractPageUnperm_writePageOf hvL s.mem side hvp (lt_trans (by omega) hvL.hmaxPagesCap)]
      dsimp only [extractPageUnperm]
      congr 2
      ext s' k'
      by_cases hs : s' = side <;>
        simp only [Function.update_apply, hs, true_and, false_and, ↓reduceIte]

/-- Framed `pageWriteOwnerProg` updating `extractPageUnperm`'s `(ownerSide, ownerVp)` entry. -/
theorem pageWriteOwner_framed {L : PageArenaLayout} {s : Memory.State} {P vp : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hP : P < L.maxPages) (hvp : vp < L.maxPages) :
    Memory.FramedTriple L.w s
      (pageWriteOwnerProg ((L, P), (if side then 1 else 0, vp))) 8 L.dirSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          ownerSide := Function.update (extractPageUnperm L s.mem).st.ownerSide P side
          ownerVp := Function.update (extractPageUnperm L s.mem).st.ownerVp P vp } } :=
  Memory.FramedTriple.mono (pageWriteOwnerProg_framedTriple hwf hvL hfr hP subset_rfl) le_rfl
    fun _ t ⟨_, ht⟩ => by
      subst t
      have hmp := hvL.hmaxPages
      refine ⟨wellFormed_writePacked hvL.hptrB (wellFormed_writePacked hvL.hptrB hwf), rfl, ?_⟩
      rw [extractPageUnperm_writeOwner hvL s.mem hP
          (lt_trans (by split_ifs <;> omega) hvL.hmaxPagesCap)
          (lt_trans (by omega) hvL.hmaxPagesCap),
        show decide ((if side then 1 else 0) ≠ 0) = side by cases side <;> rfl]
      rfl

private theorem pageWriteTailRes_framed {L : PageArenaLayout} {s : Memory.State} {k val : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hk : k < 4 * L.pgB) (hval : val < 8 * L.pgB) :
    Memory.FramedTriple L.w s
      (pageWriteTailResProg ((L, (if side then 1 else 0, k)), val)) 4 L.tailSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPageUnperm L s.mem).st.tailRes s' k' } } ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d :=
  Memory.FramedTriple.weaken (pageWriteTailResProg_framedTriple hwf hvL hfr hk subset_rfl)
    subset_rfl fun _ t ⟨_, ht⟩ hm => by
      subst t
      refine ⟨wellFormed_writePacked hvL.hptrB hwf, rfl, ?_, fun _ hd =>
        arenaPairAt_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta.symm
          (hm.mono Set.subset_union_right) hd⟩
      rw [show (if (if side then 1 else 0) = 0 then 0 else 1) = Bool.rec 0 1 side by
            cases side <;> rfl,
        extractPageUnperm_writeTailRes hvL s.mem side hk (lt_trans (by omega) hvL.hpgTail)]
      rfl

private theorem pageWriteTailOwner_framed {L : PageArenaLayout} {s : Memory.State} {res k : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 4 * L.pgB) :
    Memory.FramedTriple L.w s
      (pageWriteTailOwnerProg ((L, res), (if side then 1 else 0, k))) 4 L.tailSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          tailOwnerSide := Function.update (extractPageUnperm L s.mem).st.tailOwnerSide res side
          tailOwnerRing := Function.update (extractPageUnperm L s.mem).st.tailOwnerRing res k } } ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d :=
  Memory.FramedTriple.weaken (pageWriteTailOwnerProg_framedTriple hwf hvL hfr hres subset_rfl)
    subset_rfl fun _ t ⟨_, ht⟩ hm => by
      subst t
      refine ⟨wellFormed_writePacked hvL.hptrB hwf, rfl, ?_, fun _ hd =>
        arenaPairAt_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta.symm
          (hm.mono Set.subset_union_right) hd⟩
      rw [show (if (if side then 1 else 0) = 0 then 0 else 1) = if side then 1 else 0 by
            cases side <;> rfl,
        extractPageUnperm_writeTailOwner hvL s.mem side hres (by omega)]
      rfl

/-- Step a paired `pageWriteTailResProg` and `pageWriteTailOwnerProg` write into a continuation
over `L.metaSet`. -/
theorem pageWriteTailEntry_bind {L : PageArenaLayout} {s : Memory.State} {c k res : ℕ}
    {side : Bool} {cont : Memory.Prog Unit} {Q : Unit → Memory.State → Prop}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hk : k < 4 * L.pgB) (hres : res < 8 * L.pgB)
    (hcont : ∀ t, Memory.WellFormed L.w t → t.frontier = s.frontier →
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then res else (extractPageUnperm L s.mem).st.tailRes s' k'
          tailOwnerSide := Function.update (extractPageUnperm L s.mem).st.tailOwnerSide res side
          tailOwnerRing := Function.update (extractPageUnperm L s.mem).st.tailOwnerRing res k } } →
      Memory.FramedTriple L.w t cont c L.metaSet Q) :
    Memory.FramedTriple L.w s
      (pageWriteTailResProg ((L, (if side then 1 else 0, k)), res) >>= fun _ =>
        pageWriteTailOwnerProg ((L, res), (if side then 1 else 0, k)) >>= fun _ => cont)
      (4 + (4 + c)) L.metaSet Q :=
  (pageWriteTailRes_framed hwf hvL hfr side hk hres).call Set.subset_union_right
    fun _ _ ⟨hw1, hf1, hu1, _⟩ _ =>
      (pageWriteTailOwner_framed hw1 hvL (hf1 ▸ hfr) side hres hk).call Set.subset_union_right
        fun _ t₂ ⟨hw2, hf2, hu2, _⟩ _ => hcont t₂ hw2 (hf2.trans hf1) (by rw [hu2, hu1])

/-- In-bounds semantic refinement of `pageSwapPhysProg` on `L.itemSet`, preserving frontier and
`extractPageUnperm` and applying `[⟨p₁, p₂⟩]` to `arenaPairAt`. -/
theorem pageSwapPhysProg_spec {L : PageArenaLayout} {p₁ p₂ : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hp₁ : p₁ < L.nCap) (hp₂ : p₂ < L.nCap) :
    Memory.FramedTriple L.w s (pageSwapPhysProg (L, (p₁, p₂))) 24 L.itemSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = extractPageUnperm L s.mem ∧
      ∀ d, arenaPairAt L t.mem d = applySwaps [⟨p₁, p₂⟩] (arenaPairAt L s.mem) d :=
  have hrw := rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂) (s := s)
    hvL.hw_pos subset_rfl subset_rfl
  Memory.FramedTriple.mono (pageSwapPhysProg_framedTriple hwf hvL hfr subset_rfl) le_rfl
    fun _ t ⟨_, hwft, ht⟩ => by
      subst t
      exact ⟨hwft, hrw.frontier_eq,
        extractPageUnperm_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta hrw.modifies,
        fun _ => by rw [arenaPairAt_pageSwapPhysProg hvL.hw_pos s hp₁ hp₂, applySwaps_cons,
          applySwaps_nil]⟩

/-- Confine a 3-word write to header offsets `k₁, k₂, k₃ < 14` to any `W ⊇ L.hdrSet`. -/
theorem rwConfined_pageWriteHdrTriple {L : PageArenaLayout} {k₁ k₂ k₃ v₁ v₂ v₃ : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.hdrSet ⊆ W)
    (hk₁ : k₁ < 14) (hk₂ : k₂ < 14) (hk₃ : k₃ < 14) :
    Memory.RWConfined R W s
      (pageWriteScalarTripleProg ((L.hdrBase + k₁, (L.hdrBase + k₂, L.hdrBase + k₃)),
        (v₁, (v₂, v₃)))) :=
  rwConfined_pageWriteScalarTripleProg (hW ⟨by omega, by omega⟩) (hW ⟨by omega, by omega⟩)
    (hW ⟨by omega, by omega⟩)

/-- Framed 3-word write to strictly increasing header offsets `k₁ < k₂ < k₃ < 14`, exposing the
resulting header lookup and preserving every address set disjoint from `L.hdrSet`. -/
theorem pageWriteHdrTriple_framedTriple {L : PageArenaLayout} {k₁ k₂ k₃ v₁ v₂ v₃ : ℕ}
    {s : Memory.State} (hfr : L.inFrontier s.frontier)
    (h12 : k₁ < k₂) (h23 : k₂ < k₃) (hk₃ : k₃ < 14)
    (hv₁ : Fits L.w v₁) (hv₂ : Fits L.w v₂) (hv₃ : Fits L.w v₃) :
    Memory.FramedTriple L.w s
      (pageWriteScalarTripleProg ((L.hdrBase + k₁, (L.hdrBase + k₂, L.hdrBase + k₃)),
        (v₁, (v₂, v₃)))) 3 L.hdrSet fun _ t =>
      t.frontier = s.frontier ∧
      (∀ k, t.mem (L.hdrBase + k) =
        if k = k₁ then v₁ else if k = k₂ then v₂ else if k = k₃ then v₃
        else s.mem (L.hdrBase + k)) ∧
      (∀ {A : Set ℕ}, Disjoint L.hdrSet A → ∀ a ∈ A, t.mem a = s.mem a) := by
  have hhdr := hfr.1
  refine Memory.FramedTriple.mono (pageWriteScalarTripleProg_framedTriple (by omega) (by omega)
    (by omega) hv₁ hv₂ hv₃ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) le_rfl
    fun _ t ⟨_, ht⟩ => ?_
  subst t
  refine ⟨rfl, fun k => ?_, fun hA a ha => ?_⟩
  · dsimp only
    split_ifs <;> update_simp
  · have hout : a < L.hdrBase ∨ L.hdrBase + 14 ≤ a :=
      by_contra fun h => Set.disjoint_right.mp hA ha ⟨by omega, by omega⟩
    dsimp only
    update_simp

/-- Write the 3-word active job tuple `(jk, js, jc)` to header slots `hb + 9..11`. -/
@[expose] def pageWriteJobProg (hb jk js jc : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 9, (hb + 10, hb + 11)), (jk, (js, jc)))

/-- Framed postcondition for `pageWriteJobProg` updating `extractPageUnperm`'s active `job`. -/
theorem pageWriteJobProg_framedTriple {L : PageArenaLayout} {jk js jc : ℕ} {S : Set ℕ}
    {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hjk : Fits L.w jk) (hjs : Fits L.w js) (hjc : Fits L.w jc) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteJobProg L.hdrBase jk js jc) 3 S
      fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
          st := { extractPagePair L s.mem with job := decodePageJob jk js jc } } :=
  Memory.FramedTriple.weaken (pageWriteHdrTriple_framedTriple (k₁ := 9) (k₂ := 10) (k₃ := 11) hfr
    (by decide) (by decide) (by decide) hjk hjs hjc) hsub
    fun _ _ ⟨hft, hh, hout⟩ _ => ⟨rfl, hft, extractPageUnperm_of_job
      (fun k _ h9 h10 h11 => by simp only [hh, h9, h10, h11, ↓reduceIte])
      (fun _ hd => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrDir) hd)
      (fun _ ht => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrTail) ht)
      (by simp only [extractPagePair, hh, ↓reduceIte, Nat.reduceEqDiff])⟩

/-! ## Section 2: Directory Physical Page Swap (`pageSwapPhysPagesDirProg`) -/

/-- Swap two physical pages `p₁` and `p₂` inside the `offDir` directory (`pageOf`, `ownerSide`,
`ownerVp`), refining `PagePairState.swapPhysPages` (`¬ReadsWidth`, bounded by `≤ 32` memory
operations). -/
def pageSwapPhysPagesDirProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ < L.maxPages ∧ p₂ < L.maxPages then do
      let o₁ ← pageReadOwnerProg (L, p₁)
      let o₂ ← pageReadOwnerProg (L, p₂)
      pageWritePageOfProg ((L, o₁), p₂)
      pageWritePageOfProg ((L, o₂), p₁)
      pageWriteOwnerProg ((L, p₁), o₂)
      pageWriteOwnerProg ((L, p₂), o₁)
    else
      pure ()

/-- Confine reads and writes of `pageSwapPhysPagesDirProg` to `L.dirSet`. -/
theorem rwConfined_pageSwapPhysPagesDirProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) :=
  .ite (fun _ =>
    .bind_same ((rwConfined_pageReadOwnerProg hw hR).mono subset_rfl (Set.empty_subset _))
      (.bind_same ((rwConfined_pageReadOwnerProg hw hR).mono subset_rfl (Set.empty_subset _))
        (.bind_same (rwConfined_pageWritePageOfProg hw hR hW)
          (.bind_same (rwConfined_pageWritePageOfProg hw hR hW)
            (.bind_same (rwConfined_pageWriteOwnerProg hw hR hW)
              (rwConfined_pageWriteOwnerProg hw hR hW))))))
    fun _ => .pure _

/-- Exact width-oblivious Word-RAM realization of `pageSwapPhysPagesDirProg`. -/
theorem realizesBounded_pageSwapPhysPagesDir :
    RealizesBounded .exact pageSwapPhysPagesDirProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadOwner, realizesBounded_pageWritePageOf,
    realizesBounded_pageWriteOwner] cases ⟨L, p₁, p₂⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hwEq ▸ hv.hw_pos
    have hwp (sb vp v s') := (rwConfined_pageWritePageOfProg (L := L) (sb := sb) (vp := vp)
      (val := v) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hwo (P sb vp s') := (rwConfined_pageWriteOwnerProg (L := L) (P := P) (sb := sb) (vp := vp)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [clientState_pageReadOwnerProg, hwp, hwo]
    exact hfr

/-- Framed refinement of `PagePairState.swapPhysPages` on `L.dirSet` (bounded by `≤ 32`
memory operations). -/
theorem pageSwapPhysPagesDirProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L s.mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L s.mem).ownerVp p₂ < L.maxPages) :
    Memory.FramedTriple L.w s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) 32 L.dirSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          { extractPageUnperm L s.mem with
            st := (extractPagePair L s.mem).swapPhysPages p₁ p₂ } := by
  have _ := pageReadOwnerProg_framedTriple hvL hfr (P := p₁)
  have _ := pageReadOwnerProg_framedTriple hvL hfr (P := p₂)
  dsimp only [pageSwapPhysPagesDirProg]
  rw [ite_eq_left ⟨hp₁, hp₂⟩]
  change Memory.FramedTriple _ _ _ (4 + (4 + 24)) _ _
  iterate 2 framed_triple_step
  refine (pageWritePageOf_framed hwf hvL hfr _ hv₁ hp₂).call (c₂ := 20) subset_rfl
    fun _ _ ⟨hw1, hf1, hu1⟩ _ =>
      (pageWritePageOf_framed hw1 hvL (hf1 ▸ hfr) _ hv₂ hp₁).call (c₂ := 16) subset_rfl
        fun _ _ ⟨hw2, hf2, hu2⟩ _ =>
          (pageWriteOwner_framed hw2 hvL (hf2 ▸ hf1 ▸ hfr) _ hp₁ hv₂).call (c₂ := 8) subset_rfl
            fun _ _ ⟨hw3, hf3, hu3⟩ _ =>
              (pageWriteOwner_framed hw3 hvL (hf3 ▸ hf2 ▸ hf1 ▸ hfr) _ hp₂ hv₁).mono le_rfl
                fun _ _ ⟨hw4, hf4, hu4⟩ =>
                  ⟨rfl, hw4, hf4.trans (hf3.trans (hf2.trans hf1)), by
                    rw [hu4, hu3, hu2, hu1]
                    rfl⟩

/-- Valid-state specialization of `pageSwapPhysPagesDirProg_framedTriple` deriving directory and
owner-page bounds from `p₁, p₂ < totalPages ≤ L.maxPages` and preserving `arenaPairAt`. -/
theorem pageSwapPhysPagesDirProg_of_valid {L : PageArenaLayout} {s : Memory.State} {p₁ p₂ : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid)
    (htp : (extractPagePair L s.mem).totalPages ≤ L.maxPages)
    (hp₁ : p₁ < (extractPagePair L s.mem).totalPages)
    (hp₂ : p₂ < (extractPagePair L s.mem).totalPages) :
    Memory.FramedTriple L.w s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) 32 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := (extractPagePair L s.mem).swapPhysPages p₁ p₂ } ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  have hov {p} (hp : p < (extractPagePair L s.mem).totalPages) :
      (extractPagePair L s.mem).ownerVp p < L.maxPages := by
    have hpo := (hv.pageOf_owner p hp).1
    have htot : (extractPagePair L s.mem).totalPages =
        (extractPagePair L s.mem).fullPages false + (extractPagePair L s.mem).fullPages true := rfl
    cases hs : (extractPagePair L s.mem).ownerSide p <;> rw [hs] at hpo <;> omega
  exact (pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr (lt_of_lt_of_le hp₁ htp)
    (lt_of_lt_of_le hp₂ htp) (hov hp₁) (hov hp₂)).weaken
    (fun _ ha => Or.inl (Or.inl (Or.inr ha))) fun _ _ ⟨_, hwft, hft, hut⟩ hm =>
      ⟨hwft, hft, hut, fun _ hd => arenaPairAt_of_modifies_disjoint hvL.hw_pos hfr
        hvL.disjoint_item_meta.symm (hm.mono fun _ ha => Or.inl (Or.inr ha)) hd⟩

/-! ## Section 3: `pageSwapTailSlotsProg` and `pageMaybeStartJobProg` -/

/-- Swap physical tail slots `(p₁, p₂)` in both `offTail` metadata and physical `itemBase`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 44` memory operations). -/
def pageSwapTailSlotsProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else if p₁ < L.nCap ∧ p₂ < L.nCap then do
      let r₁ ← pure (p₁ % (8 * L.pgB))
      let r₂ ← pure (p₂ % (8 * L.pgB))
      let ow₁ ← pageReadTailOwnerProg (L, r₁)
      let ow₂ ← pageReadTailOwnerProg (L, r₂)
      pageWriteTailResProg ((L, ow₁), r₂)
      pageWriteTailResProg ((L, ow₂), r₁)
      pageWriteTailOwnerProg ((L, r₁), ow₂)
      pageWriteTailOwnerProg ((L, r₂), ow₁)
      pageSwapPhysProg (L, (p₁, p₂))
    else
      pure ()

/-- Confine reads and writes of `pageSwapTailSlotsProg` to `L.tailSet ∪ L.itemSet`. -/
theorem rwConfined_pageSwapTailSlotsProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w)
    (hR : L.tailSet ∪ L.itemSet ⊆ R) (hW : L.tailSet ∪ L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapTailSlotsProg (L, (p₁, p₂))) := by
  have ⟨hRt, hRi⟩ := Set.union_subset_iff.mp hR
  have ⟨hWt, hWi⟩ := Set.union_subset_iff.mp hW
  simp only [pageSwapTailSlotsProg, pure_bind]
  exact .ite (fun _ => .pure _) fun _ => .ite (fun _ =>
    .bind_same ((rwConfined_pageReadTailOwnerProg hw hRt).mono subset_rfl (Set.empty_subset _))
      (.bind_same ((rwConfined_pageReadTailOwnerProg hw hRt).mono subset_rfl (Set.empty_subset _))
        (.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
          (.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
            (.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
              (.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
                (rwConfined_pageSwapPhysProg hw hRi hWi)))))))
    fun _ => .pure _

private theorem tailOwner_prog_bounds {L : PageArenaLayout} {w r : ℕ}
    (hv : L.Valid w) (s' : Memory.State) (hr : r < 8 * L.pgB) :
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).1 ≤ 1 ∧
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).2 < 2 ^ L.ptrB / 2 := by
  have hpow_even : 2 ∣ 2 ^ L.ptrB := dvd_pow_self 2 fun h0 => by
    have := hv.hpgTail
    have := hv.hpgB
    rw [h0, pow_zero] at *
    omega
  rw [clientResult_pageReadTailOwnerProg]
  refine ⟨by cases (extractPagePair L s'.mem).tailOwnerSide r <;> simp, ?_⟩
  simp only [extractPagePair, ite_eq_left hr]
  exact Nat.div_lt_div_of_lt_of_dvd hpow_even (readPacked_lt _ _ _ _ _)

/-- Exact width-oblivious Word-RAM realization of `pageSwapTailSlotsProg`. -/
theorem realizesBounded_pageSwapTailSlots :
    RealizesBounded .exact pageSwapTailSlotsProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadTailOwner, realizesBounded_pageWriteTailRes,
    realizesBounded_pageWriteTailOwner, realizesBounded_pageSwapPhys] cases ⟨L, p₁, p₂⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hv.pow_ptrB_le
    have := hv.hpgTail
    have hw := hv.hwEq ▸ hv.hw_pos
    have h1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have h2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have hf_wtr (sb k val s') := (rwConfined_pageWriteTailResProg (L := L) (sb := sb) (k := k)
      (val := val) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hf_wto (res sb ring s') := (rwConfined_pageWriteTailOwnerProg (L := L) (res := res)
      (sb := sb) (k := ring) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadTailOwnerProg, hf_wtr, hf_wto] at *
    have := tailOwner_prog_bounds hv s h1
    have := tailOwner_prog_bounds hv s h2
    first | exact hfr | omega

/-- Framed refinement of `PagePairState.swapTailSlots` on `L.tailSet ∪ L.itemSet` (bounded by
`≤ 44` memory operations). -/
theorem pageSwapTailSlotsProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < L.nCap) (hp₂ : p₂ < L.nCap)
    (hto₁ : (extractPagePair L s.mem).tailOwnerRing (p₁ % (8 * L.pgB)) < 4 * L.pgB)
    (hto₂ : (extractPagePair L s.mem).tailOwnerRing (p₂ % (8 * L.pgB)) < 4 * L.pgB) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    Memory.FramedTriple L.w s (pageSwapTailSlotsProg (L, (p₁, p₂))) 44 (L.tailSet ∪ L.itemSet)
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only [pageSwapTailSlotsProg]
  by_cases heq : p₁ = p₂
  · subst p₂
    rw [ite_eq_left rfl, PagePairState.swapTailSlots_self]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩
  · have hm1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hm2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hsub : L.tailSet ⊆ L.tailSet ∪ L.itemSet := Set.subset_union_left
    have _ := pageReadTailOwnerProg_framedTriple hvL hfr (res := p₁ % (8 * L.pgB))
    have _ := pageReadTailOwnerProg_framedTriple hvL hfr (res := p₂ % (8 * L.pgB))
    rw [ite_eq_right heq, ite_eq_left ⟨hp₁, hp₂⟩, pure_bind, pure_bind,
      PagePairState.swapTailSlots_of_ne _ heq]
    change Memory.FramedTriple _ _ _ (2 + (2 + 40)) _ _
    iterate 2 framed_triple_step
    refine (pageWriteTailRes_framed hwf hvL hfr _ hto₁ hm2).call (c₂ := 36) hsub
      fun _ _ ⟨hw1, hf1, hu1, ha1⟩ _ =>
        (pageWriteTailRes_framed hw1 hvL (hf1 ▸ hfr) _ hto₂ hm1).call (c₂ := 32) hsub
          fun _ _ ⟨hw2, hf2, hu2, ha2⟩ _ =>
            (pageWriteTailOwner_framed hw2 hvL (hf2 ▸ hf1 ▸ hfr) _ hm1 hto₂).call (c₂ := 28) hsub
              fun _ _ ⟨hw3, hf3, hu3, ha3⟩ _ =>
                (pageWriteTailOwner_framed hw3 hvL (hf3 ▸ hf2 ▸ hf1 ▸ hfr) _ hm2 hto₁).call
                  (c₂ := 24) hsub fun _ _ ⟨hw4, hf4, hu4, ha4⟩ _ => ?_
    have hf14 := hf4.trans (hf3.trans (hf2.trans hf1))
    refine (pageSwapPhysProg_spec hw4 hvL (hf14 ▸ hfr) hp₁ hp₂).weaken Set.subset_union_right
      fun _ _ ⟨hw5, hf5, hu5, ha5⟩ _ => ⟨rfl, hw5, hf5.trans hf14, ?_, fun d hd => ?_⟩
    · rw [hu5, hu4, hu3, hu2, hu1]
      dsimp only [extractPageUnperm]
      simp only [hps]
    · exact (ha5 d).trans (applySwaps_eqOn
        (fun j hj => (ha4 j hj).trans ((ha3 j hj).trans ((ha2 j hj).trans (ha1 j hj))))
        (fun _ hsw => List.mem_singleton.mp hsw ▸ ⟨hp₁, hp₂⟩) hd)

/-- Valid-state specialization of `pageSwapTailSlotsProg_framedTriple` swapping `tailPhys side t`
with any active tail slot `p₂ ∈ [totalPages * L.pgB, totalItems)` over `L.ownedSet`. -/
theorem pageSwapTailSlotsProg_of_valid {L : PageArenaLayout} {s : Memory.State} {t p₂ : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) (ht : t < (extractPagePair L s.mem).tailCount side)
    (hp₂_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤ p₂)
    (hp₂_hi : p₂ < (extractPagePair L s.mem).totalItems) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots (u.st.tailPhys side t) p₂
    Memory.FramedTriple L.w s
      (pageSwapTailSlotsProg (L, (u.st.tailPhys side t, p₂))) 44 L.ownedSet fun _ t' =>
      Memory.WellFormed L.w t' ∧ t'.frontier = s.frontier ∧
      extractPageUnperm L t'.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      ∀ d < L.nCap, arenaPairAt L t'.mem d = applySwaps res.2 (arenaPairAt L s.mem) d :=
  have hp₁_hi := hv.tail_lt side t ht
  (pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps (lt_of_lt_of_le hp₁_hi hti)
    (lt_of_lt_of_le hp₂_hi hti)
    (hps ▸ (hv.tail_owner _ (denseOfCirc_ge _ _ _) hp₁_hi).1)
    (hps ▸ (hv.tail_owner _ (hps.symm ▸ hp₂_lo) hp₂_hi).1)).weaken
    (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr) fun _ _ ⟨_, h⟩ _ => h

/-- 3-word job specification returned by the side-job launcher checks (`kind = 0` for none;
`1 = promote`, `2 = demoteSwap`, `3 = demoteBuild`). -/
private structure PageJobWord where
  kind : ℕ
  side : ℕ
  cur : ℕ

private word_enc_structure encPageJobWord : PageJobWord where
  kind : wordWords, side : wordWords, cur : wordWords

private instance : WordEncoding PageJobWord := ⟨3, encPageJobWord⟩

private abbrev encodePageJobWord : Option PageJob → PageJobWord
  | none => ⟨0, 0, 0⟩
  | some j => ⟨encodePageJobKind j, encodePageJobSide j, encodePageJobCur j⟩

private def pageStartDemoteCheckProg :
    PageArenaLayout × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | (L, ((sb, qs), qTot)) => do
    let pLast ← pageReadPageOfProg (L, (sb, qs - 1))
    if pLast = qTot - 1 then
      pure ⟨3, sb, 0⟩
    else
      pure ⟨2, sb, 0⟩

private theorem realizesBounded_pageStartDemoteCheck :
    RealizesBounded .exact pageStartDemoteCheckProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, ((_, qs), qTot)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < qs ∧ 0 < qTot) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadPageOf] cases ⟨L, ⟨sb, qs⟩, qTot⟩
  all_goals
    obtain ⟨hv, hfr, _, _⟩ := h
    wram_omega [pageRealizeBounds hv hfr hmem]

private def pageStartSideCheckProg :
    (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | ((L, sb), ((q0, q1), r)) =>
    if 11 * L.pgB ≤ 4 * r then
      pure ⟨1, sb, 0⟩
    else
      let qs := if sb = 0 then q0 else q1
      if 0 < qs ∧ 4 * r ≤ 5 * L.pgB then
        pageStartDemoteCheckProg (L, ((sb, qs), q0 + q1))
      else
        pure ⟨0, 0, 0⟩

private theorem realizesBounded_pageStartSideCheck :
    RealizesBounded .exact pageStartSideCheckProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w ((L, _), ((q0, q1), r)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 ≤ L.maxPages ∧ r < 4 * L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageStartDemoteCheck] cases ⟨⟨L, sb⟩, ⟨⟨q0, q1⟩, r⟩⟩
  all_goals
    obtain ⟨hv, hfr, _, _⟩ := h
    (try split_ifs at *) <;> wram_omega [pageRealizeBounds hv hfr hmem]

private def pageStartSideProg : PageArenaLayout × ℕ → Memory.Prog PageJobWord
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r ← Memory.read (L.hdrBase + if sb = 0 then 5 else 6)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages ∧ r < 4 * L.pgB then
      pageStartSideCheckProg ((L, sb), (fp, r))
    else
      pure ⟨0, 0, 0⟩

private theorem rwConfined_pageStartSideProg {L : PageArenaLayout} {sb : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.hdrSet ∪ L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideProg (L, sb)) :=
  have hh {k} (hk : k < 14) : L.hdrBase + k ∈ R := hR (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)
  .bind_same (rwConfined_pageReadScalarPairProg _ _ (hh (by decide)) (hh (by decide)))
    (.read_bind (by split_ifs <;> exact hh (by decide))
      (.ite (fun _ => .ite (fun _ => .pure _) fun _ =>
        .ite (fun _ => .bind_same
          (rwConfined_pageReadPageOfProg hw (Set.subset_union_right.trans hR))
          (.ite (fun _ => .pure _) fun _ => .pure _)) fun _ => .pure _)
        fun _ => .pure _))

private theorem realizesBounded_pageStartSide :
    RealizesBounded .exact pageStartSideProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageStartSideCheck] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg] at *
    first | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

/-- Realize `PagePairState.maybeStartJob` in `Memory.Prog` (`¬ReadsWidth`, bounded by `≤ 14`
memory operations).

The launcher guards on strict per-side page bounds (`fullPages false < L.maxPages` and
`fullPages true < L.maxPages`, with `fullPages false + fullPages true ≤ L.maxPages`); callers with
`totalItems ≤ L.nCap` satisfy `totalPages + 2 ≤ L.maxPages` via `totalPages_add_two_le`
and hence the stronger `totalPages < L.maxPages` premise of `pageMaybeStartJobProg_framedTriple`. -/
def pageMaybeStartJobProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let j0 ← pageStartSideProg (L, 0)
      if j0.kind ≠ 0 then
        pageWriteJobProg L.hdrBase j0.kind j0.side j0.cur
      else do
        let j1 ← pageStartSideProg (L, 1)
        if j1.kind ≠ 0 then
          pageWriteJobProg L.hdrBase j1.kind j1.side j1.cur
        else
          pure ()
    else
      pure ()

/-- Confine reads of `pageMaybeStartJobProg` to `L.hdrSet ∪ L.dirSet` and writes to `L.hdrSet`. -/
theorem rwConfined_pageMaybeStartJobProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.hdrSet ∪ L.dirSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageMaybeStartJobProg L) :=
  have hss {sb s'} := (rwConfined_pageStartSideProg (sb := sb) (s := s') hw hR).mono
    subset_rfl (Set.empty_subset W)
  have hwj {a b c s'} := rwConfined_pageWriteHdrTriple (L := L) (R := R) (s := s')
    (v₁ := a) (v₂ := b) (v₃ := c) hW (k₁ := 9) (k₂ := 10) (k₃ := 11)
    (by decide) (by decide) (by decide)
  .read_bind (hR (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
    (.ite (fun _ => .bind_same hss (.ite (fun _ => hwj) fun _ =>
      .bind_same hss (.ite (fun _ => hwj) fun _ => .pure _))) fun _ => .pure _)

/-- Exact width-oblivious Word-RAM realization of `pageMaybeStartJobProg`. -/
theorem realizesBounded_pageMaybeStartJob :
    RealizesBounded .exact pageMaybeStartJobProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageStartSide, realizesBounded_pageWriteScalarTriple]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hst (sb : ℕ) := (rwConfined_pageStartSideProg (L := d) (sb := sb) (s := s)
      (hv.hwEq ▸ hv.hw_pos) subset_rfl).clientState_eq_of_empty (w := 0)
    simp only [hst] at *
    first | exact hv | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem pageStartSideProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool)
    (htc : (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    Memory.FramedTriple L.w s (pageStartSideProg (L, if side then 1 else 0)) 5 ∅
      fun r t => r = encodePageJobWord ((extractPagePair L s.mem).startSideJob side) ∧
        t = s := by
  set st := extractPagePair L s.mem
  have hsum : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hq0 : st.fullPages false < L.maxPages := by omega
  have hq1 : st.fullPages true < L.maxPages := by omega
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hrp := pageReadScalarPairProg_framedTriple (w := L.w) (a₁ := L.hdrBase + 3)
    (a₂ := L.hdrBase + 4) (s := s) (by omega) (by omega)
  have hrpo := pageReadPageOfProg_framedTriple hvL hfr side (vp := st.fullPages side - 1)
  have hf0 : s.mem (L.hdrBase + 3) = st.fullPages false := rfl
  have hf1 : s.mem (L.hdrBase + 4) = st.fullPages true := rfl
  have hr_eq : s.mem (L.hdrBase + if (if side then 1 else 0) = 0 then 5 else 6) =
      st.tailCount side := by cases side <;> rfl
  have hqs_eq : (if (if side then 1 else 0) = 0 then st.fullPages false else st.fullPages true) =
      st.fullPages side := by cases side <;> rfl
  have hcond : st.fullPages false < L.maxPages ∧ st.fullPages true < L.maxPages ∧
      st.fullPages false + st.fullPages true ≤ L.maxPages ∧ st.tailCount side < 4 * L.pgB :=
    ⟨hq0, hq1, by omega, htc⟩
  have hread : L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) < s.frontier := by
    cases side <;> simp <;> omega
  unfold pageStartSideProg pageStartSideCheckProg pageStartDemoteCheckProg
    PagePairState.startSideJob
  framed_triple [hf0, hf1, hr_eq, hqs_eq, hcond, hps, and_self]
  all_goals exact ⟨by
    cases side <;>
      dsimp only [encodePageJobWord, encodePageJobKind, encodePageJobSide, encodePageJobCur] <;>
      simp [st, PagePairState.totalPages, *], rfl⟩

private theorem pageWriteJobProg_framed_of_startSide {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {side : Bool} {j : PageJob}
    (hj : (extractPagePair L s.mem).startSideJob side = some j) {k : ℕ} (hk : 3 ≤ k)
    (elseBranch : Memory.Prog Unit) :
    let u := extractPageUnperm L s.mem
    let jw := encodePageJobWord (some j)
    Memory.FramedTriple L.w s
      (if jw.kind ≠ 0 then pageWriteJobProg L.hdrBase jw.kind jw.side jw.cur else elseBranch)
      k L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  have ⟨_, hpg_w, _, h32⟩ := hvL.tailBounds
  have h32_w : 32 < 2 ^ L.w := by omega
  obtain ⟨hne, hjk, hjs, hjc⟩ : encodePageJobKind j ≠ 0 ∧ Fits L.w (encodePageJobKind j) ∧
      Fits L.w (encodePageJobSide j) ∧ Fits L.w (encodePageJobCur j) := by
    unfold PagePairState.startSideJob at hj
    split_ifs at hj <;> cases hj <;> cases side <;>
      exact ⟨by decide, lt_trans (by decide) h32_w, lt_trans (by decide) h32_w, Nat.two_pow_pos _⟩
  dsimp only [encodePageJobWord]
  rw [ite_eq_left hne]
  exact ((pageWriteJobProg_framedTriple hvL hfr hjk hjs hjc
    Set.Subset.rfl).wellFormed hwf).mono hk fun _ _ ⟨⟨hr, hft, hut⟩, hwft⟩ =>
      ⟨hr, hwft, hft, by
        rw [hut, decodePageJob_encodePageJob]
        rfl⟩

/-- Framed refinement of `PagePairState.maybeStartJob` (bounded by `≤ 14` memory operations).

The `hmp : totalPages < L.maxPages` hypothesis ensures both `fullPages false` and `fullPages true`
lie strictly below `L.maxPages`, matching the launcher's guard (`totalItems ≤ L.nCap` implies
`totalPages + 2 ≤ L.maxPages` by `totalPages_add_two_le`). -/
theorem pageMaybeStartJobProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (htc : ∀ side, (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageMaybeStartJobProg L) 14 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.maybeStartJob, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only [extractPageUnperm]
  have hs0 := pageStartSideProg_framed hvL hfr false (htc false) hps hmp
  have hs1 := pageStartSideProg_framed hvL hfr true (htc true) hps hmp
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageMaybeStartJobProg
  refine (Memory.FramedTriple.read_bind (by omega)
    (?_ : Memory.FramedTriple L.w s _ 13 L.hdrSet _)).mono (by decide) fun _ _ h => h
  by_cases hidle : (extractPagePair L s.mem).job = .idle
  · rw [PagePairState.maybeStartJob_of_idle hidle,
      ite_eq_left ((decodePageJob_eq_idle_iff _ _ _).mp hidle)]
    refine (hs0.call_eq (Set.empty_subset _)
      (?_ : Memory.FramedTriple L.w s _ 8 L.hdrSet _)).mono (by decide) fun _ _ h => h
    cases hst0 : (extractPagePair L s.mem).startSideJob false with
    | some j =>
      exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst0 (k := 8) (by decide) _
    | none =>
      rw [show (if (encodePageJobWord none).kind ≠ 0 then _ else _) = _
          from ite_eq_right (by decide)]
      refine (hs1.call_eq (Set.empty_subset _)
        (?_ : Memory.FramedTriple L.w s _ 3 L.hdrSet _)).mono (by decide) fun _ _ h => h
      cases hst1 : (extractPagePair L s.mem).startSideJob true with
      | none =>
        rw [show (if (encodePageJobWord none).kind ≠ 0 then _ else _) = _
            from ite_eq_right (by decide)]
        exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩
      | some j =>
        exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst1 le_rfl _
  · rw [PagePairState.maybeStartJob_of_ne_idle hidle,
      ite_eq_right (fun h => hidle ((decodePageJob_eq_idle_iff _ _ _).mpr h))]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩

/-- `L.ownedSet`-framed `pageMaybeStartJobProg` deriving `totalPages < L.maxPages` from
`totalItems ≤ L.nCap` and preserving `arenaPairAt`. -/
theorem pageMaybeStartJobProg_owned {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (htc : ∀ side, (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    Memory.FramedTriple L.w s (pageMaybeStartJobProg L) 14 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := (extractPageUnperm L s.mem).st.maybeStartJob } ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d :=
  have htp := totalPages_add_two_le hvL hps hti
  (pageMaybeStartJobProg_framedTriple hwf hvL hfr htc hps (by omega)).weaken
    (fun _ ha => Or.inl (Or.inl (Or.inl ha))) fun _ _ ⟨_, hwft, hft, hut⟩ hm =>
      ⟨hwft, hft, hut, fun _ hd =>
        arenaPairAt_of_modifies_disjoint hvL.hw_pos hfr hvL.hdisjHdrItem hm hd⟩

/-- Frontier-invariance bundle for allocation-free `PageArena` primitives, for `simp only` in
downstream `realize` side goals. -/
theorem pagePrim_frontier_eq {L : PageArenaLayout} (hw : 0 < L.w) :
    (∀ x s, ((Memory.spec 0).clientState s (pageWriteScalarTripleProg x)).frontier = s.frontier) ∧
    (∀ p v s, ((Memory.spec 0).clientState s (pageWritePageOfProg ((L, p), v))).frontier =
      s.frontier) ∧
    (∀ P p s, ((Memory.spec 0).clientState s (pageWriteOwnerProg ((L, P), p))).frontier =
      s.frontier) ∧
    (∀ p v s, ((Memory.spec 0).clientState s (pageWriteTailResProg ((L, p), v))).frontier =
      s.frontier) ∧
    (∀ r p s, ((Memory.spec 0).clientState s (pageWriteTailOwnerProg ((L, r), p))).frontier =
      s.frontier) ∧
    (∀ p s, ((Memory.spec 0).clientState s (pageSwapPhysProg (L, p))).frontier = s.frontier) ∧
    (∀ p s, ((Memory.spec 0).clientState s (pageSwapPhysPagesDirProg (L, p))).frontier =
      s.frontier) ∧
    (∀ p s, ((Memory.spec 0).clientState s (pageSwapTailSlotsProg (L, p))).frontier =
      s.frontier) ∧
    (∀ p s, ((Memory.spec 0).clientState s (pageTailPhysBoundedProg (L, p))).frontier =
      s.frontier) ∧
    (∀ s, ((Memory.spec 0).clientState s (pageMaybeStartJobProg L)).frontier = s.frontier) :=
  ⟨fun ⟨⟨_, _, _⟩, _, _, _⟩ _ => (rwConfined_pageWriteScalarTripleProg (R := Set.univ)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).frontier_eq,
   fun ⟨_, _⟩ _ _ => (rwConfined_pageWritePageOfProg hw subset_rfl subset_rfl).frontier_eq,
   fun _ ⟨_, _⟩ _ => (rwConfined_pageWriteOwnerProg hw subset_rfl subset_rfl).frontier_eq,
   fun ⟨_, _⟩ _ _ => (rwConfined_pageWriteTailResProg hw subset_rfl subset_rfl).frontier_eq,
   fun _ ⟨_, _⟩ _ => (rwConfined_pageWriteTailOwnerProg hw subset_rfl subset_rfl).frontier_eq,
   fun ⟨_, _⟩ _ => (rwConfined_pageSwapPhysProg hw subset_rfl subset_rfl).frontier_eq,
   fun ⟨_, _⟩ _ => (rwConfined_pageSwapPhysPagesDirProg hw subset_rfl subset_rfl).frontier_eq,
   fun ⟨_, _⟩ _ => (rwConfined_pageSwapTailSlotsProg hw subset_rfl subset_rfl).frontier_eq,
   fun ⟨_, _⟩ _ => (rwConfined_pageTailPhysBoundedProg hw subset_rfl).frontier_eq,
   fun _ => (rwConfined_pageMaybeStartJobProg hw subset_rfl subset_rfl).frontier_eq⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
