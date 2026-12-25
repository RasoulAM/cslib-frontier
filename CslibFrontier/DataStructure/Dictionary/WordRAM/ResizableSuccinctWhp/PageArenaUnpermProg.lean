/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# In-Place Page-Arena Unpermutation (`PageArenaUnpermProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It implements the 4-stage in-place `PageUnpermState`
unpermutation operations atop `PageArenaTickProg`, certifying all programs with
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`. The
program definitions (`pageBeginUnpermBoundedProg`, `pageUnpermStepBoundedProg`,
`pageRunUnpermBatchProg`) are kept opaque outside this module. Concurrent `appendSlot` and
`popBackSlot` operations, `SlotIoProg`, `query`, and the top-level dictionary state live downstream.

1. `pageBeginUnpermBoundedProg` (cost `≤ 10` memory operations): refines
   `PageUnpermState.beginUnperm`.
2. `pageUnpermStepBoundedProg` (cost `≤ 100` memory operations): refines
   `PageUnpermState.unpermStep`.
3. `pageRunUnpermBatchProg` (cost `≤ 100 * fuel` memory operations): refines
   `iterSwaps PageUnpermState.unpermStep fuel`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageBeginUnpermBoundedProg`,
  `pageUnpermStepBoundedProg`, `pageRunUnpermBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.hdr_idle_phase_eq`,
  `pageWriteClean_after`, `readMin_writeClean_framed`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageBeginUnperm`,
  `rwConfined_pageBeginUnpermBoundedProg`, `pageBeginUnpermBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageUnpermStep`,
  `rwConfined_pageUnpermStepBoundedProg`, `pageUnpermStepBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageRunUnpermBatch`,
  `rwConfined_pageRunUnpermBatchProg`, `pageRunUnpermBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory

private theorem hdr_sub_owned {L : PageArenaLayout} : L.hdrSet ⊆ L.ownedSet :=
  fun _ ha => Or.inl (Or.inl (Or.inl ha))

/-- The raw header-word idle test at `hdrBase + 9` picks the same next clean phase (`2` or `1`) as
`(extractPagePair L mem).job = .idle`. -/
theorem hdr_idle_phase_eq (L : PageArenaLayout) (mem : ℕ → ℕ) :
    (if mem (L.hdrBase + 9) = 0 ∨ 4 ≤ mem (L.hdrBase + 9) then 2 else 1) =
      if (extractPagePair L mem).job = .idle then 2 else 1 := by
  simp only [extractPagePair, decodePageJob_eq_idle_iff]

/-- Write the 3-word clean-progress header tuple `(cleanPhase, cleanVp, cleanOff)` at
`hb + 0`, `hb + 1`, and `hb + 12`. -/
@[expose] def pageWriteCleanProg (hb ph cvp coff : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 0, (hb + 1, hb + 12)), (ph, (cvp, coff)))

/-- Confine writes of `pageWriteCleanProg` to any set containing `L.hdrSet`. -/
theorem rwConfined_pageWriteCleanProg {L : PageArenaLayout} {ph cvp coff : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteCleanProg L.hdrBase ph cvp coff) :=
  rwConfined_pageWriteHdrTriple hW (by decide) (by decide) (by decide)

/-- Framed postcondition over `S ⊇ L.hdrSet` for `pageWriteCleanProg`, preserving `arenaPairAt`. -/
theorem pageWriteClean_owned_framed {L : PageArenaLayout} {s : Memory.State}
    {S : Set ℕ} (hsub : L.hdrSet ⊆ S) {ph cvp coff c : ℕ} (hc : 3 ≤ c)
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hph : Fits L.w ph) (hcvp : Fits L.w cvp) (hcoff : Fits L.w coff) :
    let st := extractPagePair L s.mem
    Memory.FramedTriple L.w s (pageWriteCleanProg L.hdrBase ph cvp coff) c S
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨st, ph, cvp, coff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d :=
  (((pageWriteHdrTriple_framedTriple (k₁ := 0) (k₂ := 1) (k₃ := 12) hfr (by decide) (by decide)
    (by decide) hph hcvp hcoff).wellFormed hwf).weaken hsub fun _ _ ⟨⟨hft, hh, hout⟩, hwft⟩ _ =>
      ⟨rfl, hwft, hft, by
        rw [extractPageUnperm_of_clean hvL.hw_pos
          (fun k hk1 hk2 => by
            rw [hh, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
          (hout hvL.hdisjHdrDir) (hout hvL.hdisjHdrTail), hh, hh, hh]
        rfl,
      fun _ hd => arenaPairAt_congr hvL.hw_pos (hout hvL.hdisjHdrItem) hd⟩).mono
    hc fun _ _ h => h

/-- Compose `pageWriteCleanProg` (`ph ≤ 4`) after an intermediate state `t₁` over `L.ownedSet`,
transporting `frontier`, `extractPagePair`, and `arenaPairAt` back to `s`. -/
theorem pageWriteClean_after {L : PageArenaLayout} {s t₁ : Memory.State}
    {st' : PagePairState} {f : ℕ → ℕ × ℕ} {ph cvp coff c : ℕ}
    (hwf₁ : Memory.WellFormed L.w t₁) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hfr₁ : t₁.frontier = s.frontier) (hst₁ : extractPagePair L t₁.mem = st')
    (har₁ : ∀ d < L.nCap, arenaPairAt L t₁.mem d = f d)
    (hph : ph ≤ 4) (hcvp : Fits L.w cvp) (hcoff : Fits L.w coff) (hc : 3 ≤ c) :
    Memory.FramedTriple L.w t₁ (pageWriteCleanProg L.hdrBase ph cvp coff) c L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨st', ph, cvp, coff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = f d :=
  (pageWriteClean_owned_framed hdr_sub_owned hc hwf₁ hvL (hfr₁ ▸ hfr)
    (by wram_omega [pageRealizeBounds hvL (hfr₁ ▸ hfr) hwf₁]) hcvp hcoff).mono le_rfl
    fun _ _ ⟨hr, hwft, hft, hut, har⟩ =>
      ⟨hr, hwft, hft.trans hfr₁, hst₁ ▸ hut, fun d hd => (har d hd).trans (har₁ d hd)⟩

/-- Read header slot `k < 14` and clamp `cvp` via `pageWriteCleanProg L.hdrBase ph (min cvp q) 0`
after an intermediate state `t₁` over `L.ownedSet`. -/
theorem readMin_writeClean_framed {L : PageArenaLayout} {s t₁ : Memory.State}
    {st' : PagePairState} {f : ℕ → ℕ × ℕ} {k ph cvp q' c : ℕ}
    (hwf₁ : Memory.WellFormed L.w t₁) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hfr₁ : t₁.frontier = s.frontier) (hst₁ : extractPagePair L t₁.mem = st')
    (har₁ : ∀ d < L.nCap, arenaPairAt L t₁.mem d = f d)
    (hk : k < 14) (hq : t₁.mem (L.hdrBase + k) = q') (hph : ph ≤ 4) (hc : 4 ≤ c) :
    Memory.FramedTriple L.w t₁
      (Memory.read (L.hdrBase + k) >>= fun q => pageWriteCleanProg L.hdrBase ph (min cvp q) 0)
      c L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨st', ph, min cvp q', 0⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = f d := by
  have hhdr : L.hdrBase + 14 ≤ t₁.frontier := hfr₁ ▸ hfr.1
  refine Memory.FramedTriple.mono (Memory.FramedTriple.read_bind (c := 3) (by omega) ?_) hc
    fun _ _ => id
  subst q'
  exact pageWriteClean_after hwf₁ hvL hfr hfr₁ hst₁ har₁ hph
    (lt_of_le_of_lt (min_le_right _ _) (hwf₁.mem_fits _)) (Nat.two_pow_pos _) le_rfl

/-! ## In-Place Unpermutation (`beginUnperm`, `unpermStep`, `runUnpermBatch`) -/

/-- Begin in-place unpermutation once `cleanPhase = 0` and `virtLen false = 0`, refining
`PageUnpermState.beginUnperm` (`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 10` memory
operations). -/
def pageBeginUnpermBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let fp0 ← Memory.read (L.hdrBase + 3)
    let rc0 ← Memory.read (L.hdrBase + 5)
    let jk ← Memory.read (L.hdrBase + 9)
    if ph = 0 ∧ fp0 = 0 ∧ rc0 = 0 then
      pageWriteCleanProg L.hdrBase (if jk = 0 ∨ 4 ≤ jk then 2 else 1) 0 0
    else
      pure ()

theorem rwConfined_pageBeginUnpermBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hR : L.hdrSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageBeginUnpermBoundedProg L) :=
  have hhR {k} (hk : k < 14) : L.hdrBase + k ∈ R := hR ⟨Nat.le_add_right _ _, by omega⟩
  Memory.RWConfined.read_bind (hhR (by decide)) (Memory.RWConfined.read_bind (hhR (by decide))
    (Memory.RWConfined.read_bind (hhR (by decide)) (Memory.RWConfined.read_bind (hhR (by decide))
      (Memory.RWConfined.ite (fun _ => rwConfined_pageWriteCleanProg hW)
        fun _ => Memory.RWConfined.pure _))))

theorem realizesBounded_pageBeginUnperm :
    RealizesBounded .exact pageBeginUnpermBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteScalarTriple]
  all_goals wram_omega [pageRealizeBounds h.1 h.2 hmem]

theorem pageBeginUnpermBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hps : 0 < (extractPagePair L s.mem).pageSize) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageBeginUnpermBoundedProg L) 10 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = u.beginUnperm ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hvl0 : s.mem (L.hdrBase + 3) = 0 ∧ s.mem (L.hdrBase + 5) = 0 ↔
      u.st.virtLen false = 0 := by
    change _ ↔ s.mem (L.hdrBase + 3) * u.st.pageSize + s.mem (L.hdrBase + 5) = 0
    exact ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], fun hsum =>
      ⟨(Nat.mul_eq_zero.mp (by omega : s.mem (L.hdrBase + 3) * u.st.pageSize = 0)).resolve_right
        hps.ne', by omega⟩⟩
  unfold pageBeginUnpermBoundedProg
  rw [PageUnpermState.beginUnperm_def]
  dsimp only
  by_cases hc : s.mem (L.hdrBase + 0) = 0 ∧ s.mem (L.hdrBase + 3) = 0 ∧
      s.mem (L.hdrBase + 5) = 0
  · rw [ite_eq_left ⟨hc.1, hvl0.mp hc.2⟩]
    refine (?_ : Memory.FramedTriple L.w s _ ((((3 + 1) + 1) + 1) + 1) L.hdrSet _).mono
      (by decide) fun _ _ h => h
    iterate 4 framed_triple_step
    rw [ite_eq_left hc, hdr_idle_phase_eq]
    exact pageWriteClean_owned_framed subset_rfl le_rfl hwf hvL hfr
      (by split_ifs <;> wram_omega [pageRealizeBounds hvL hfr hwf])
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  · rw [ite_eq_right (fun ⟨h1, h2⟩ => hc ⟨h1, hvl0.mpr h2⟩)]
    framed_walk [ite_eq_right hc]
    exact ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermPhase1Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 2 (min cvp q1) 0
    else do
      pageTickBoundedProg L
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 1 (min cvp q1) 0

private theorem realizesBounded_pageUnpermPhase1 :
    RealizesBounded .exact pageUnpermPhase1Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTick, realizesBounded_pageWriteScalarTriple] cases ⟨L, cvp⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hf1 := (rwConfined_pageTickBoundedProg (L := L) (hv.hwEq ▸ hv.hw_pos)
      subset_rfl subset_rfl).frontier_eq (w := 0) (s := s)
    simp only [hf1] at *
    wram_omega [pageRealizeBounds hv hfr hmem]

private abbrev PageUnpermStepPost (L : PageArenaLayout) (s : Memory.State)
    (res : PageUnpermState × List PhysSwap) (r : Unit) (t : Memory.State) : Prop :=
  r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
    extractPageUnperm L t.mem = res.1 ∧
    ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d

private theorem pageUnpermPhase1Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp1 : (extractPageUnperm L s.mem).cleanPhase = 1) :
    Memory.FramedTriple L.w s
      (pageUnpermPhase1Prog (L, (extractPageUnperm L s.mem).cleanVp)) 85 L.ownedSet
      (PageUnpermStepPost L s (extractPageUnperm L s.mem).unpermStep) := by
  have hhdr := hfr.1
  dsimp only [pageUnpermPhase1Prog]
  rw [PageUnpermState.unpermStep_def, ite_eq_left hp1]
  refine Memory.FramedTriple.read_bind (c := 84) (by omega) ?_
  by_cases hid : (extractPageUnperm L s.mem).st.job = .idle
  · rw [ite_eq_left ((decodePageJob_eq_idle_iff _ _ _).mp hid), ite_eq_left hid]
    exact readMin_writeClean_framed hwf hvL hfr rfl rfl (fun _ _ => rfl)
      (by decide) rfl (by decide) (by decide)
  · rw [ite_eq_right (mt (decodePageJob_eq_idle_iff _ _ _).mpr hid), ite_eq_right hid]
    have hwb := hi.wb_boundary (Or.inl (by omega))
    exact (pageTickBoundedProg_framedTriple hwf hvL hfr hwb.valid hwb.jobValid hps hti).call
      (c₂ := 4) subset_rfl fun _ _ ⟨_, hw1, hf1, hu1, ha1⟩ _ =>
        readMin_writeClean_framed hw1 hvL hfr hf1 (congrArg PageUnpermState.st hu1) ha1
          (by decide) (congrArg (fun x => x.st.fullPages true) hu1) (by decide) le_rfl

private def pageUnpermPhase2WorkProg : PageArenaLayout × (ℕ × ℕ × ℕ) → Memory.Prog Unit
  | (L, (cvp, coff, pCur)) =>
    if pCur < L.maxPages ∧ pCur < L.nCap / L.pgB then
      if coff < L.pgB then do
        pageSwapPhysProg (L, (pCur * L.pgB + coff, cvp * L.pgB + coff))
        pageWriteCleanProg L.hdrBase 2 cvp (coff + 1)
      else do
        pageSwapPhysPagesDirProg (L, (pCur, cvp))
        pageMaybeStartJobProg L
        let jk' ← Memory.read (L.hdrBase + 9)
        let q1' ← Memory.read (L.hdrBase + 4)
        pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min (cvp + 1) q1') 0
    else
      pure ()

private theorem realizesBounded_pageUnpermPhase2Work :
    RealizesBounded .exact pageUnpermPhase2WorkProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, cvp, _, _) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ cvp < L.maxPages ∧ cvp < L.nCap / L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageSwapPhys, realizesBounded_pageSwapPhysPagesDir,
    realizesBounded_pageMaybeStartJob, realizesBounded_pageWriteScalarTriple]
    cases ⟨L, cvp, coff, pCur⟩
  all_goals
    obtain ⟨hv, hfr, _, _⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first | exact hfr | wram_omega [hb] | stride_omega [hb]

private def pageUnpermPhase2Prog : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (cvp, coff)) => do
    let q1 ← Memory.read (L.hdrBase + 4)
    if coff = 0 ∧ q1 ≤ cvp then
      pageWriteCleanProg L.hdrBase 3 0 0
    else if cvp < L.maxPages ∧ cvp < L.nCap / L.pgB then do
      let pCur ← pageReadPageOfProg (L, (1, cvp))
      if coff = 0 ∧ pCur = cvp then
        pageWriteCleanProg L.hdrBase 2 (cvp + 1) 0
      else
        pageUnpermPhase2WorkProg (L, (cvp, coff, pCur))
    else
      pure ()

private theorem realizesBounded_pageUnpermPhase2 :
    RealizesBounded .exact pageUnpermPhase2Prog
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadPageOf, realizesBounded_pageWriteScalarTriple,
    realizesBounded_pageUnpermPhase2Work]
  all_goals
    rcases d with ⟨L, cvp, coff⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    try rw [clientState_pageReadPageOfProg] at *
    first | exact hv | exact hfr | assumption | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem pageUnpermPhase2_slotBounds {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {cvp off : ℕ} (hcvp : cvp < (extractPagePair L s.mem).fullPages true) (hoff : off < L.pgB) :
    let st := extractPagePair L s.mem
    (cvp < L.maxPages ∧ cvp < L.nCap / L.pgB) ∧
    (st.pageOf true cvp < L.maxPages ∧ st.pageOf true cvp < L.nCap / L.pgB) ∧
    st.pageOf true cvp * L.pgB + off < L.nCap ∧ cvp * L.pgB + off < L.nCap ∧
    st.totalPages ≤ L.maxPages ∧ Fits L.w (cvp + 1) ∧ Fits L.w (off + 1) := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hcvp_tp : cvp < (extractPagePair L s.mem).totalPages :=
    lt_of_lt_of_le hcvp (Nat.le_add_left _ _)
  have hpcur := hv.page_lt true cvp hcvp
  obtain ⟨hp1, _, hd1⟩ := pageSlot_lt_nCap hps hti hpcur hoff
  obtain ⟨hp2, _, hd2⟩ := pageSlot_lt_nCap hps hti hcvp_tp hoff
  have hb := pageRealizeBounds hvL hfr hwf
  exact ⟨⟨by omega, hd2⟩, ⟨by omega, hd1⟩, hp1, hp2, by omega,
    by wram_omega [hb], by wram_omega [hb]⟩

private theorem pageUnpermPhase2Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, u.cleanOff))) 85 L.ownedSet
      (PageUnpermStepPost L s u.unpermStep) := by
  dsimp only [pageUnpermPhase2Prog, pageUnpermPhase2WorkProg]
  set u := extractPageUnperm L s.mem
  have hhdr := hfr.1
  have hps' : u.st.pageSize = L.pgB := hps
  simp only [PageUnpermState.unpermStep_def, hp2, hps', ↓reduceIte, Nat.reduceEqDiff]
  refine Memory.FramedTriple.read_bind (c := 84) (by omega) (.ite (fun hdone => ?_) fun hdone => ?_)
  · rw [ite_eq_left hdone.1, ite_eq_left (show u.st.fullPages true ≤ u.cleanVp from hdone.2)]
    exact pageWriteClean_after hwf hvL hfr rfl rfl (fun _ _ => rfl)
      (by decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide)
  · have hvp : u.cleanVp < u.st.fullPages true := if h0 : u.cleanOff = 0 then
      Nat.lt_of_not_ge fun h => hdone ⟨h0, h⟩ else (hi.phase2_pos hp2 (Nat.pos_of_ne_zero h0)).1
    obtain ⟨hcg, hpg, _, _, htp, hcw, _⟩ :=
      pageUnpermPhase2_slotBounds hwf hvL hfr hi.valid hps hti hvp hvL.pgB_pos
    rw [ite_eq_left hcg, ite_eq_right (Nat.not_le_of_gt hvp)]
    refine (pageReadPageOfProg_framedTriple hvL hfr true (vp := u.cleanVp)).call_eq (c₂ := 82)
      (Set.empty_subset _) (.ite (fun hpeq => ?_) fun hpeq => ?_)
    · rw [ite_eq_left hpeq.1, ite_eq_left (show u.st.pageOf true u.cleanVp = u.cleanVp from hpeq.2)]
      exact pageWriteClean_after hwf hvL hfr rfl rfl (fun _ _ => rfl)
        (by decide) hcw (Nat.two_pow_pos _) (by decide)
    · rw [ite_eq_left hpg]
      by_cases hlt : u.cleanOff < L.pgB
      · obtain ⟨_, _, hp1, hp2', _, _, how⟩ :=
          pageUnpermPhase2_slotBounds hwf hvL hfr hi.valid hps hti hvp hlt
        have hsw := (pageSwapPhysProg_spec hwf hvL hfr hp1 hp2').call (c₂ := 58)
          Set.subset_union_right fun _ _ ⟨w1, f1, u1, a1⟩ _ => pageWriteClean_after w1 hvL hfr f1
            (congrArg PageUnpermState.st u1) (fun d _ => a1 d) (by decide : 2 ≤ 4)
            (hwf.mem_fits (L.hdrBase + 1)) how (by decide)
        by_cases hco : u.cleanOff = 0
        · rw [ite_eq_left hlt, ite_eq_left hco,
            ite_eq_right (fun h : u.st.pageOf true u.cleanVp = u.cleanVp => hpeq ⟨hco, h⟩), hco]
          rwa [hco] at hsw
        · rw [ite_eq_left hlt, ite_eq_right hco, ite_eq_left hlt]
          exact hsw
      · simp only [hlt, show u.cleanOff ≠ 0 from fun h => hlt (h ▸ hvL.pgB_pos), ↓reduceIte]
        refine (pageSwapPhysPagesDirProg_of_valid hwf hvL hfr hi.valid htp
          (hi.valid.page_lt true u.cleanVp hvp) (lt_of_lt_of_le hvp (Nat.le_add_left _ _))).call
          (c₂ := 50) subset_rfl fun _ t₁ ⟨w1, f1, u1, a1⟩ _ => ?_
        have hst1 : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st u1
        refine (pageMaybeStartJobProg_owned w1 hvL (f1 ▸ hfr)
          (fun sd => hst1 ▸ hps ▸ hi.valid.tailCount_lt sd) (hst1 ▸ hps) (hst1 ▸ hti)).call
          (c₂ := 35 + 1) subset_rfl fun _ t₂ ⟨w2, f2, u2, a2⟩ _ => ?_
        have hhdr2 : L.hdrBase + 14 ≤ t₂.frontier := f2 ▸ f1 ▸ hfr.1
        have hst2 : extractPagePair L t₂.mem = _ :=
          (congrArg PageUnpermState.st u2).trans (congrArg PagePairState.maybeStartJob hst1)
        framed_triple_step
        rw [hdr_idle_phase_eq, hst2]
        exact readMin_writeClean_framed w2 hvL hfr (f2.trans f1) hst2
          (fun d hd => (a2 d hd).trans (a1 d hd)) (by decide)
          (congrArg (fun x => x.fullPages true) hst2) (by split_ifs <;> decide) (by decide)

private def pageUnpermPhase3Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r1 ← Memory.read (L.hdrBase + 6)
    if r1 ≤ cvp then
      pageWriteCleanProg L.hdrBase 4 cvp 0
    else if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 ∧
        cvp ≤ L.nCap - (fp.1 + fp.2) * L.pgB then do
      let p₁ ← pageTailPhysBoundedProg (L, (1, cvp))
      let p₂ := (fp.1 + fp.2) * L.pgB + cvp
      if p₁ < L.nCap ∧ p₂ < L.nCap then do
        pageSwapTailSlotsProg (L, (p₁, p₂))
        pageWriteCleanProg L.hdrBase 3 (cvp + 1) 0
      else
        pure ()
    else
      pure ()

private theorem realizesBounded_pageUnpermPhase3 :
    RealizesBounded .exact pageUnpermPhase3Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTailPhys,
    realizesBounded_pageSwapTailSlots, realizesBounded_pageWriteScalarTriple] cases ⟨L, cvp⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg,
      pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first | exact hfr | wram_omega [hb] | stride_omega [hb]

/-- Derive the header-level `nCap` partition guards from `pageSize` and `totalItems ≤ L.nCap`. -/
theorem hdr_nCap_guards {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hB : 0 < L.pgB) (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB + mem (L.hdrBase + 5) +
      mem (L.hdrBase + 6) = (extractPagePair L mem).totalItems ∧
    (mem (L.hdrBase + 3) ≤ L.nCap / L.pgB ∧
      mem (L.hdrBase + 4) ≤ L.nCap / L.pgB - mem (L.hdrBase + 3)) ∧
    (mem (L.hdrBase + 5) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ∧
      mem (L.hdrBase + 6) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB -
        mem (L.hdrBase + 5)) := by
  have htot : (extractPagePair L mem).totalItems =
      (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB + mem (L.hdrBase + 5) +
        mem (L.hdrBase + 6) := hps ▸ (extractPagePair L mem).totalItems_eq
  have hle := (Nat.le_div_iff_mul_le hB).mpr (by omega :
    (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap)
  exact ⟨htot.symm, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem pageUnpermPhase3Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp3 : (extractPageUnperm L s.mem).cleanPhase = 3) :
    Memory.FramedTriple L.w s
      (pageUnpermPhase3Prog (L, (extractPageUnperm L s.mem).cleanVp)) 85 L.ownedSet
      (PageUnpermStepPost L s (extractPageUnperm L s.mem).unpermStep) := by
  dsimp only [pageUnpermPhase3Prog]
  set u := extractPageUnperm L s.mem
  have hhdr := hfr.1
  simp only [PageUnpermState.unpermStep_def, hp3, ↓reduceIte, Nat.reduceEqDiff]
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 82 + 1) ?_
  framed_triple_step
  refine .ite (fun hd => ?_) fun hd => ?_
  · rw [ite_eq_left (show u.st.tailCount true ≤ u.cleanVp from hd)]
    exact pageWriteClean_after hwf hvL hfr rfl rfl (fun _ _ => rfl)
      le_rfl (hwf.mem_fits (L.hdrBase + 1)) (Nat.two_pow_pos _) (by decide)
  · obtain ⟨htot, ⟨hf1, hf2⟩, _⟩ := hdr_nCap_guards hvL.pgB_pos hps hti
    have hlt := Nat.lt_of_not_ge hd
    have hp2_eq : (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB + u.cleanVp =
        u.st.fullPages true * u.st.pageSize + u.cleanVp := congrArg (· + u.cleanVp)
      (congrArg₂ (· * ·) ((congrArg (· + _) (hi.src_empty (by omega)).1).trans (Nat.zero_add _))
        hps.symm)
    dsimp only
    rw [ite_eq_right (show ¬u.st.tailCount true ≤ _ from hd), ite_eq_left ⟨hf1, hf2, by omega⟩]
    refine (pageTailPhysBoundedProg_framedTriple hvL hfr hi.valid hps hti true hlt).call_eq
      (c₂ := 75) (Set.empty_subset _) ?_
    rw [ite_eq_left ⟨lt_of_lt_of_le (hi.valid.tail_lt true u.cleanVp hlt) hti, by omega⟩]
    exact Memory.FramedTriple.call (c₂ := 31) (pageSwapTailSlotsProg_of_valid hwf hvL hfr hi.valid
      hps hti true hlt (Nat.le_add_right _ _) (by omega)) subset_rfl
      fun _ _ ⟨w1, f1, u1, a1⟩ _ => pageWriteClean_after w1 hvL hfr f1
        (hp2_eq ▸ congrArg PageUnpermState.st u1) (fun d hd => hp2_eq ▸ a1 d hd)
        (by decide) (by wram_omega [pageRealizeBounds hvL hfr hwf]) (Nat.two_pow_pos _) (by decide)

/-- Single elementary in-place unpermutation step refining `PageUnpermState.unpermStep`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100`). -/
def pageUnpermStepBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let cvp ← Memory.read (L.hdrBase + 1)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 1 then
      pageUnpermPhase1Prog (L, cvp)
    else if ph = 2 then
      pageUnpermPhase2Prog (L, (cvp, coff))
    else if ph = 3 then
      pageUnpermPhase3Prog (L, cvp)
    else
      pure ()

theorem rwConfined_pageUnpermStepBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermStepBoundedProg L) := by
  have ⟨hmR, hiR⟩ := Set.union_subset_iff.mp hR
  have ⟨hmW, hiW⟩ := Set.union_subset_iff.mp hW
  have ⟨hhdR, htR⟩ := Set.union_subset_iff.mp hmR
  have ⟨hhdW, htW⟩ := Set.union_subset_iff.mp hmW
  have ⟨_, hdR⟩ := Set.union_subset_iff.mp hhdR
  have ⟨hhW, hdW⟩ := Set.union_subset_iff.mp hhdW
  have hhR {k} (hk : k < 14) := hdr_mem_of_meta_sub hmR (k := k) hk
  have hcW {a b c s'} := rwConfined_pageWriteCleanProg (L := L) (ph := a) (cvp := b) (coff := c)
    (R := R) (s := s') hhW
  refine .read_bind (hhR (by decide)) (.read_bind (hhR (by decide)) (.read_bind (hhR (by decide))
    (.ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .pure _)))
  · exact .read_bind (hhR (by decide)) (.ite (fun _ => .read_bind (hhR (by decide)) hcW)
      fun _ => .bind_same (rwConfined_pageTickBoundedProg hw hR hW)
        (.read_bind (hhR (by decide)) hcW))
  · exact .read_bind (hhR (by decide)) (.ite (fun _ => hcW) fun _ => .ite (fun _ => .bind_same
      ((rwConfined_pageReadPageOfProg hw hdR).mono subset_rfl (Set.empty_subset _))
      (.ite (fun _ => hcW) fun _ => .ite (fun _ => .ite
        (fun _ => .bind_same (rwConfined_pageSwapPhysProg hw hiR hiW) hcW)
        fun _ => .bind_same (rwConfined_pageSwapPhysPagesDirProg hw hdR hdW)
          (.bind_same (rwConfined_pageMaybeStartJobProg hw hhdR hhW)
            (.read_bind (hhR (by decide)) (.read_bind (hhR (by decide)) hcW))))
        fun _ => .pure _)) fun _ => .pure _)
  · exact rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (.read_bind (hhR (by decide)) (.ite (fun _ => hcW) fun _ => .ite (fun _ => .bind_same
        ((rwConfined_pageTailPhysBoundedProg hw hmR).mono subset_rfl (Set.empty_subset _))
        (.ite (fun _ => .bind_same (rwConfined_pageSwapTailSlotsProg hw (Set.union_subset htR hiR)
          (Set.union_subset htW hiW)) hcW) fun _ => .pure _)) fun _ => .pure _))

theorem realizesBounded_pageUnpermStep :
    RealizesBounded .exact pageUnpermStepBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageUnpermPhase1, realizesBounded_pageUnpermPhase2,
    realizesBounded_pageUnpermPhase3]
  all_goals first | exact h.1 | exact h.2 | wram_omega [pageRealizeBounds h.1 h.2 hmem]

theorem pageUnpermStepBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermStepBoundedProg L) 100 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  have hhdr := hfr.1
  unfold pageUnpermStepBoundedProg
  refine Memory.FramedTriple.mono ?_ (by decide : ((85 + 1) + 1) + 1 ≤ 100) fun _ _ => id
  iterate 3 framed_triple_step
  split_ifs with hp1 hp2 hp3
  · exact pageUnpermPhase1Prog_framed hwf hvL hfr hi hps hti hp1
  · exact pageUnpermPhase2Prog_framed hwf hvL hfr hi hps hti hp2
  · exact pageUnpermPhase3Prog_framed hwf hvL hfr hi hps hti hp3
  · simp only [PageUnpermState.unpermStep_def, extractPageUnperm, hp1, hp2, hp3, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨trivial, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageUnpermStepBoundedProg L
    pure 0

/-- Batched in-place unpermutation refining `iterSwaps PageUnpermState.unpermStep fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100 * fuel` memory operations). -/
def pageRunUnpermBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageUnpermIterStepProg L fuel 0
    pure ()

theorem rwConfined_pageRunUnpermBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunUnpermBatchProg (L, fuel)) :=
  Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same
      (rwConfined_pageUnpermStepBoundedProg hw hR hW) (Memory.RWConfined.pure _), trivial⟩)
    (Memory.RWConfined.pure _)

theorem realizesBounded_pageRunUnpermBatch :
    RealizesBounded .exact pageRunUnpermBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) :=
  (realizesBounded_pageIterBatch (iterStep := pageUnpermIterStepProg) (fun _ _ => rfl)
    realizesBounded_pageUnpermStep
    (fun ⟨_, _⟩ _ => by
      dsimp only [pageUnpermIterStepProg, pageUnpermStepBoundedProg]
      prog_cost)
    fun hw => (rwConfined_pageUnpermStepBoundedProg hw subset_rfl subset_rfl).frontier_eq).congr
    fun ⟨_, _⟩ => rfl

theorem pageRunUnpermBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PageUnpermState.unpermStep fuel u
    Memory.FramedTriple L.w s (pageRunUnpermBatchProg (L, fuel)) (100 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d :=
  pageIterSwapsBatch_framedTriple (step := pageUnpermStepBoundedProg)
    (iterStep := pageUnpermIterStepProg) (fun _ => rfl) PageUnpermState.unpermStep (fun x => x)
    (fun _ u => u.InvWithSlack slack ∧ u.st.pageSize = L.pgB ∧ u.st.totalItems ≤ L.nCap)
    hwf hfr rfl ⟨hi, hps, hti⟩
    (fun _ _ t hwft hfrt hut ⟨hit, hpst, htit⟩ => by
      have hst : extractPagePair L t.mem = _ := congrArg PageUnpermState.st hut
      obtain ⟨hit', _, hpst', _, htit', _, hsw', _⟩ := PageUnpermState.unpermStep_spec.{0} hit
      refine ⟨⟨hit', hpst'.trans hpst, htit'.trans_le htit⟩,
        fun sw hsw => ⟨(hsw' sw hsw).1.trans_le htit, (hsw' sw hsw).2.trans_le htit⟩, ?_⟩
      simpa only [hut] using pageUnpermStepBoundedProg_framedTriple hwft hvL hfrt
        (hut ▸ hit) (hst ▸ hpst) (hst ▸ htit)) fuel

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
