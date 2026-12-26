/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaOpsProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Deamortized Background Rebalance Ticks (`PageArenaTickProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations, adapting the deamortized background promotion and
demotion ticks of `PagePairState` (`PagePairState.tick` and `iterSwaps PagePairState.tick fuel`)
to concrete Word-RAM programs over `PageArenaLayout`. It does not yet expose the full resizable
dictionary API (`append`, `popBack`, `query`).

Specifically, it defines `pageTickBoundedProg` (bounded by `≤ 80` memory operations) and
`pageRunTicksBatchProg` (bounded by `≤ 80 * fuel` memory operations) atop `PageArenaOpsProg`,
certified with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageTickBoundedProg`,
  `pageRunTicksBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageTick`,
  `rwConfined_pageTickBoundedProg`, `pageTickBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageIterBatch`,
  `pageIterSwapsBatch_framedTriple`, `realizesBounded_pageRunTicksBatch`,
  `rwConfined_pageRunTicksBatchProg`, `pageRunTicksBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Background Promotion & Demotion Step Programs -/

private def pageWriteSideMetaProg (hb sb qv rv thv : ℕ) : Memory.Prog Unit :=
  let a₁ := hb + if sb = 0 then 3 else 4
  let a₂ := hb + if sb = 0 then 5 else 6
  let a₃ := hb + if sb = 0 then 7 else 8
  pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (qv, (rv, thv)))

/-- Confine reads of a scalar header pair read followed by a continuation `k` to `R ⊇ L.metaSet`.
-/
theorem rwConfined_readHdrPair_bind {L : PageArenaLayout} {i j : ℕ} {R W : Set ℕ}
    {s : Memory.State} {α : Type} {k : ℕ × ℕ → Memory.Prog α} (hR : L.metaSet ⊆ R)
    (hi : i < 14) (hj : j < 14)
    (hk : Memory.RWConfined R W s (k (s.mem (L.hdrBase + i), s.mem (L.hdrBase + j)))) :
    Memory.RWConfined R W s (pageReadScalarPairProg (L.hdrBase + i, L.hdrBase + j) >>= k) :=
  Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hdr_mem_of_meta_sub hR hi)
      (hdr_mem_of_meta_sub hR hj)).mono Set.Subset.rfl (Set.empty_subset _))
    ((clientState_pageReadScalarPairProg ..).symm ▸ hk)

private theorem side_if_eq {α : Type*} (side : Bool) (a b : α) :
    (if (if side then 1 else 0) = 0 then a else b) = if side then b else a := by
  cases side <;> rfl

private abbrev TickPost (L : PageArenaLayout) (s : Memory.State)
    (res : PagePairState × List PhysSwap) (t : Memory.State) : Prop :=
  Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
    extractPageUnperm L t.mem = { extractPageUnperm L s.mem with st := res.1 } ∧
    ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d

private theorem tick_meta_to_owned {L : PageArenaLayout} {s : Memory.State} {c : ℕ}
    {p : Memory.Prog Unit} {st' : PagePairState} (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier)
    (ht : Memory.FramedTriple L.w s p c L.metaSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with st := st' }) :
    Memory.FramedTriple L.w s p c L.ownedSet fun _ t => TickPost L s (st', []) t :=
  ht.weaken Set.subset_union_left fun _ _ ⟨hwf, hft, hu⟩ hm =>
    ⟨hwf, hft, hu, fun _ hd =>
      arenaPairAt_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta.symm hm hd⟩

private theorem pageReadRcTh_bind {L : PageArenaLayout} {s : Memory.State} {c : ℕ} {S : Set ℕ}
    {k : ℕ × ℕ → ℕ × ℕ → Memory.Prog Unit} {Q : Unit → Memory.State → Prop}
    (hfr : L.inFrontier s.frontier)
    (hk : Memory.FramedTriple L.w s
      (k (s.mem (L.hdrBase + 5), s.mem (L.hdrBase + 6))
        (s.mem (L.hdrBase + 7), s.mem (L.hdrBase + 8))) c S Q) :
    Memory.FramedTriple L.w s
      (pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6) >>= fun rc =>
        pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8) >>= fun th => k rc th)
      (4 + c) S Q :=
  Memory.FramedTriple.mono (readHdrPair_bind hfr (by decide) (by decide)
    (readHdrPair_bind hfr (by decide) (by decide) hk)) (by omega) fun _ _ => id

private theorem pageTick_hdr_bounds {L : PageArenaLayout} {mem : ℕ → ℕ} (hvL : L.Valid L.w)
    (hv : (extractPagePair L mem).Valid) (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) (side : Bool) :
    let st := extractPagePair L mem
    (mem (L.hdrBase + 3) < L.maxPages ∧ mem (L.hdrBase + 4) < L.maxPages ∧
      mem (L.hdrBase + 3) + mem (L.hdrBase + 4) < L.maxPages) ∧
    st.fullPages side < L.maxPages ∧ st.totalPages < L.maxPages ∧
    st.fullPages side ≤ st.totalPages ∧
    st.tailCount side < 4 * L.pgB ∧ st.tailHead side < 4 * L.pgB ∧
    st.totalPages * L.pgB + st.tailCount side ≤ st.totalItems := by
  have htp2 := totalPages_add_two_le hvL hps hti
  have hti_eq := hps ▸ (extractPagePair L mem).totalItems_eq
  have hqt : mem (L.hdrBase + 3) + mem (L.hdrBase + 4) = (extractPagePair L mem).totalPages := rfl
  have hle : (extractPagePair L mem).fullPages side ≤ (extractPagePair L mem).totalPages := by
    cases side <;> dsimp only [PagePairState.totalPages] <;> omega
  exact ⟨by omega, by omega, by omega, hle, hps ▸ hv.tailCount_lt side, hps ▸ hv.tailHead_lt side,
    by cases side <;> omega⟩

private theorem pageWriteSideMeta_framed {L : PageArenaLayout} {s : Memory.State}
    {qv rv : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (side : Bool) (hq : qv ≤ L.maxPages)
    (hr : rv < 4 * L.pgB) (thRaw : ℕ) :
    Memory.FramedTriple L.w s
      (pageWriteSideMetaProg L.hdrBase (if side then 1 else 0) qv rv (thRaw % (4 * L.pgB)))
      3 L.metaSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
        st := { (extractPageUnperm L s.mem).st with
          fullPages := Function.update (extractPageUnperm L s.mem).st.fullPages side qv
          tailCount := Function.update (extractPageUnperm L s.mem).st.tailCount side rv
          tailHead := Function.update (extractPageUnperm L s.mem).st.tailHead side
            (thRaw % (4 * L.pgB)) } } := by
  have hb := pageRealizeBounds hvL hfr hwf
  have hmod := Nat.mod_lt thRaw (by omega : 0 < 4 * L.pgB)
  dsimp only [pageWriteSideMetaProg]
  simp only [side_if_eq]
  refine Memory.FramedTriple.weaken (Memory.FramedTriple.wellFormed hwf
    (pageWriteHdrTriple_framedTriple hfr (by cases side <;> decide)
      (by cases side <;> decide) (by cases side <;> decide)
      (by wram_omega [hb]) (by wram_omega [hb]) (by wram_omega [hb])))
    (fun _ ha => Or.inl (Or.inl ha)) fun _ _ ⟨⟨hft, hh, hout⟩, hwft⟩ _ => ⟨hwft, hft, ?_⟩
  refine extractPageUnperm_of_sideMeta
    (fun k _ hk => by
      cases side <;> simp only [hh, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> first | rfl | omega)
    (fun _ hd => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrDir) hd)
    (fun _ ht => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrTail) ht) ?_ ?_ ?_ <;>
    · ext s'
      cases side <;> cases s' <;>
        simp only [extractPageUnperm, extractPagePair, Function.update, hh, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, ↓reduceDIte, Nat.reduceEqDiff]

private theorem pageWriteJob_after_meta {L : PageArenaLayout} {s t₁ : Memory.State} {c : ℕ}
    {st₁ st' : PagePairState} (hwf₁ : Memory.WellFormed L.w t₁) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hfr₁ : t₁.frontier = s.frontier)
    (hut₁ : extractPageUnperm L t₁.mem = { extractPageUnperm L s.mem with st := st₁ })
    (j : PageJob) (hcur : encodePageJobCur j ≤ L.pgB) (hc : 3 ≤ c)
    (hst : { st₁ with job := j } = st') :
    Memory.FramedTriple L.w t₁
      (pageWriteJobProg L.hdrBase (encodePageJobKind j) (encodePageJobSide j) (encodePageJobCur j))
      c L.metaSet fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with st := st' } := by
  have hb := pageRealizeBounds hvL (hfr₁ ▸ hfr) hwf₁
  have hjk : encodePageJobKind j ≤ 3 := by cases j <;> dsimp only [encodePageJobKind] <;> decide
  have hjs : encodePageJobSide j ≤ 1 := by
    cases j <;> dsimp only [encodePageJobSide] <;> (try split_ifs) <;> decide
  exact Memory.FramedTriple.mono (Memory.FramedTriple.wellFormed hwf₁
    (pageWriteJobProg_framedTriple hvL (hfr₁ ▸ hfr) (by wram_omega [hb])
      (by wram_omega [hb]) (by wram_omega [hb]) (fun _ ha => Or.inl (Or.inl ha))))
    hc fun _ _ ⟨⟨_, hft, hu⟩, hwft⟩ => ⟨hwft, hft.trans hfr₁, by
      rw [hu, show extractPagePair L t₁.mem = st₁ from congrArg PageUnpermState.st hut₁,
        hut₁, decodePageJob_encodePageJob, hst]⟩

private theorem pageWriteJob_after_owned {L : PageArenaLayout} {s t₁ : Memory.State} {c : ℕ}
    {st₁ st' : PagePairState} {sws : List PhysSwap}
    (hwf₁ : Memory.WellFormed L.w t₁) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hfr₁ : t₁.frontier = s.frontier)
    (hut₁ : extractPageUnperm L t₁.mem = { extractPageUnperm L s.mem with st := st₁ })
    (har₁ : ∀ d < L.nCap, arenaPairAt L t₁.mem d = applySwaps sws (arenaPairAt L s.mem) d)
    (j : PageJob) (hcur : encodePageJobCur j ≤ L.pgB) (hc : 3 ≤ c)
    (hst : { st₁ with job := j } = st') :
    Memory.FramedTriple L.w t₁
      (pageWriteJobProg L.hdrBase (encodePageJobKind j) (encodePageJobSide j) (encodePageJobCur j))
      c L.ownedSet fun _ t => TickPost L s (st', sws) t :=
  (pageWriteJob_after_meta hwf₁ hvL hfr hfr₁ hut₁ j hcur hc hst).weaken Set.subset_union_left
    fun _ _ ⟨hwft, hft, hu⟩ hm => ⟨hwft, hft, hu, fun d hd =>
      (arenaPairAt_of_modifies_disjoint hvL.hw_pos (hfr₁ ▸ hfr)
        hvL.disjoint_item_meta.symm hm hd).trans (har₁ d hd)⟩

private theorem mul_add_lt_of_div_le {x pgB jc nCap : ℕ} (hpg : 0 < pgB)
    (hx : x ≤ (nCap - 1 - jc) / pgB) (hjc : jc < nCap) : x * pgB + jc < nCap := by
  stride_omega

private def pageTickPromoteStepProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (qTot, (js, jc))) => do
    let p₁ ← pageTailPhysBoundedProg (L, (js, jc))
    if jc < L.nCap ∧ p₁ < L.nCap ∧ qTot ≤ (L.nCap - 1 - jc) / L.pgB then do
      pageSwapTailSlotsProg (L, (p₁, qTot * L.pgB + jc))
      pageWriteJobProg L.hdrBase 1 js (jc + 1)
    else
      pure ()

private theorem realizesBounded_pageTickPromoteStep :
    RealizesBounded .exact pageTickPromoteStepProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (qTot, (_, jc))) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ qTot < L.maxPages ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageTailPhys, realizesBounded_pageSwapTailSlots,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, qTot, js, jc⟩
  all_goals
    obtain ⟨hv, hfr, _, _⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first
      | exact hfr | wram_omega [hb, hwords 13]
      | wram_omega [hb, hwords 13, mul_add_lt_of_div_le hv.pgB_pos
          (by omega : qTot ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)]

private def pageTickPromoteCommitProg : PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, ((q0, q1), (js, _))) => do
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then q0 else q1
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    let qTot := q0 + q1
    if qs < L.maxPages ∧ L.pgB ≤ rs ∧ rs - L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs + 1) (rs - L.pgB) ((ths + L.pgB) % (4 * L.pgB))
      pageWritePageOfProg ((L, (js, qs)), qTot)
      pageWriteOwnerProg ((L, qTot), (js, qs))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem realizesBounded_pageTickPromoteCommit :
    RealizesBounded .exact pageTickPromoteCommitProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((q0, q1), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 < L.maxPages)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageWriteScalarTriple,
    realizesBounded_pageWritePageOf, realizesBounded_pageWriteOwner] cases ⟨L, ⟨q0, q1⟩, js, jc⟩
  all_goals
    obtain ⟨hv, hfr, _⟩ := h
    try simp only [pageWriteSideMetaProg, clientState_pageReadScalarPairProg,
      pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first | exact hfr | ((try split_ifs at *) <;> wram_omega [pageRealizeBounds hv hfr hmem])

private def pageTickPromoteProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 < L.maxPages then
      if jc < L.pgB then
        pageTickPromoteStepProg (L, (fp.1 + fp.2, (js, jc)))
      else
        pageTickPromoteCommitProg (L, (fp, (js, jc)))
    else
      pure ()

private theorem realizesBounded_pageTickPromote :
    RealizesBounded .exact pageTickPromoteProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTickPromoteStep,
    realizesBounded_pageTickPromoteCommit] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg] at *
    first | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem pageTickPromoteProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc) :
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 63 L.ownedSet
      fun _ t => TickPost L s (extractPagePair L s.mem).tickOne t := by
  obtain ⟨hc, hql, htl, _, hrc, hth, htle⟩ := pageTick_hdr_bounds hvL hv hps hti side
  obtain ⟨_, hB_lt, _⟩ := by simpa only [PagePairState.JobValid, hj, hps] using hjv
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 7 + 54) ?_
  simp only [PagePairState.tickOne, hj, hps, hc, and_self, ↓reduceIte]
  by_cases hjc : jc < L.pgB
  · have _ := pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side (lt_trans hjc hB_lt)
    simp only [hjc, ↓reduceIte, pageTickPromoteStepProg]
    framed_triple_step
    rw [show s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) = (extractPagePair L s.mem).totalPages
        from rfl, ite_eq_left ⟨by omega, lt_of_lt_of_le (hv.tail_lt side jc (lt_trans hjc hB_lt))
          hti, (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by stride_omega)⟩]
    exact (pageSwapTailSlotsProg_of_valid hwf hvL hfr hv hps hti side (lt_trans hjc hB_lt)
      (Nat.le_add_right _ _) (by omega)).call (c₂ := 10) subset_rfl fun _ _ ⟨w1, f1, u1, a1⟩ _ =>
        pageWriteJob_after_owned w1 hvL hfr f1 u1 a1 (.promote side (jc + 1)) hjc (by decide) rfl
  · simp only [hjc, ↓reduceIte, pageTickPromoteCommitProg, side_if_eq]
    refine tick_meta_to_owned hvL hfr (pageReadRcTh_bind hfr (c := 57) ?_)
    have hrs := lt_of_le_of_lt (Nat.sub_le _ L.pgB) hrc
    rw [ite_eq_left ⟨hql, hB_lt.le, hrs, hth⟩]
    refine (pageWriteSideMeta_framed hwf hvL hfr side hql hrs _).call (c₂ := 54) subset_rfl
      fun _ _ ⟨w1, f1, u1⟩ _ => (pageWritePageOf_framed w1 hvL (f1 ▸ hfr) side hql htl).call
        (c₂ := 50) (fun _ h => Or.inl (Or.inr h)) fun _ _ ⟨w2, f2, u2⟩ _ =>
        (pageWriteOwner_framed w2 hvL (f2 ▸ f1 ▸ hfr) side htl hql).call (c₂ := 42)
          (fun _ h => Or.inl (Or.inr h)) fun _ _ ⟨w3, f3, u3⟩ _ => ?_
    exact pageWriteJob_after_meta w3 hvL hfr (f3.trans (f2.trans f1)) (by rw [u3, u2, u1]) .idle
      (Nat.zero_le _) (by decide) (by
        simp only [PagePairState.commitPromoteState, extractPageUnperm, hps]
        rfl)

private def pageTickDemoteSwapProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let qs := if js = 0 then fp.1 else fp.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ 0 < qs ∧
        0 < fp.1 + fp.2 ∧ fp.1 + fp.2 ≤ L.maxPages then do
      let qTot := fp.1 + fp.2
      let pDem ← pageReadPageOfProg (L, (js, qs - 1))
      if pDem < L.maxPages then
        if jc < L.pgB then
          if jc < L.nCap ∧ pDem ≤ (L.nCap - 1 - jc) / L.pgB ∧
              qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
            pageSwapPhysProg (L, (pDem * L.pgB + jc, (qTot - 1) * L.pgB + jc))
            pageWriteJobProg L.hdrBase 2 js (jc + 1)
          else
            pure ()
        else do
          pageSwapPhysPagesDirProg (L, (pDem, qTot - 1))
          pageWriteJobProg L.hdrBase 3 js 0
      else
        pure ()
    else
      pure ()

private theorem realizesBounded_pageTickDemoteSwap :
    RealizesBounded .exact pageTickDemoteSwapProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadPageOf,
    realizesBounded_pageSwapPhys, realizesBounded_pageSwapPhysPagesDir,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [clientState_pageReadScalarPairProg, clientState_pageReadPageOfProg,
      pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    (try split_ifs at *)
    all_goals first
      | exact hfr | wram_omega [hb, hwords 12]
      | (apply lt_trans (mul_add_lt_of_div_le hv.pgB_pos _ _) hv.hnCapFit <;> omega)

private theorem pageTickDemoteSwapProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc) :
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 63
      L.ownedSet fun _ t => TickPost L s (extractPagePair L s.mem).tickOne t := by
  obtain ⟨⟨hq0, hq1, _⟩, _, htp_lt, hqs_le, _, _⟩ := pageTick_hdr_bounds hvL hv hps hti side
  obtain ⟨_, hqs_pos, _⟩ := by simpa only [PagePairState.JobValid, hj] using hjv
  have htp_pos : 0 < (extractPagePair L s.mem).totalPages := lt_of_lt_of_le hqs_pos hqs_le
  have hpd := hv.page_lt side _ (Nat.sub_lt hqs_pos Nat.one_pos)
  have _ := pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 2 + 59) ?_
  simp only [side_if_eq, PagePairState.tickOne, hj, hps]
  rw [ite_eq_left ⟨hq0.le, hq1.le, hqs_pos, htp_pos, htp_lt.le⟩]
  framed_triple_step
  rw [ite_eq_left (lt_trans hpd htp_lt)]
  by_cases hjc : jc < L.pgB
  · obtain ⟨hp1, hl1, _⟩ := pageSlot_lt_nCap hps hti hpd hjc
    obtain ⟨hp2, hl2, _⟩ := pageSlot_lt_nCap hps hti (Nat.sub_lt htp_pos Nat.one_pos) hjc
    rw [ite_eq_left hjc, ite_eq_left hjc, ite_eq_left ⟨by omega, hl1, hl2⟩]
    exact (pageSwapPhysProg_spec hwf hvL hfr hp1 hp2).call (c₂ := 35) Set.subset_union_right
      fun _ _ ⟨w1, f1, u1, a1⟩ _ => pageWriteJob_after_owned w1 hvL hfr f1 u1
        (fun d _ => a1 d) (.demoteSwap side (jc + 1)) hjc (by decide) (by simp only [hps])
  · rw [ite_eq_right hjc, ite_eq_right hjc]
    exact (pageSwapPhysPagesDirProg_of_valid hwf hvL hfr hv htp_lt.le hpd
      (Nat.sub_lt htp_pos Nat.one_pos)).call (c₂ := 27) subset_rfl fun _ _ ⟨w1, f1, u1, a1⟩ _ =>
        pageWriteJob_after_owned (sws := []) w1 hvL hfr f1 u1 a1 (.demoteBuild side 0)
          (Nat.zero_le _) (by decide) rfl

private def pageTickDemoteBuildStepProg :
    PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, ((js, jc), (qs, (qTot, ths)))) =>
    if 0 < qs ∧ 0 < qTot ∧ qTot ≤ L.maxPages ∧ ths < 4 * L.pgB ∧
        jc < L.nCap ∧ qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
      let kCur := (ths + 3 * L.pgB + jc) % (4 * L.pgB)
      let resCur := ((qTot - 1) * L.pgB + jc) % (8 * L.pgB)
      pageWriteTailResProg ((L, (js, kCur)), resCur)
      pageWriteTailOwnerProg ((L, resCur), (js, kCur))
      pageWriteJobProg L.hdrBase 3 js (jc + 1)
    else
      pure ()

private theorem realizesBounded_pageTickDemoteBuildStep :
    RealizesBounded .exact pageTickDemoteBuildStepProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((_, jc), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteTailRes, realizesBounded_pageWriteTailOwner,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, ⟨js, jc⟩, qs, qTot, ths⟩
  all_goals
    obtain ⟨hv, hfr, _⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    have hm1 := Nat.mod_lt (ths + 3 * L.pgB + jc) (by omega : 0 < 4 * L.pgB)
    have hm2 := Nat.mod_lt ((qTot - 1) * L.pgB + jc) (by omega : 0 < 8 * L.pgB)
    try simp only [pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first
      | exact hfr | wram_omega [hb, hm1, hm2, hwords 12]
      | wram_omega [hb, hm2, mul_add_lt_of_div_le hv.pgB_pos
          (by omega : qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)]

private def pageTickDemoteBuildCommitProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (js, (qs, (rs, ths)))) =>
    if 0 < qs ∧ rs < 4 * L.pgB ∧ rs + L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs - 1) (rs + L.pgB) ((ths + 3 * L.pgB) % (4 * L.pgB))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem realizesBounded_pageTickDemoteBuildCommit :
    RealizesBounded .exact pageTickDemoteBuildCommitProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteScalarTriple] cases ⟨L, js, qs, rs, ths⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [pageWriteSideMetaProg, pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    (try split_ifs) <;> wram_omega [pageRealizeBounds hv hfr hmem, hwords 13]

private def pageTickDemoteBuildProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then fp.1 else fp.2
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages then
      if jc < L.pgB then
        pageTickDemoteBuildStepProg (L, ((js, jc), (qs, (fp.1 + fp.2, ths))))
      else
        pageTickDemoteBuildCommitProg (L, (js, (qs, (rs, ths))))
    else
      pure ()

private theorem realizesBounded_pageTickDemoteBuild :
    RealizesBounded .exact pageTickDemoteBuildProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTickDemoteBuildStep,
    realizesBounded_pageTickDemoteBuildCommit] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    try simp only [clientState_pageReadScalarPairProg] at *
    first | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem pageTickDemoteBuildProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteBuild side jc) :
    Memory.FramedTriple L.w s (pageTickDemoteBuildProg (L, (if side then 1 else 0, jc))) 63
      L.ownedSet fun _ t => TickPost L s (extractPagePair L s.mem).tickOne t := by
  obtain ⟨⟨q0, q1, hq⟩, hql, htl, hle, hrc, hth, _⟩ := pageTick_hdr_bounds hvL hv hps hti side
  obtain ⟨_, hqp, _, htc3, _⟩ := by simpa only [PagePairState.JobValid, hj, hps] using hjv
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 4 + 57) (pageReadRcTh_bind hfr ?_)
  simp only [side_if_eq, PagePairState.tickOne, hj, hps, q0.le, q1.le, hq.le, and_self, ↓reduceIte]
  by_cases hjc : jc < L.pgB
  · have htp_pos : 0 < (extractPagePair L s.mem).totalPages := lt_of_lt_of_le hqp hle
    obtain ⟨hp_lt, hlim, _⟩ := pageSlot_lt_nCap hps hti (Nat.sub_lt htp_pos Nat.one_pos) hjc
    simp only [hjc, ↓reduceIte, pageTickDemoteBuildStepProg]
    rw [ite_eq_left ⟨hqp, htp_pos, htl.le, hth, by omega, hlim⟩]
    exact tick_meta_to_owned hvL hfr (pageWriteTailEntry_bind (c := 49) hwf hvL hfr
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) fun _ w1 f1 u1 =>
        pageWriteJob_after_meta w1 hvL hfr f1 u1 (.demoteBuild side (jc + 1)) hjc (by decide) (by
          simp only [extractPageUnperm, hps]
          congr 1
          ext s' k'
          by_cases hs : s' = side <;>
            simp only [Function.update_apply, hs, true_and, false_and, ↓reduceIte]
          rfl))
  · have hrs : (extractPagePair L s.mem).tailCount side + L.pgB < 4 * L.pgB := by omega
    simp only [hjc, ↓reduceIte, pageTickDemoteBuildCommitProg]
    rw [ite_eq_left ⟨hqp, hrc, hrs, hth⟩]
    exact tick_meta_to_owned hvL hfr ((pageWriteSideMeta_framed hwf hvL hfr side
      (le_trans (Nat.sub_le _ 1) hql.le) hrs _).call (c₂ := 54) subset_rfl
      fun _ _ ⟨w1, f1, u1⟩ _ => pageWriteJob_after_meta w1 hvL hfr f1 u1 .idle (Nat.zero_le _)
        (by decide) (by
          simp only [PagePairState.commitDemoteBuildState, extractPageUnperm, hps]
          rfl))

private def pageTickOneProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    let js ← Memory.read (L.hdrBase + 10)
    let jc ← Memory.read (L.hdrBase + 11)
    let jsb := if js = 0 then 0 else 1
    if jk = 1 then
      pageTickPromoteProg (L, (jsb, jc))
    else if jk = 2 then
      pageTickDemoteSwapProg (L, (jsb, jc))
    else if jk = 3 then
      pageTickDemoteBuildProg (L, (jsb, jc))
    else
      pure ()

private theorem rwConfined_pageTickOneProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickOneProg L) := by
  have ⟨hmR, hiR⟩ := Set.union_subset_iff.mp hR
  have ⟨hmW, hiW⟩ := Set.union_subset_iff.mp hW
  have ⟨hhdR, htR⟩ := Set.union_subset_iff.mp hmR
  have ⟨hhdW, htW⟩ := Set.union_subset_iff.mp hmW
  have ⟨_, hdR⟩ := Set.union_subset_iff.mp hhdR
  have ⟨hhW, hdW⟩ := Set.union_subset_iff.mp hhdW
  have hhR {k} (hk : k < 14) := hdr_mem_of_meta_sub hmR (k := k) hk
  have hwj {a b c s'} := rwConfined_pageWriteHdrTriple (L := L) (R := R) (s := s')
    (v₁ := a) (v₂ := b) (v₃ := c) hhW (k₁ := 9) (k₂ := 10) (k₃ := 11)
    (by decide) (by decide) (by decide)
  have hwm {sb a b c s'} : Memory.RWConfined R W s' (pageWriteSideMetaProg L.hdrBase sb a b c) :=
    rwConfined_pageWriteHdrTriple hhW (by split_ifs <;> decide) (by split_ifs <;> decide)
      (by split_ifs <;> decide)
  refine .read_bind (hhR (by decide)) (.read_bind (hhR (by decide)) (.read_bind (hhR (by decide))
    (.ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .pure _)))
  · exact rwConfined_readHdrPair_bind hmR (by decide) (by decide) (.ite (fun _ => .ite
      (fun _ => .bind_same
        ((rwConfined_pageTailPhysBoundedProg hw hmR).mono subset_rfl (Set.empty_subset _))
        (.ite (fun _ => .bind_same (rwConfined_pageSwapTailSlotsProg hw (Set.union_subset htR hiR)
          (Set.union_subset htW hiW)) hwj) fun _ => .pure _))
      fun _ => rwConfined_readHdrPair_bind hmR (by decide) (by decide)
        (rwConfined_readHdrPair_bind hmR (by decide) (by decide) (.ite (fun _ =>
          .bind_same hwm (.bind_same (rwConfined_pageWritePageOfProg hw hdR hdW)
            (.bind_same (rwConfined_pageWriteOwnerProg hw hdR hdW) hwj))) fun _ => .pure _)))
      fun _ => .pure _)
  · exact rwConfined_readHdrPair_bind hmR (by decide) (by decide) (.ite (fun _ => .bind_same
      ((rwConfined_pageReadPageOfProg hw hdR).mono subset_rfl (Set.empty_subset _))
      (.ite (fun _ => .ite
        (fun _ => .ite (fun _ => .bind_same (rwConfined_pageSwapPhysProg hw hiR hiW) hwj)
          fun _ => .pure _)
        fun _ => .bind_same (rwConfined_pageSwapPhysPagesDirProg hw hdR hdW) hwj) fun _ => .pure _))
      fun _ => .pure _)
  · exact rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
        (rwConfined_readHdrPair_bind hmR (by decide) (by decide) (.ite (fun _ => .ite
          (fun _ => .ite (fun _ => .bind_same (rwConfined_pageWriteTailResProg hw htR htW)
            (.bind_same (rwConfined_pageWriteTailOwnerProg hw htR htW) hwj)) fun _ => .pure _)
          fun _ => .ite (fun _ => .bind_same hwm hwj) fun _ => .pure _) fun _ => .pure _)))

private theorem realizesBounded_pageTickOne :
    RealizesBounded .exact pageTickOneProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTickPromote, realizesBounded_pageTickDemoteSwap,
    realizesBounded_pageTickDemoteBuild]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    first | exact hv | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

/-- Single deamortized background rebalance tick refining `PagePairState.tick` (`RealizesBounded
.exact`, `¬ReadsWidth`, bounded by `≤ 80` memory operations). -/
def pageTickBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    pageTickOneProg L
    pageMaybeStartJobProg L

/-- Confine reads and writes of `pageTickBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageTickBoundedProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickBoundedProg L) :=
  Memory.RWConfined.bind_same (rwConfined_pageTickOneProg hw hR hW)
    (rwConfined_pageMaybeStartJobProg hw (fun _ ha => hR (Or.inl (Or.inl ha)))
      fun _ ha => hW (Or.inl (Or.inl (Or.inl ha))))

/-- Exact width-oblivious Word-RAM realization of `pageTickBoundedProg`. -/
theorem realizesBounded_pageTick :
    RealizesBounded .exact pageTickBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTickOne, realizesBounded_pageMaybeStartJob]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    first | exact hv | exact hfr
          | exact (rwConfined_pageTickOneProg (L := d) (hv.hwEq ▸ hv.hw_pos)
              subset_rfl subset_rfl).frontier_eq.symm ▸ hfr

/-- Framed refinement of `PagePairState.tick` on `L.ownedSet` (bounded by `≤ 80` memory
operations). -/
theorem pageTickBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.st.tick
    Memory.FramedTriple L.w s (pageTickBoundedProg L) 80 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  obtain ⟨h1_ps, h1_tc, h1_ti⟩ := PagePairState.tickOne_meta_bounds hv hjv
  have h1 : Memory.FramedTriple L.w s (pageTickOneProg L) (((63 + 1) + 1) + 1) L.ownedSet
      fun _ t => TickPost L s (extractPagePair L s.mem).tickOne t := by
    have hhdr := hfr.1
    dsimp only [pageTickOneProg]
    iterate 3 framed_triple_step
    rw [show (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = if decide (s.mem (L.hdrBase + 10) ≠ 0)
        then 1 else 0 by cases s.mem (L.hdrBase + 10) <;> rfl]
    refine .ite (fun a => ?_) fun a => .ite (fun b => ?_) fun b => .ite (fun c => ?_) fun c => ?_
    · exact pageTickPromoteProg_framed hwf hvL hfr hv hjv hps hti
        (by simp only [extractPagePair, decodePageJob, a, ↓reduceIte])
    · exact pageTickDemoteSwapProg_framed hwf hvL hfr hv hjv hps hti
        (by simp only [extractPagePair, decodePageJob, b, Nat.reduceEqDiff, ↓reduceIte])
    · exact pageTickDemoteBuildProg_framed hwf hvL hfr hv hjv hps hti
        (by simp only [extractPagePair, decodePageJob, c, Nat.reduceEqDiff, ↓reduceIte])
    · refine Memory.FramedTriple.pure ?_
      simp only [TickPost, PagePairState.tickOne, extractPageUnperm, extractPagePair, decodePageJob,
        a, b, c, ↓reduceIte, applySwaps_nil, hwf, and_self, implies_true]
  refine h1.call (c₂ := 14) subset_rfl fun _ t₁ ⟨hw1, hf1, hu1, ha1⟩ _ => ?_
  have hst1 : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hu1
  exact (pageMaybeStartJobProg_owned hw1 hvL (hf1 ▸ hfr) (fun sd => hst1 ▸ hps ▸ h1_tc sd)
    (hst1 ▸ h1_ps.trans hps) (hst1 ▸ h1_ti.symm ▸ hti)).mono le_rfl fun _ _ ⟨w2, f2, u2, a2⟩ =>
      ⟨rfl, w2, f2.trans hf1, u2.trans (hu1 ▸ rfl), fun d hd => (a2 d hd).trans (ha1 d hd)⟩

private def pageTickIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageTickBoundedProg L
    pure 0

/-- Exact width-oblivious Word-RAM realization of iterating a query-paid, frontier-preserving
`PageArenaLayout` step `fuel` times. -/
theorem realizesBounded_pageIterBatch {step : PageArenaLayout → Memory.Prog Unit}
    {iterStep : PageArenaLayout × ℕ → Memory.Prog ℕ}
    (hdef : ∀ L a, iterStep (L, a) = (step L >>= fun _ => pure 0))
    (hreal : RealizesBounded .exact step (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0))
    (hcost : ∀ x s, 1 ≤ memoryCost (iterStep x) s)
    (hfr : ∀ {L : PageArenaLayout} {s : Memory.State}, 0 < L.w →
      ((Memory.spec 0).clientState s (step L)).frontier = s.frontier) :
    RealizesBounded .exact (fun p => iterate iterStep p.1 p.2 0 >>= fun _ => pure ())
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hstep := (show RealizesBounded .exact
      (fun p : PageArenaLayout × ℕ => step p.1 >>= fun _ => pure 0)
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) by
    realize [hreal] cases ⟨L, _⟩).congr (p' := iterStep) fun ⟨L, a⟩ => (hdef L a).symm
  realize [hstep, hcost] using fun _ _ s' => d.1.Valid w ∧ d.1.inFrontier s'.frontier
  · exact h
  · rintro _ _ _ s' ⟨hv', hfr'⟩
    refine ⟨⟨hv', hfr'⟩, hv', ?_⟩
    rw [hdef, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
      hfr (hv'.hwEq ▸ hv'.hw_pos)]
    exact hfr'

/-- Framed refinement of `iterSwaps f fuel x₀` for a `fuel`-step `PageArenaLayout` batch whose
single step preserves an indexed invariant `inv` and emits swaps strictly below `L.nCap`. -/
theorem pageIterSwapsBatch_framedTriple {σ : Type} {L : PageArenaLayout} {s : Memory.State}
    {c : ℕ} {step : PageArenaLayout → Memory.Prog Unit}
    {iterStep : PageArenaLayout × ℕ → Memory.Prog ℕ}
    (hdef : ∀ a, iterStep (L, a) = (step L >>= fun _ => pure 0))
    (f : σ → σ × List PhysSwap) (embed : σ → PageUnpermState) {x₀ : σ}
    (inv : ℕ → σ → Prop) (hwf : Memory.WellFormed L.w s) (hfr : L.inFrontier s.frontier)
    (hx₀ : extractPageUnperm L s.mem = embed x₀) (hinv₀ : inv 0 x₀)
    (hstep : ∀ k x t, Memory.WellFormed L.w t → L.inFrontier t.frontier →
      extractPageUnperm L t.mem = embed x → inv k x →
      inv (k + 1) (f x).1 ∧ (∀ sw ∈ (f x).2, sw.p₁ < L.nCap ∧ sw.p₂ < L.nCap) ∧
      Memory.FramedTriple L.w t (step L) c L.ownedSet fun r t' =>
        r = () ∧ Memory.WellFormed L.w t' ∧ t'.frontier = t.frontier ∧
        extractPageUnperm L t'.mem = embed (f x).1 ∧
        ∀ d < L.nCap, arenaPairAt L t'.mem d = applySwaps (f x).2 (arenaPairAt L t.mem) d)
    (fuel : ℕ) :
    Memory.FramedTriple L.w s (iterate iterStep L fuel 0 >>= fun _ => pure ())
      (c * fuel) L.ownedSet fun r t =>
        r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = embed (iterSwaps f fuel x₀).1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps (iterSwaps f fuel x₀).2 (arenaPairAt L s.mem) d := by
  refine (Memory.FramedTriple.iterate (body := iterStep) (d := L) (n := fuel) (a₀ := 0)
    (safe := fun _ _ _ => True) (c := c)
    (fun k _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = embed (iterSwaps f k x₀).1 ∧
      (∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps f k x₀).2 (arenaPairAt L s.mem) d) ∧
      inv k (iterSwaps f k x₀).1)
    ⟨hwf, rfl, hx₀, fun _ _ => rfl, hinv₀⟩
    (fun k _ a t ⟨hwft, hfrt, hut, hart, hit⟩ _ => ?_)
    fun _ _ h _ => h).2.call (c₂ := 0) subset_rfl fun _ _ ⟨hwft, hfrt, hut, hart, _⟩ _ => by
      framed_triple_step
      exact ⟨rfl, hwft, hfrt, hut, hart⟩
  rw [hdef a, iterSwaps_add (k₁ := k) (k₂ := 1)]
  rcases h_it : iterSwaps f k x₀ with ⟨x₁, sws₁⟩
  simp only [iterSwaps, List.append_nil]
  rw [h_it] at hut hart hit
  obtain ⟨hit', hsw', hft⟩ := hstep k x₁ t hwft (hfrt ▸ hfr) hut hit
  exact ⟨trivial, hft.call (c₂ := 0) subset_rfl fun _ _ ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
    Memory.FramedTriple.pure ⟨hwft', hfrt'.trans hfrt, hut', fun d hd => by
      rw [hart' d hd, applySwaps_append]
      exact applySwaps_eqOn hart hsw' hd, hit'⟩⟩

/-- Batched deamortized background rebalance ticks refining `iterSwaps PagePairState.tick fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 80 * fuel` memory operations). -/
def pageRunTicksBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageTickIterStepProg L fuel 0
    pure ()

/-- Confine reads and writes of `pageRunTicksBatchProg` to `L.ownedSet`. -/
theorem rwConfined_pageRunTicksBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunTicksBatchProg (L, fuel)) :=
  Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same (rwConfined_pageTickBoundedProg hw hR hW)
      (Memory.RWConfined.pure _), trivial⟩) (Memory.RWConfined.pure _)

/-- Exact width-oblivious Word-RAM realization of `pageRunTicksBatchProg`. -/
theorem realizesBounded_pageRunTicksBatch :
    RealizesBounded .exact pageRunTicksBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) :=
  (realizesBounded_pageIterBatch (iterStep := pageTickIterStepProg) (fun _ _ => rfl)
    realizesBounded_pageTick
    (fun ⟨_, _⟩ _ => by
      dsimp only [pageTickIterStepProg, pageTickBoundedProg, pageTickOneProg]
      prog_cost)
    fun hw => (rwConfined_pageTickBoundedProg hw subset_rfl subset_rfl).frontier_eq).congr
    fun ⟨_, _⟩ => rfl

/-- Framed refinement of `iterSwaps PagePairState.tick fuel` on `L.ownedSet` (bounded by
`≤ 80 * fuel` memory operations). -/
theorem pageRunTicksBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PagePairState.tick fuel u.st
    Memory.FramedTriple L.w s (pageRunTicksBatchProg (L, fuel)) (80 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d :=
  let u := extractPageUnperm L s.mem
  pageIterSwapsBatch_framedTriple (step := pageTickBoundedProg) (iterStep := pageTickIterStepProg)
    (fun _ => rfl) PagePairState.tick
    (fun st => ⟨st, u.cleanPhase, u.cleanVp, u.cleanOff⟩)
    (fun k st => PagePairState.DriftInv st (slack - k) ∧ st.pageSize = L.pgB ∧
      st.totalItems ≤ L.nCap) hwf hfr rfl ⟨hd, hps, hti⟩
    (fun k _ t hwft hfrt hut ⟨hdt, hpst, htit⟩ => by
      have hst : extractPagePair L t.mem = _ := congrArg PageUnpermState.st hut
      obtain ⟨hdt', hpst', _, htit', _, hsw', _⟩ := PagePairState.tick_driftInv.{0} hdt
      refine ⟨⟨(Nat.sub_add_eq slack k 1).symm ▸ hdt', hpst'.trans hpst, htit'.trans_le htit⟩,
        fun sw hsw => ⟨(hsw' sw hsw).1.trans_le htit, (hsw' sw hsw).2.trans_le htit⟩, ?_⟩
      simpa only [hut] using pageTickBoundedProg_framedTriple hwft hvL hfrt
        (hst ▸ hdt.valid) (hst ▸ hdt.jobValid) (hst ▸ hpst) (hst ▸ htit)) fuel

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
