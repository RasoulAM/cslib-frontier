/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaUnpermProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Deamortized Virtual Append and PopBack (`PageArenaProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It completes the concurrent two-sided `PageUnpermState`
arena Word-RAM realization atop `PageArenaTickProg`, certifying deamortized virtual append and
pop-back with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`. The top-level program definitions (`pageAppendBoundedProg`,
`pagePopBackBoundedProg`) are kept opaque outside this module. Downstream `SlotIoProg`, `query`, and
the top-level dictionary state live in subsequent modules.

1. **Deamortized virtual append (`pageAppendBoundedProg`, cost `≤ 1328`)** refining
   `PageUnpermState.appendSlot` and writing `(q, v)` to the allocated slot.
2. **Deamortized virtual pop-back (`pagePopBackBoundedProg`, cost `≤ 1370`)** refining
   `PageUnpermState.popBackSlot`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageAppendBoundedProg`,
  `pagePopBackBoundedProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageAppendBounded`,
  `rwConfined_pageAppendBoundedProg`, `pageAppendBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pagePopBackBounded`,
  `rwConfined_pagePopBackBoundedProg`, `pagePopBackBoundedProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem rwConfined_readHdr_bind {L : PageArenaLayout} {i : ℕ} {R W : Set ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} (hR : L.ownedSet ⊆ R)
    (hi : i < 14) (hk : Memory.RWConfined R W s (k (s.mem (L.hdrBase + i)))) :
    Memory.RWConfined R W s (Memory.read (L.hdrBase + i) >>= k) :=
  Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (Set.subset_union_left.trans hR) hi) hk

private theorem pageWriteTailCount_framed {L : PageArenaLayout} {s : Memory.State} {rv : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hrv : rv < 4 * L.pgB) :
    Memory.FramedTriple L.w s
      (Memory.write (L.hdrBase + if (if side then 1 else 0) = 0 then 5 else 6) rv) 1 L.hdrSet
      fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
          st := { (extractPageUnperm L s.mem).st with
            tailCount := Function.update (extractPageUnperm L s.mem).st.tailCount side rv } } ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  have hb := pageRealizeBounds hvL hfr hwf
  rw [show (if (if side then 1 else 0) = 0 then 5 else 6) = if side then 6 else 5 by
    cases side <;> rfl]
  have hoff : (if side then 6 else 5) = 5 ∨ (if side then 6 else 5) = 6 := by split_ifs <;> omega
  have hout {A : Set ℕ} (hA : Disjoint L.hdrSet A) (a : ℕ) (ha : a ∈ A) :
      Function.update s.mem (L.hdrBase + if side then 6 else 5) rv a = s.mem a :=
    Function.update_of_ne (fun heq => Set.disjoint_right.mp hA ha ⟨by omega, by omega⟩) _ _
  refine Memory.FramedTriple.mono (Memory.FramedTriple.wellFormed hwf
    (Memory.FramedTriple.write (by omega) (by wram_omega [hb]) ⟨Nat.le_add_right _ _, by omega⟩
      (Q := fun _ t => t = ⟨Function.update s.mem (L.hdrBase + if side then 6 else 5) rv,
        s.frontier⟩) rfl)) le_rfl fun _ t ⟨ht, hwft⟩ => ?_
  subst t
  refine ⟨hwft, rfl, ?_, fun _ hd => arenaPairAt_congr hvL.hw_pos (hout hvL.hdisjHdrItem) hd⟩
  refine extractPageUnperm_of_sideMeta
    (fun k _ hk => Function.update_of_ne (by omega) _ _)
    (fun _ hd => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrDir) hd)
    (fun _ ht => readPacked_congr hvL.hw_pos (hout hvL.hdisjHdrTail) ht) ?_ ?_ ?_ <;>
    · ext s'
      cases side <;> cases s' <;> dsimp only [extractPageUnperm, extractPagePair] <;> grind

private def pageRebalanceSyncCleanProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, ph) => do
    pageMaybeStartJobProg L
    pageRunTicksBatchProg (L, 16)
    if ph = 0 then
      pageWriteCleanProg L.hdrBase 0 0 0
    else do
      let jk' ← Memory.read (L.hdrBase + 9)
      let q1' ← Memory.read (L.hdrBase + 4)
      let cvp ← Memory.read (L.hdrBase + 1)
      pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min cvp q1') 0

private theorem rwConfined_pageRebalanceSyncCleanProg {L : PageArenaLayout} {ph : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRebalanceSyncCleanProg (L, ph)) :=
  have hhW : L.hdrSet ⊆ W := fun _ ha => hW (Or.inl (Or.inl (Or.inl ha)))
  Memory.RWConfined.bind_same (rwConfined_pageMaybeStartJobProg hw
    (fun _ ha => hR (Or.inl (Or.inl ha))) hhW)
    (Memory.RWConfined.bind_same (rwConfined_pageRunTicksBatchProg hw hR hW)
      (Memory.RWConfined.ite (fun _ => rwConfined_pageWriteCleanProg hhW) fun _ =>
        rwConfined_readHdr_bind hR (by decide)
          (rwConfined_readHdr_bind hR (by decide)
            (rwConfined_readHdr_bind hR (by decide)
              (rwConfined_pageWriteCleanProg hhW)))))

private theorem realizesBounded_pageRebalanceSyncClean :
    RealizesBounded .exact pageRebalanceSyncCleanProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageMaybeStartJob, realizesBounded_pageRunTicksBatch,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, ph⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hfr2 (s') := (rwConfined_pageRunTicksBatchProg (L := L) (fuel := 16) (s := s')
      (hv.hwEq ▸ hv.hw_pos) subset_rfl subset_rfl).frontier_eq (w := 0)
    simp only [hfr2, pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem pageRebalanceSyncClean_after_raw {L : PageArenaLayout} {s t₁ : Memory.State}
    {slack : ℕ} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hwft1 : Memory.WellFormed L.w t₁) (hfrt1 : t₁.frontier = s.frontier)
    {st₁ : PagePairState} {sws₁ : List PhysSwap} {f₀ : ℕ → ℕ × ℕ} {u : PageUnpermState}
    (hut1 : extractPageUnperm L t₁.mem = ⟨st₁, u.cleanPhase, u.cleanVp, u.cleanOff⟩)
    (hat1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d = applySwaps sws₁ f₀ d)
    (hd_ms : PagePairState.DriftInv st₁.maybeStartJob slack)
    (hps1 : st₁.pageSize = L.pgB) (hti1 : st₁.totalItems ≤ L.nCap)
    {res : PageUnpermState × List PhysSwap}
    (hres : res = (let wb := iterSwaps PagePairState.tick 16 st₁.maybeStartJob
      (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩
        else ⟨wb.1, if wb.1.job = .idle then 2 else 1, min u.cleanVp (wb.1.fullPages true), 0⟩,
        sws₁ ++ wb.2))) :
    Memory.FramedTriple L.w t₁ (pageRebalanceSyncCleanProg (L, u.cleanPhase)) 1300 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 f₀ d := by
  have hst1 : extractPagePair L t₁.mem = st₁ := congrArg PageUnpermState.st hut1
  obtain ⟨hms_ps, _, hms_tc, _, _, hms_ti⟩ := PagePairState.maybeStartJob_meta st₁
  obtain ⟨_, _, _, _, _, hsw_b, _⟩ := PagePairState.iterTicks_driftInv.{0} 16 hd_ms
  dsimp only [pageRebalanceSyncCleanProg]
  rw [hres]
  dsimp only
  refine (pageMaybeStartJobProg_owned hwft1 hvL (hfrt1 ▸ hfr)
    (fun sd => hst1 ▸ hms_tc ▸ hps1 ▸ hms_ps ▸ hd_ms.valid.tailCount_lt sd)
    (hst1 ▸ hps1) (hst1 ▸ hti1)).call (c₂ := 1286) subset_rfl
    fun _ t₂ ⟨hw2, hf2, hu2, ha2⟩ _ => ?_
  have hst2 : extractPagePair L t₂.mem = st₁.maybeStartJob :=
    (congrArg PageUnpermState.st hu2).trans (congrArg PagePairState.maybeStartJob hst1)
  refine (pageRunTicksBatchProg_framedTriple hw2 hvL (hf2 ▸ hfrt1 ▸ hfr) (hst2 ▸ hd_ms)
    (hst2 ▸ hms_ps.trans hps1) (hst2 ▸ hms_ti.symm ▸ hti1) 16).call (c₂ := ((3 + 1) + 1) + 1)
    subset_rfl fun _ t₃ ⟨_, hw3, hf3, hu3, ha3⟩ _ => ?_
  set wb := iterSwaps PagePairState.tick 16 st₁.maybeStartJob
  have hf13 : t₃.frontier = s.frontier := hf3.trans (hf2.trans hfrt1)
  have hu2' : (extractPageUnperm L t₂.mem).st = st₁.maybeStartJob := hst2
  have hwbe : extractPagePair L t₃.mem = wb.1 :=
    (congrArg PageUnpermState.st hu3).trans (hu2' ▸ rfl)
  have ha3' : ∀ d < L.nCap, arenaPairAt L t₃.mem d = applySwaps (sws₁ ++ wb.2) f₀ d :=
    fun d hd => by
      rw [ha3 d hd, hu2', applySwaps_append]
      exact applySwaps_eqOn (fun j hj => (ha2 j hj).trans (hat1 j hj))
        (fun sw h => ⟨lt_of_lt_of_le (hsw_b sw h).1 (hms_ti.symm ▸ hti1),
          lt_of_lt_of_le (hsw_b sw h).2 (hms_ti.symm ▸ hti1)⟩) hd
  by_cases hp0 : u.cleanPhase = 0
  · rw [ite_eq_left hp0, ite_eq_left hp0]
    exact pageWriteClean_after hw3 hvL hfr hf13 hwbe ha3'
      (by decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide)
  · rw [ite_eq_right hp0, ite_eq_right hp0]
    have hhdr3 : L.hdrBase + 14 ≤ t₃.frontier := hf13 ▸ hfr.1
    have hmin : Fits L.w (min (t₃.mem (L.hdrBase + 1)) (t₃.mem (L.hdrBase + 4))) :=
      lt_of_le_of_lt (min_le_left _ _) (hw3.mem_fits _)
    have hcvp3 : t₃.mem (L.hdrBase + 1) = u.cleanVp := by
      change (extractPageUnperm L t₃.mem).cleanVp = _
      rw [hu3, hu2, hut1]
    have hq3 : t₃.mem (L.hdrBase + 4) = wb.1.fullPages true :=
      congrArg (fun x => x.fullPages true) hwbe
    iterate 3 framed_triple_step
    rw [hdr_idle_phase_eq, hwbe, hcvp3, hq3]
    exact pageWriteClean_after hw3 hvL hfr hf13 hwbe ha3'
      (by split_ifs <;> decide) (hcvp3 ▸ hq3 ▸ hmin) (Nat.two_pow_pos _) le_rfl

private def pageRawAppendBodyProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog Unit
  | (L, (sb, (tot, (rs, (ths, (q, v)))))) =>
    if tot < L.nCap ∧ rs < 4 * L.pgB - 1 ∧ ths < 4 * L.pgB then do
      writePairGenProg ((L.pairCfg, tot), (q, v))
      let kNew := (ths + rs) % (4 * L.pgB)
      let resNew := tot % (8 * L.pgB)
      pageWriteTailResProg ((L, (sb, kNew)), resNew)
      pageWriteTailOwnerProg ((L, resNew), (sb, kNew))
      Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs + 1)
    else pure ()

private theorem realizesBounded_pageRawAppendBody :
    RealizesBounded .exact pageRawAppendBodyProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePairGen, realizesBounded_pageWriteTailRes,
    realizesBounded_pageWriteTailOwner] cases ⟨L, sb, tot, rs, ths, q, v⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos), clientState_writePairGenProg] at *
    first
      | exact hfr | wram_omega [hb, Nat.mod_lt (ths + rs) (by omega : 0 < 4 * L.pgB)]
      | (have hlt := ResizableSuccinct.wOffV_add_one_lt_packedWords (n := L.nCap)
           (q_bits := L.qBits) (v_bits := L.vBits) hv.hw_pos (by assumption)
         have ⟨_, _, _, hitem⟩ := hfr
         have hitem' := hv.hwEq ▸ hitem
         refine ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits, ?_⟩
         dsimp only [PageArenaLayout.pairCfg]
         omega)

private def pageRawAppendProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, (q, v))) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let rs := if sb = 0 then rc.1 else rc.2
    let ths := if sb = 0 then th.1 else th.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        pageRawAppendBodyProg (L, (sb, (pageTot + rc.1 + rc.2, (rs, (ths, (q, v))))))
      else pure ()
    else pure ()

private theorem rwConfined_pageRawAppendProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawAppendProg (L, (sb, (q, v)))) :=
  have hmR := Set.subset_union_left.trans hR
  have hmW := Set.subset_union_left.trans hW
  have htR : L.tailSet ⊆ R := Set.subset_union_right.trans hmR
  have htW : L.tailSet ⊆ W := Set.subset_union_right.trans hmW
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
        (.ite (fun _ => .ite (fun _ => .ite (fun ⟨h1, _⟩ =>
          .bind_same (rwConfined_writePairGen hw h1 (Set.subset_union_right.trans hR)
            (Set.subset_union_right.trans hW))
            (.bind_same (rwConfined_pageWriteTailResProg hw htR htW)
              (.bind_same (rwConfined_pageWriteTailOwnerProg hw htR htW)
                (.write (hdr_mem_of_meta_sub hmW (by split_ifs <;> decide))))))
          fun _ => .pure _) fun _ => .pure _) fun _ => .pure _)))

private theorem realizesBounded_pageRawAppend :
    RealizesBounded .exact pageRawAppendProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageRawAppendBody]
    cases ⟨L, sb, ⟨q, v⟩⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg] at *
    first | exact hfr | wram_omega [hb] | stride_omega [hb]

private theorem pageRawAppendProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hr_lt : (extractPagePair L s.mem).tailCount side + 1 < 4 * L.pgB)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageRawAppendProg (L, (if side then 1 else 0, (q, v)))) 23
      L.ownedSet fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        (∀ d < L.nCap, arenaPairAt L t.mem d =
          if d = u.st.totalItems then (q, v) else arenaPairAt L s.mem d) := by
  dsimp only
  set u := extractPageUnperm L s.mem
  set st := extractPagePair L s.mem
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps (Nat.le_of_lt hcap)
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 21)
    (readHdrPair_bind hfr (by decide) (by decide) (c := 19)
      (readHdrPair_bind hfr (by decide) (by decide) (c := 17) ?_))
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le, htot_eq,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      st.tailCount side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7) else s.mem (L.hdrBase + 8)) =
      st.tailHead side by cases side <;> rfl]
  dsimp only [pageRawAppendBodyProg]
  rw [ite_eq_left ⟨hcap, Nat.lt_sub_of_add_lt hr_lt, hps ▸ hv.tailHead_lt side⟩]
  have ⟨_, _, _, hitem⟩ := hfr
  have hwp := writePairGenProg_framedTriple (cfg := L.pairCfg) (n := L.nCap) (d := st.totalItems)
    (q := q) (v := v) hwf hvL.hqBits hvL.hvBits hcap (by
      have := ResizableSuccinct.wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
        (v_bits := L.vBits) hvL.hw_pos hcap
      dsimp only [PageArenaLayout.pairCfg]
      omega)
  dsimp only [PageArenaLayout.pairCfg] at hwp
  refine (hwp.wellFormed hwf).call (c₂ := 9) Set.subset_union_right
    fun _ t₁ ⟨⟨_, ht1⟩, hw1⟩ hm1 => ?_
  have hf1 : t₁.frontier = s.frontier := ht1 ▸ rfl
  have hu1 : extractPageUnperm L t₁.mem = u :=
    extractPageUnperm_of_modifies_disjoint hvL.hw_pos hfr hvL.disjoint_item_meta hm1
  refine Memory.FramedTriple.weaken
    (Q₁ := fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩)
    (pageWriteTailEntry_bind (c := 1) hw1 hvL (hf1 ▸ hfr)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) fun _ hw2 hf2 hu2 =>
        (pageWriteTailCount_framed hw2 hvL (hf2 ▸ hf1 ▸ hfr) side hr_lt).weaken
          (fun _ ha => Or.inl (Or.inl ha)) fun _ _ ⟨hw3, hf3, hu3, _⟩ _ =>
            ⟨hw3, hf3.trans (hf2.trans hf1), by
              rw [hu3, hu2, hu1, PagePairState.rawAppend_eq, PagePairState.ringSlot]
              simp only [show u.st = st from rfl, hps]
              rfl⟩) Set.subset_union_left
    fun _ _ ⟨hw3, hf3, hu3⟩ hm2 => ⟨hw3, hf3, hu3, fun d hd => ?_⟩
  rw [arenaPairAt_of_modifies_disjoint hvL.hw_pos (hf1 ▸ hfr) hvL.disjoint_item_meta.symm hm2 hd,
    ht1]
  by_cases heq : d = u.st.totalItems
  · rw [ite_eq_left heq, heq]
    exact Prod.ext (pairQuotAt_writePair_self hvL.hw_pos s.mem hq)
      (pairValAt_writePair_self s.mem hv_lt)
  · rw [ite_eq_right heq]
    exact Prod.ext (pairQuotAt_writePair_of_ne hvL.hw_pos s.mem heq)
      (pairValAt_writePair_of_ne hvL.hw_pos s.mem heq)

private def pageRawPopBackProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let rs := if sb = 0 then rc.1 else rc.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        let tot := pageTot + rc.1 + rc.2
        if 0 < rs ∧ 0 < tot ∧ tot ≤ L.nCap then do
          let p₁ ← pageTailPhysBoundedProg (L, (sb, rs - 1))
          pageSwapTailSlotsProg (L, (p₁, tot - 1))
          Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs - 1)
        else pure ()
      else pure ()
    else pure ()

private theorem rwConfined_pageRawPopBackProg {L : PageArenaLayout} {sb : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawPopBackProg (L, sb)) :=
  have hti {S} (hS : L.ownedSet ⊆ S) : L.tailSet ∪ L.itemSet ⊆ S :=
    Set.union_subset (fun _ h => hS (Or.inl (Or.inr h))) (Set.subset_union_right.trans hS)
  have hmR := Set.subset_union_left.trans hR
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
        (fun _ => Memory.RWConfined.bind_same
          ((rwConfined_pageTailPhysBoundedProg hw (Set.subset_union_left.trans hR)).mono
            Set.Subset.rfl (Set.empty_subset _))
          (Memory.RWConfined.bind_same (rwConfined_pageSwapTailSlotsProg hw (hti hR) (hti hW))
            (Memory.RWConfined.write (hdr_mem_of_meta_sub (Set.subset_union_left.trans hW)
              (by split_ifs <;> decide)))))
        fun _ => Memory.RWConfined.pure _) fun _ => Memory.RWConfined.pure _)
        fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageRawPopBack :
    RealizesBounded .exact pageRawPopBackProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTailPhys,
    realizesBounded_pageSwapTailSlots] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hb := pageRealizeBounds hv hfr hmem
    try simp only [clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg,
      pagePrim_frontier_eq (hv.hwEq ▸ hv.hw_pos)] at *
    first | exact hfr | ((try split_ifs at *) <;> wram_omega [hb]) | stride_omega [hb]

private theorem pageRawPopBackProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) (hr_pos : 0 < (extractPagePair L s.mem).tailCount side) :
    let u := extractPageUnperm L s.mem
    let res := u.st.rawPopBack side
    Memory.FramedTriple L.w s (pageRawPopBackProg (L, if side then 1 else 0)) 56 L.ownedSet
      fun _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set st := extractPagePair L s.mem
  have hti_eq := hps ▸ st.totalItems_eq
  have htot_pos : 0 < st.totalItems := by cases side <;> omega
  have hp2_lo : st.totalPages * L.pgB ≤ st.totalItems - 1 := by cases side <;> omega
  have htc_sub := Nat.sub_lt hr_pos Nat.one_pos
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps hti
  refine readHdrPair_bind hfr (by decide) (by decide) (c := 54)
    (readHdrPair_bind hfr (by decide) (by decide) (c := 52) ?_)
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      st.tailCount side by cases side <;> rfl,
    htot_eq, ite_eq_left ⟨hr_pos, htot_pos, hti⟩]
  refine (pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side htc_sub).call_eq (c₂ := 45)
    (Set.empty_subset _) ((pageSwapTailSlotsProg_of_valid hwf hvL hfr hv hps hti side htc_sub
      hp2_lo (Nat.sub_lt htot_pos Nat.one_pos)).call (c₂ := 1) subset_rfl
      fun _ _ ⟨hw1, hf1, hu1, ha1⟩ _ => ?_)
  exact (pageWriteTailCount_framed hw1 hvL (hf1 ▸ hfr) side
    (lt_trans htc_sub (hps ▸ hv.tailCount_lt side))).weaken
    (fun _ ha => Or.inl (Or.inl (Or.inl ha))) fun _ _ ⟨hw2, hf2, hu2, ha2⟩ _ =>
      ⟨hw2, hf2.trans hf1, by
        rw [hu2, hu1, PagePairState.rawPopBack_eq]
        rfl,
      fun d hd => by
        rw [ha2 d hd, PagePairState.rawPopBack_eq, ha1 d hd]
        rfl⟩

/-- Deamortized virtual append refining `PageUnpermState.appendSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1328` memory operations). -/
def pageAppendBoundedProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, qv)) => do
    pageRawAppendProg (L, (sb, qv))
    let ph ← Memory.read (L.hdrBase + 0)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ coff = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else
      pure ()

/-- Read/write confinement of `pageAppendBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageAppendBoundedProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageAppendBoundedProg (L, (sb, (q, v)))) :=
  Memory.RWConfined.bind_same (rwConfined_pageRawAppendProg hw hR hW)
    (rwConfined_readHdr_bind hR (by decide)
      (rwConfined_readHdr_bind hR (by decide)
        (Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW)
          fun _ => Memory.RWConfined.pure _)))

/-- Exact width-oblivious Word-RAM realization of `pageAppendBoundedProg`. -/
theorem realizesBounded_pageAppendBounded :
    RealizesBounded .exact pageAppendBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageRawAppend, realizesBounded_pageRebalanceSyncClean]
    cases ⟨L, sb, ⟨q, v⟩⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have h1 := (rwConfined_pageRawAppendProg (L := L) (sb := sb) (q := q) (v := v)
      (hv.hwEq ▸ hv.hw_pos) subset_rfl subset_rfl).frontier_eq (w := 0) (s := s)
    simp only [h1] at *
    first | exact hfr | wram_omega [pageRealizeBounds hv hfr hmem]

private theorem slotOp_wbRes (u : PageUnpermState) (wb : PagePairState × List PhysSwap)
    (act : PageUnpermState × List PhysSwap)
    (hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) :
    (if u.cleanPhase = 0 then (⟨wb.1, 0, 0, 0⟩, wb.2)
      else if u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0) then
        (⟨wb.1, if wb.1.job = .idle then 2 else 1,
          min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2)
      else act) =
    (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩ else
      ⟨wb.1, if wb.1.job = .idle then 2 else 1,
        min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2) := by
  by_cases h0 : u.cleanPhase = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, hbr.resolve_left h0, ↓reduceIte]

/-- `Memory.FramedTriple` specification for `pageAppendBoundedProg` (`cost ≤ 1328` memory
operations, modifies at most `L.ownedSet`). -/
theorem pageAppendBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    let res := u.appendSlot side
    Memory.FramedTriple L.w s (pageAppendBoundedProg (L, (if side then 1 else 0, (q, v)))) 1328
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps res.2 (fun p => if p = u.st.totalItems then (q, v)
            else arenaPairAt L s.mem p) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hr_lt := hps ▸ hi.tailCount_succ_lt hph_lt side
  refine Memory.FramedTriple.mono ((pageRawAppendProg_framed hwf hvL hfr hi.valid hps hcap side
    hr_lt hq hv_lt).call (c₂ := (1300 + 1) + 1) subset_rfl
    fun _ t₁ ⟨hwft1, hfrt1, hut1, hat1⟩ _ => ?_) (by decide) fun _ _ h => h
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hfr.1
  iterate 2 framed_triple_step
  rw [show t₁.mem (L.hdrBase + 0) = u.cleanPhase from congrArg PageUnpermState.cleanPhase hut1,
    show t₁.mem (L.hdrBase + 12) = u.cleanOff from congrArg PageUnpermState.cleanOff hut1]
  by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
  · obtain ⟨hd_ms, _, _, hti_r⟩ := PagePairState.rawAppend_driftInv (hi.wb_boundary (by omega)) side
    obtain ⟨_, _, hps_r, _⟩ := PagePairState.rawAppend_valid_spec hi.valid (hps ▸ hr_lt)
    rw [ite_eq_left hbr]
    exact pageRebalanceSyncClean_after_raw hvL hfr hwft1 hfrt1 (sws₁ := []) (u := u) hut1 hat1
      hd_ms (hps_r.trans hps) (hti_r.symm ▸ hcap) (by
        dsimp only
        rw [PageUnpermState.appendSlot_def, slotOp_wbRes _ _ _ hbr, PagePairState.stepAppend_eq,
          List.nil_append])
  · rw [ite_eq_right hbr, PageUnpermState.appendSlot_def,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Memory.FramedTriple.pure ⟨rfl, hwft1, hfrt1, hut1, hat1⟩

/-- Deamortized virtual popBack refining `PageUnpermState.popBackSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1370` memory operations). -/
def pagePopBackBoundedProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    pageRawPopBackProg (L, sb)
    let ph ← Memory.read (L.hdrBase + 0)
    let co ← pageReadScalarPairProg (L.hdrBase + 1, L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ co.2 = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else if ph = 2 then
      pure ()
    else do
      let r1New ← Memory.read (L.hdrBase + 6)
      pageWriteCleanProg L.hdrBase ph (min co.1 r1New) 0

/-- Read/write confinement of `pagePopBackBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pagePopBackBoundedProg {L : PageArenaLayout} {sb : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pagePopBackBoundedProg (L, sb)) :=
  Memory.RWConfined.bind_same (rwConfined_pageRawPopBackProg hw hR hW)
    (rwConfined_readHdr_bind hR (by decide)
      (rwConfined_readHdrPair_bind (Set.subset_union_left.trans hR) (by decide) (by decide)
        (Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW) fun _ =>
          Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
            rwConfined_readHdr_bind hR (by decide)
              (rwConfined_pageWriteCleanProg fun _ ha => hW (Or.inl (Or.inl (Or.inl ha)))))))

/-- Exact width-oblivious Word-RAM realization of `pagePopBackBoundedProg`. -/
theorem realizesBounded_pagePopBackBounded :
    RealizesBounded .exact pagePopBackBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageRawPopBack, realizesBounded_pageReadScalarPair,
    realizesBounded_pageRebalanceSyncClean, realizesBounded_pageWriteScalarTriple] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hvL, hfr⟩ := h
    have h1 := (rwConfined_pageRawPopBackProg (L := L) (sb := sb) (hvL.hwEq ▸ hvL.hw_pos)
      subset_rfl subset_rfl).frontier_eq (w := 0) (s := s)
    simp only [clientState_pageReadScalarPairProg, h1] at *
    first | exact hfr | wram_omega [pageRealizeBounds hvL hfr hmem]

/-- `Memory.FramedTriple` specification for `pagePopBackBoundedProg` (`cost ≤ 1370` memory
operations, modifies at most `L.ownedSet`). -/
theorem pagePopBackBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool)
    (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    (hpos : 0 < (extractPagePair L s.mem).virtLen side) :
    let u := extractPageUnperm L s.mem
    let res := u.popBackSlot side
    Memory.FramedTriple L.w s (pagePopBackBoundedProg (L, if side then 1 else 0)) 1370 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  refine Memory.FramedTriple.mono ((pageRawPopBackProg_framed hwf hvL hfr hi.valid hps hti side
    (hi.tailCount_pos_of_virtLen hph_lt hpos)).call (c₂ := 1302 + 1) subset_rfl
    fun _ t₁ ⟨hwft1, hfrt1, hut1, hat1⟩ _ => ?_) (by decide) fun _ _ h => h
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hfr.1
  framed_triple_step
  refine readHdrPair_bind (hfrt1 ▸ hfr) (by decide) (by decide) (c := 1300) ?_
  rw [show t₁.mem (L.hdrBase + 0) = u.cleanPhase from congrArg PageUnpermState.cleanPhase hut1,
    show (t₁.mem (L.hdrBase + 1), t₁.mem (L.hdrBase + 12)) = (u.cleanVp, u.cleanOff) from
      Prod.ext (congrArg PageUnpermState.cleanVp hut1) (congrArg PageUnpermState.cleanOff hut1)]
  by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
  · obtain ⟨hd_ms, hps1, _, _, hti_r, _⟩ :=
      PagePairState.rawPopBack_driftInv.{0} (hi.wb_boundary (by omega)) hpos
    rw [ite_eq_left hbr]
    exact pageRebalanceSyncClean_after_raw hvL hfr hwft1 hfrt1 hut1 hat1 hd_ms (hps1.trans hps)
      (hti_r ▸ le_trans (Nat.sub_le _ _) hti)
      (by rw [PageUnpermState.popBackSlot_def, slotOp_wbRes _ _ _ hbr,
        PagePairState.stepPopBack_eq])
  · rw [ite_eq_right hbr, PageUnpermState.popBackSlot_def]
    dsimp only
    rw [ite_eq_right (by omega : u.cleanPhase ≠ 0),
      ite_eq_right (by omega : ¬(u.cleanPhase = 1 ∨ u.cleanPhase = 2 ∧ u.cleanOff = 0))]
    by_cases hp2 : u.cleanPhase = 2
    · rw [ite_eq_left hp2, ite_eq_left hp2, ite_eq_left hp2]
      exact Memory.FramedTriple.pure ⟨rfl, hwft1, hfrt1, hut1, hat1⟩
    · rw [ite_eq_right hp2, ite_eq_right hp2, ite_eq_right hp2]
      exact readMin_writeClean_framed hwft1 hvL hfr hfrt1 (congrArg PageUnpermState.st hut1) hat1
        (by decide) (congrArg (fun x => x.st.tailCount true) hut1) hph_lt.le (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
