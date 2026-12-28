/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherJob
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Gathering the records of local jobs: the program

`ParseTable/LocalDirectoryGather` holds the registers, the initialization phase `stepInit` and
the phases of a job, and `ParseTable/LocalDirectoryGatherJob` one job `innerBody` with what it
reads, `GatherJobSpec`, its budgets and the segments it stores. This file loops the job over the
lanes of every base of a layout: after `stepInit`, for every base it runs `innerBody` for lanes
`0, 1, …, twoPowR - 1` and then moves to the next base entry. It names the step and arena
budgets of the whole program and proves that the program stores the record of every job.

## Main definitions

* `LocalDirectoryGather.code`: the gather program.
* `LocalDirectoryGather.slotTicks`, `LocalDirectoryGather.totalTicks`: the steps of a job with
  its loop overhead, and of the whole program.
* `LocalDirectoryGather.slotArena`, `LocalDirectoryGather.totalArena`: the arena words of a job,
  and of all jobs.

## Main results

* `LocalDirectoryGather.exec`: from memory as `GatherJobSpec` describes it, with `hdrBase` at the
  header and `basePtr` at the layout's index into the layout table, `code` runs within
  `totalTicks` steps, stores the record of every job `(b, s)` at cell
  `recsBase + 12 * (b * twoPowR + s)` and changes no memory cell below the range frame.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

namespace LocalDirectoryGather

/-! ### The program -/

/-- Start a base at lane zero. -/
private def resetS : Code .exact 48 :=
  (ram_exact[sCur ← zero] : Code .exact 48)

/-- Move to the next base entry, seven words on, with one base fewer to go. -/
private def stepNextBase : Code .exact 48 :=
  ram_exact[t0 ← #7; basePtr ← basePtr + t0; bRem ← bRem - one]

/-- The jobs of one base, lane by lane, then the move to the next base. -/
private def outerBody : Code .exact 48 :=
  .seq resetS (.seq (.loop (.lt sCur laneCount) innerBody) stepNextBase)

/-- The gather program: `stepInit`, then the jobs of every base of the layout. -/
def code : Code .exact 48 :=
  .seq stepInit (.loop (.lt zero bRem) outerBody)

/-! ### Register frames -/

/-- A job keeps the base registers and the constants, and writes the job registers. -/
private theorem innerBody_frame :
    innerBody.Preserves hdrBase ∧ innerBody.Preserves basePtr ∧ innerBody.Preserves bRem ∧
      innerBody.Preserves laneCount ∧ innerBody.Preserves zero ∧ innerBody.Preserves one ∧
      ¬innerBody.Preserves sCur ∧ ¬innerBody.Preserves curRec ∧ ¬innerBody.Preserves idxCur ∧
      ¬innerBody.Preserves arenaPtr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (innerBody_preserves_iff (by decide)).mpr (by decide)
    | exact fun h => absurd ((innerBody_preserves_iff (by decide)).mp h) (by decide)

/-- A base keeps `hdrBase`, `laneCount` and the constants, and writes the base and job
registers. -/
private theorem outerBody_frame :
    outerBody.Preserves hdrBase ∧ outerBody.Preserves laneCount ∧ outerBody.Preserves zero ∧
      outerBody.Preserves one ∧ ¬outerBody.Preserves basePtr ∧ ¬outerBody.Preserves bRem ∧
      ¬outerBody.Preserves curRec ∧ ¬outerBody.Preserves idxCur ∧
      ¬outerBody.Preserves arenaPtr := by
  obtain ⟨h0, -, -, h3, h4, h5, -, h7, h8, h9⟩ := innerBody_frame
  unfold outerBody
  exact ⟨⟨by decide, h0, by decide⟩, ⟨by decide, h3, by decide⟩, ⟨by decide, h4, by decide⟩,
    ⟨by decide, h5, by decide⟩, fun h => absurd h.2.2 (by decide),
    fun h => absurd h.2.2 (by decide), fun h => h7 h.2.1, fun h => h8 h.2.1, fun h => h9 h.2.1⟩

/-! ### Budgets -/

/-- Arena words of the job of base `b` at lane number `k`: `jobArena` of its segments
`jobSeg … mem0 s` for the lane `s` numbered `k`, or `0` if `k` is not below `2 ^ rVal`. -/
@[expose] def slotArena (gcfg : GatherCfg)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem0 : ℕ → ℕ) (b : Fin gcfg.outB) (k : ℕ) : ℕ :=
  if hk : k < 2 ^ gcfg.rVal then
    let s := (BitString.equivFin gcfg.rVal).symm ⟨k, hk⟩
    jobArena (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
      (claims b s) dirBits payBits mem0 s)
  else 0

/-- Steps of the job of base `b` at lane number `k` with the 2 steps of its loop iteration:
`jobTicks` of the job plus 2, or `0` if `k` is not below `2 ^ rVal`. The received block of row
`e` has payload width `wFn (e.1 + (e.2 ^^^ k))`. -/
@[expose] def slotTicks (gcfg : GatherCfg) (wcfg : WindowConfig) (prefLen : ℕ)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (wFn : ℕ → ℕ) (b : Fin gcfg.outB) (k : ℕ) : ℕ :=
  if hk : k < 2 ^ gcfg.rVal then
    let s := (BitString.equivFin gcfg.rVal).symm ⟨k, hk⟩
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let recvWs := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ k))
    jobTicks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefLen gcfg.qDir
      (baseEntries b).baseTagLen (eLocalJobLane lane).length (haloEntries b).length
      (wps b s) recvWs + 2
  else 0

/-- Arena words of all `outB * twoPowR` jobs: the sum of `slotArena` over the bases and lane
numbers. -/
@[expose] def totalArena (gcfg : GatherCfg)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem0 : ℕ → ℕ) : ℕ :=
  ((List.range gcfg.outB).map fun bIdx =>
    if hb : bIdx < gcfg.outB then
      ((List.range gcfg.twoPowR).map
        (slotArena gcfg baseObjs haloEntries recvEntries wps claims
          dirBits payBits mem0 ⟨bIdx, hb⟩)).sum
    else 0).sum

/-- Steps of `code`: 22 for `stepInit` and the exit of the loop over the bases, and for every base
8 (its iteration of the loop over the bases, the start, the move to the next base and the exit of
its loop over the lanes) plus `slotTicks` of its jobs. -/
@[expose] def totalTicks (gcfg : GatherCfg) (wcfg : WindowConfig) (prefLen : ℕ)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (wFn : ℕ → ℕ) : ℕ :=
  22 + ((List.range gcfg.outB).map fun bIdx =>
    if hb : bIdx < gcfg.outB then
      8 + ((List.range gcfg.twoPowR).map
        (slotTicks gcfg wcfg prefLen baseEntries haloEntries recvEntries wps wFn
          ⟨bIdx, hb⟩)).sum
    else 0).sum

/-! ### The records written so far -/

/-- The records of the jobs of index below `n` are stored, with their cells below
`recsBase + 12 * n` and their segments `job b s` in the arena below `ar`, and memory `m` agrees
with `mem0` below the range frame. The job `(b, s)` has index `b * twoPowR + s`. -/
private def Gathered (w : ℕ) (gcfg : GatherCfg)
    (job : Fin gcfg.outB → BitString gcfg.rVal → Segments) (n ar : ℕ) (m mem0 : ℕ → ℕ) : Prop :=
  (∀ b s, b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val < n →
    StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * n) gcfg.arenaBase ar
      (gcfg.outB * gcfg.twoPowR)
      (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
      m (job b s)) ∧
  ∀ a, a < gcfg.outFrame → m a = mem0 a

/-- Distinct jobs have distinct indices. -/
private theorem eq_of_index_eq {gcfg : GatherCfg} (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    {b b' : Fin gcfg.outB} {s s' : BitString gcfg.rVal}
    (h : b'.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s').val =
      b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) : b' = b ∧ s' = s := by
  have := finProdFinEquiv.injective (a₁ := (b', BitString.equivFin gcfg.rVal s'))
    (a₂ := (b, BitString.equivFin gcfg.rVal s)) (Fin.ext (by
      simp only [finProdFinEquiv_apply_val, ← hTwoPow, Nat.mul_comm gcfg.twoPowR]
      omega))
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact this

variable {w hdr0 lamIdx baseTbl0 : ℕ} {gcfg : GatherCfg} {wcfg : WindowConfig}
  {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
  {baseEntries : Fin gcfg.outB → BaseEntry} {baseObjs : Fin gcfg.outB → LocalJobBase}
  {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
  {haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ)} {recvEntries : Fin gcfg.outB → List (ℕ × ℕ)}
  {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)}
  {claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ}
  {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ}

/-- One more job `(b, s)`, of index `n`, whose record is stored at cell `recsBase + 12 * n` with
its segments in the arena below `ar'`, and which changed memory only in `[outFrame, laneEnd)`, in
its record and in `[ar, ar')`: the records of index below `n + 1` are stored. -/
private theorem Gathered.succ {job : Fin gcfg.outB → BitString gcfg.rVal → Segments}
    {n ar ar' laneEnd : ℕ} {m m' mem0 : ℕ → ℕ} (h : Gathered w gcfg job n ar m mem0)
    (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal) (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (hn : b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val = n)
    (hOut : gcfg.outFrame ≤ laneEnd) (hLane : laneEnd ≤ gcfg.recsBase)
    (hRecAr : gcfg.recsBase + 12 * n + 12 ≤ gcfg.arenaBase) (hArGe : gcfg.arenaBase ≤ ar)
    (hArLe : ar ≤ ar')
    (hNew : StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (n + 1))
      gcfg.arenaBase ar' (gcfg.outB * gcfg.twoPowR) (gcfg.recsBase + 12 * n) m' (job b s))
    (hFr : ∀ a, a < gcfg.outFrame ∨ laneEnd ≤ a → a < gcfg.recsBase + 12 * n ∨
      gcfg.recsBase + 12 * n + 12 ≤ a → a < ar ∨ ar' ≤ a → m' a = m a) :
    Gathered w gcfg job (n + 1) ar' m' mem0 := by
  refine ⟨fun b' s' hlt => ?_, fun a ha =>
    (hFr a (.inl ha) (.inl (by omega)) (.inl (by omega))).trans (h.2 a ha)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hprev | heq
  · have h' := h.1 b' s' hprev
    exact h'.mono (by omega) hArLe
      (fun a ha => hFr a (.inl ha) (.inl (by omega)) (.inl (by omega)))
      (fun a h1 h2 => hFr a (.inr (by omega)) (.inl (by omega)) (.inl (by omega)))
      (fun a h1 h2 => hFr a (.inr (by omega)) (.inr (by omega)) (.inl h2))
  · obtain ⟨rfl, rfl⟩ := eq_of_index_eq hTwoPow (heq.trans hn.symm)
    rwa [hn]

/-! ### The loops -/

/-- One more term of a sum over `List.range`, and the partial sums are at most the full one. -/
private theorem sum_range_step (f : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k ∧
      ((List.range (k + 1)).map f).sum ≤ ((List.range n).map f).sum :=
  ⟨List.sum_range_succ .., ((List.range_sublist.2 hk).map f).sum_le_sum fun _ _ => Nat.zero_le _⟩

/-- The jobs of base `b`, from the job registers at its first job and an arena cursor `arCur`,
with the records of the jobs of the earlier bases stored. -/
private theorem outerBody_exec {mem0 : ℕ → ℕ}
    (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (arCur : ℕ) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR : z.regs bRem = gcfg.outB - b.val) (hTR : z.regs laneCount = gcfg.twoPowR)
    (hCR : z.regs curRec = gcfg.recsBase + 12 * (b.val * gcfg.twoPowR))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR) (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1) (hArGe : gcfg.arenaBase ≤ arCur)
    (hFitTbl : Fits w (baseTbl0 + 7 * gcfg.outB))
    (hG : Gathered w gcfg (fun b s => jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
      (wps b s) (claims b s) dirBits payBits mem0 s) (b.val * gcfg.twoPowR) arCur z.mem mem0)
    (hFitAr : Fits w (arCur + ((List.range gcfg.twoPowR).map
      (slotArena gcfg baseObjs haloEntries recvEntries wps claims
        dirBits payBits mem0 b)).sum)) :
    let arRow := ((List.range gcfg.twoPowR).map
      (slotArena gcfg baseObjs haloEntries recvEntries wps claims
        dirBits payBits mem0 b)).sum
    let tkRow := ((List.range gcfg.twoPowR).map
      (slotTicks gcfg wcfg prefBits.length baseEntries haloEntries recvEntries
        wps wFn b)).sum
    ∃ y, ExecWithin w outerBody z y (tkRow + 6) ∧
      y.regs basePtr = baseTbl0 + 7 * (b.val + 1) ∧ y.regs bRem = gcfg.outB - (b.val + 1) ∧
      y.regs curRec = gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR) ∧
      y.regs idxCur = (b.val + 1) * gcfg.twoPowR ∧ y.regs arenaPtr = arCur + arRow ∧
      Gathered w gcfg (fun b s => jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
        (wps b s) (claims b s) dirBits payBits mem0 s) ((b.val + 1) * gcfg.twoPowR)
        (arCur + arRow) y.mem mem0 := by
  dsimp only
  set arF := slotArena gcfg baseObjs haloEntries recvEntries wps claims
    dirBits payBits mem0 b
  set tkF := slotTicks gcfg wcfg prefBits.length baseEntries haloEntries recvEntries
    wps wFn b
  let I (y : Data 48) : Prop :=
    y.regs sCur ≤ gcfg.twoPowR ∧
      y.regs curRec = gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + y.regs sCur) ∧
      y.regs idxCur = b.val * gcfg.twoPowR + y.regs sCur ∧
      y.regs arenaPtr = arCur + ((List.range (y.regs sCur)).map arF).sum ∧
      Gathered w gcfg (fun b s => jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
        (wps b s) (claims b s) dirBits payBits mem0 s) (b.val * gcfg.twoPowR + y.regs sCur)
        (arCur + ((List.range (y.regs sCur)).map arF).sum) y.mem mem0
  let Φ (y : Data 48) : ℕ :=
    ((List.range gcfg.twoPowR).map tkF).sum - ((List.range (y.regs sCur)).map tkF).sum
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := innerBody_frame
  apply WP.exists_execWithin
  wram_exec [outerBody, resetS, hZ]
  wram_loop_potential I potential Φ [hH, hB, hBR, hTR, hCR, hI, hA, hZ, hO,
    Nat.add_zero, Nat.zero_le, List.range_zero, List.map_nil, List.sum_nil]
  · rintro v m ⟨hle, hcr, hi, ha, hG'⟩ hlt
    have hk : v sCur < gcfg.twoPowR := by omega
    set s0 : BitString gcfg.rVal := (BitString.equivFin gcfg.rVal).symm ⟨v sCur, spec.twoPow ▸ hk⟩
    have hs0Val : (BitString.equivFin gcfg.rVal s0).val = v sCur := by simp [s0]
    have hArF : arF (v sCur) = jobArena (jobSeg gcfg (baseObjs b) (haloEntries b)
        (recvEntries b) (wps b s0) (claims b s0) dirBits payBits mem0 s0) :=
      dite_eq_left (spec.twoPow ▸ hk)
    obtain ⟨hArStep, hArLe⟩ := sum_range_step arF hk
    obtain ⟨hTkStep, hTkLe⟩ := sum_range_step tkF hk
    have hFitJob : Fits w (arCur + ((List.range (v sCur)).map arF).sum + jobArena (jobSeg gcfg
        (baseObjs b) (haloEntries b) (recvEntries b) (wps b s0) (claims b s0) dirBits payBits
        mem0 s0)) := hFitAr.of_le (by omega)
    wram_call (innerBody_exec spec b s0 (arCur := arCur + ((List.range (v sCur)).map arF).sum)
      ..) framed [hH, hB, hcr, hi, ha, hO, hs0Val, hFitJob]
      with v1 m1 ⟨hs1, hcr1, hi1, ha1, hst0, hF⟩
    · have hRB := (spec.record_bounds b s0).2
      rw [hs0Val] at hRB
      refine ⟨⟨by omega, by omega, by omega, by rw [hs1, hArStep]; omega, ?_⟩, ?_⟩
      · rw [hs1, hArStep, hArF, ← Nat.add_assoc, ← Nat.add_assoc]
        exact hG'.succ spec.twoPow b s0 (by rw [hs0Val]) (hLane := spec.laneRecs b s0)
          (hOut := spec.outLane.trans (Nat.le_add_right ..)) (by omega) (by omega)
          (Nat.le_add_right ..) hst0 hF
      · rw [hTkStep] at hTkLe
        wram_simp [Φ]
        simp only [hs1, hTkStep, tkF, slotTicks, dite_eq_left (spec.twoPow ▸ hk), s0, jobTicks]
          at hTkLe ⊢
        omega
    · exact hG'.2
  · rintro v m ⟨hle, hcr, hi, ha, hG'⟩ hstop
    have hk : v sCur = gcfg.twoPowR := by omega
    rw [hk, ← Nat.add_one_mul] at hcr hi hG'
    rw [hk] at ha
    wram_exec [stepNextBase, hB, hBR, hO]
    wram_simp [Φ, hk]
    exact ⟨by omega, by omega, by omega, hcr, hi, ha, hG'⟩

/-- The loop over the bases, from the registers that `stepInit` sets and memory that agrees
below the range frame with `mem0`. -/
private theorem bases_exec {mem0 : ℕ → ℕ}
    (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0)
    (hBR : z.regs bRem = gcfg.outB) (hTR : z.regs laneCount = gcfg.twoPowR)
    (hCR : z.regs curRec = gcfg.recsBase) (hI : z.regs idxCur = 0)
    (hA : z.regs arenaPtr = gcfg.arenaBase) (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitTbl : Fits w (baseTbl0 + 7 * gcfg.outB))
    (hFitEnd : Fits w (gcfg.arenaBase +
      totalArena gcfg baseObjs haloEntries recvEntries wps claims
        dirBits payBits mem0)) :
    ∃ y, ExecWithin w (.loop (.lt zero bRem) outerBody) z y
        (totalTicks gcfg wcfg prefBits.length baseEntries haloEntries
          recvEntries wps wFn - 20) ∧
      Gathered w gcfg (fun b s => jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
        (wps b s) (claims b s) dirBits payBits mem0 s) (gcfg.outB * gcfg.twoPowR)
        (gcfg.arenaBase + totalArena gcfg baseObjs haloEntries recvEntries wps claims
          dirBits payBits mem0) y.mem mem0 := by
  let rowAr (bIdx : ℕ) := if hb : bIdx < gcfg.outB then ((List.range gcfg.twoPowR).map
    (slotArena gcfg baseObjs haloEntries recvEntries wps claims
      dirBits payBits mem0 ⟨bIdx, hb⟩)).sum else 0
  let rowTk (bIdx : ℕ) := if hb : bIdx < gcfg.outB then 8 + ((List.range gcfg.twoPowR).map
    (slotTicks gcfg wcfg prefBits.length baseEntries haloEntries recvEntries
      wps wFn ⟨bIdx, hb⟩)).sum else 0
  have hFitEnd' : Fits w (gcfg.arenaBase + ((List.range gcfg.outB).map rowAr).sum) := hFitEnd
  let I (y : Data 48) : Prop :=
    let k := gcfg.outB - y.regs bRem
    y.regs bRem ≤ gcfg.outB ∧ y.regs basePtr = baseTbl0 + 7 * k ∧
      y.regs curRec = gcfg.recsBase + 12 * (k * gcfg.twoPowR) ∧
      y.regs idxCur = k * gcfg.twoPowR ∧
      y.regs arenaPtr = gcfg.arenaBase + ((List.range k).map rowAr).sum ∧
      Gathered w gcfg (fun b s => jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
        (wps b s) (claims b s) dirBits payBits mem0 s) (k * gcfg.twoPowR)
        (gcfg.arenaBase + ((List.range k).map rowAr).sum) y.mem mem0
  let Φ (y : Data 48) : ℕ := ((List.range gcfg.outB).map rowTk).sum -
    ((List.range (gcfg.outB - y.regs bRem)).map rowTk).sum
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := outerBody_frame
  apply WP.exists_execWithin
  wram_loop_potential I potential Φ [hH, hB, hBR, hTR, hCR, hI, hA, hZ, hO, Nat.sub_self,
    Nat.zero_mul, Nat.mul_zero, Nat.add_zero, le_rfl, List.range_zero, List.map_nil, List.sum_nil]
  · exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), hBel⟩
  · rintro v m ⟨hle, hb, hcr, hi, ha, hG⟩ hlt
    obtain ⟨k, hkdef⟩ : ∃ k, k = gcfg.outB - v bRem := ⟨_, rfl⟩
    rw [← hkdef] at hb hcr hi ha hG
    have hk : k < gcfg.outB := by omega
    let b0 : Fin gcfg.outB := ⟨k, hk⟩
    have hb0 : b0.val = k := rfl
    have hRowAr : rowAr k = ((List.range gcfg.twoPowR).map (slotArena gcfg baseObjs
        haloEntries recvEntries wps claims dirBits payBits mem0 b0)).sum := dite_eq_left hk
    have hRowTk : rowTk k = 8 + ((List.range gcfg.twoPowR).map (slotTicks gcfg wcfg
        prefBits.length baseEntries haloEntries recvEntries wps wFn b0)).sum :=
      dite_eq_left hk
    obtain ⟨hArStep, hArLe⟩ := sum_range_step rowAr hk
    obtain ⟨hTkStep, hTkLe⟩ := sum_range_step rowTk hk
    have hFitRow : Fits w (gcfg.arenaBase + ((List.range k).map rowAr).sum +
        ((List.range gcfg.twoPowR).map (slotArena gcfg baseObjs haloEntries
          recvEntries wps claims dirBits payBits mem0 b0)).sum) := hFitEnd'.of_le (by omega)
    wram_call (outerBody_exec spec b0 (gcfg.arenaBase + ((List.range k).map rowAr).sum) ..) framed
      [hH, hb0, hb, hTR, hcr, hi, ha, hZ, hO, hG, hFitRow]
      with v1 m1 ⟨hb1, hbr1, hcr1, hi1, ha1, hG1⟩
    · have hk1 : gcfg.outB - v1 bRem = k + 1 := by omega
      refine ⟨⟨by omega, by rw [hk1, hb1], by rw [hk1, hcr1], by rw [hk1, hi1], ?_, ?_⟩, ?_⟩
      · rw [hk1, hArStep, hRowAr]
        omega
      · rw [hk1, hArStep, hRowAr, ← Nat.add_assoc]
        exact hG1
      · wram_simp [Φ]
        rw [hk1, ← hkdef]
        omega
  · rintro v m ⟨hle, _, _, _, _, hG⟩ hstop
    simp only [show v bRem = 0 by omega, Nat.sub_zero] at hG
    refine ⟨?_, hG⟩
    have : totalTicks gcfg wcfg prefBits.length baseEntries haloEntries
        recvEntries wps wFn = 22 + ((List.range gcfg.outB).map rowTk).sum := rfl
    simp only [Φ, hBR, Nat.sub_self, List.range_zero, List.map_nil, List.sum_nil]
    omega

/-- The record of job `(b, s)`, with index `b * twoPowR + s`, lies within the `outB * twoPowR`
jobs. -/
private theorem index_lt {gcfg : GatherCfg} (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) :
    b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val < gcfg.outB * gcfg.twoPowR := by
  have h := (finProdFinEquiv (b, BitString.equivFin gcfg.rVal s)).isLt
  simp only [finProdFinEquiv_apply_val, ← hTwoPow] at h
  rw [Nat.mul_comm b.val]
  omega

/-- From memory `x.mem` as `GatherJobSpec` describes it, with `hdrBase` holding the header
address `hdr0` and `basePtr` the layout's index `lamIdx` into the layout table, whose entry at
`layoutTblPtr + lamIdx` (an address that fits a word) is the base table `baseTbl0`, with the range
frame at or before the records, and with the end of the arena words of all jobs fitting a word,
`code` runs within `totalTicks` steps. It stores the record of every job `(b, s)` of the layout
at cell `recsBase + 12 * (b * twoPowR + s)` and changes no memory cell below `outFrame`. -/
theorem exec (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx)) (hFrameRecs : gcfg.outFrame ≤ gcfg.recsBase)
    (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn x.mem)
    (hFitEnd : Fits w (gcfg.arenaBase +
      totalArena gcfg baseObjs haloEntries recvEntries wps claims
        dirBits payBits x.mem)) :
    ∃ y, ExecWithin w code x y (totalTicks gcfg wcfg prefBits.length baseEntries
        haloEntries recvEntries wps wFn) ∧
      (∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal),
        Stored w y.mem (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
          (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
            (claims b s) dirBits payBits x.mem s)) ∧
      ∀ a, a < gcfg.outFrame → y.mem a = x.mem a := by
  have hFitHdr : Fits w (hdr0 + 17) :=
    hFitEnd.of_le (by have := spec.belowHdr; have := spec.recsAr; omega)
  have hFitTbl : Fits w (baseTbl0 + 7 * gcfg.outB) :=
    hFitEnd.of_le (by have := spec.belowBaseTbl; have := spec.recsAr; omega)
  apply WP.exists_execWithin
  unfold code
  wram_call (stepInit_exec (w := w) (hdr0 := hdr0) (lamIdx := lamIdx) (recs := gcfg.recsBase)
      (arena := gcfg.arenaBase) (tbl := gcfg.layoutTblPtr) (bases := gcfg.outB)
      (lanes := gcfg.twoPowR) ..) framed
    [hHdr, hLam, spec.mem_hdr (fun _ _ => rfl) 13 gcfg.recsBase,
      spec.mem_hdr (fun _ _ => rfl) 14 gcfg.arenaBase,
      spec.mem_hdr (fun _ _ => rfl) 15 gcfg.layoutTblPtr,
      spec.mem_hdr (fun _ _ => rfl) 16 gcfg.outB, spec.mem_hdr (fun _ _ => rfl) 17 gcfg.twoPowR,
      hFitHdr, hFitLam]
    with v0 m0 ⟨hm0, h0B, h0BR, h0TR, h0CR, h0I, h0A, h0Z, h0O⟩
  rw [hLayout] at h0B
  have := stepInit_preserves (i := hdrBase) (.inl rfl)
  obtain ⟨y, hy, hG⟩ := bases_exec spec (x.havoc stepInit v0 m0) (by wram_simp [hHdr]) h0B h0BR
    h0TR h0CR h0I h0A h0Z h0O (fun a _ => by rw [Data.havoc_mem, hm0]) hFitTbl hFitEnd
  refine WP.of_execWithin hy ⟨?_, fun b s => (hG.1 b s (index_lt spec.twoPow b s)).stored, hG.2⟩
  simp only [totalTicks]
  omega

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
