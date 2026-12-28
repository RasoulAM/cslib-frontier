/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherSpec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Gathering the records of local jobs: one job

`ParseTable/LocalDirectoryGather` holds the phases of the gather program that writes the issuer
records of the jobs `(b, s)` of a layout, and `ParseTable/LocalDirectoryGatherSpec` the header
`GatherCfg`, the `pre` phase `stepEmitPre` and what that phase reads, `GatherSpec`. This file runs
one whole job: `stepEmitPre`, then the halo phase `stepEmitHalo`, then the receive phase
`stepEmitRecv`. It states what the job reads beyond `GatherSpec`, names the segments that the job
stores and its step and arena budgets, and proves that the job stores a record of these segments.

## Main definitions

* `LocalDirectoryGather.innerBody`: one job.
* `LocalDirectoryGather.jobSeg`: the segments of job `(b, s)`.
* `LocalDirectoryGather.jobTicks`, `LocalDirectoryGather.jobArena`: the steps of a job and the
  arena words of its segments.
* `LocalDirectoryGather.StoredBounded`: a stored record whose cells and segments lie in given
  ranges.
* `LocalDirectoryGather.GatherJobSpec`: `GatherSpec` together with the bits of `mid` and `post`,
  the claims, the halo tables and the received blocks.

## Main results

* `LocalDirectoryGather.innerBody_exec`: from memory as `GatherJobSpec` describes it below the
  range frame, `innerBody` stores the record of job `(b, s)`, with its segments in the arena below
  the arena cursor plus `jobArena`.
* `LocalDirectoryGather.innerBody_preserves_iff`: the loop-state registers that `innerBody` keeps.
* `LocalDirectoryGather.StoredBounded.mono`: such a record stays stored in memory that agrees on
  its ranges.
* `LocalDirectoryGather.jobArena_le_bits_length`: a job has at most as many arena words as bits.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
  Cslib.Encoding

namespace LocalDirectoryGather

/-! ### One job -/

/-- One job: the `pre` phase, then the halo phase, then the receive phase. -/
def innerBody : Code .exact 48 :=
  .seq stepEmitPre (.seq stepEmitHalo stepEmitRecv)

/-- Of the loop-state registers, `innerBody` keeps exactly those other than `sCur`, `curRec`,
`idxCur` and `arenaPtr`. -/
theorem innerBody_preserves_iff {i : Fin 48} (hi : i.val < 10) :
    innerBody.Preserves i ↔ i ≠ sCur ∧ i ≠ curRec ∧ i ≠ idxCur ∧ i ≠ arenaPtr := by
  unfold innerBody
  exact ⟨fun h => (stepEmitRecv_preserves_iff hi).mp h.2.2, fun h =>
    ⟨stepEmitPre_preserves hi h.2.2.2, (stepEmitHalo_preserves_iff hi).mpr h.2.2.2,
      (stepEmitRecv_preserves_iff hi).mpr h⟩⟩

/-- Step budget of one job: `WriteLocalJobLane.ticks pref r dSub1 prefLen wps` for the lane data,
then a base blob of `baseTagLen` bits, lane data of `laneLen` bits, `haloLen` halo words and
received blocks with `qDir`-bit headers and payload widths `recvWidths`. Of the constant,
`142 = 125 + 17`: the 125 steps of the phases' own code and the constant terms `4`, `6`, `4` and
`3` of `ArrayCopy.exactProgram`, `CopyDelimitedBits.code`, `GatherHalo.code` and
`GatherRecv.code`. -/
@[expose] def jobTicks (pref r dSub1 prefLen qDir baseTagLen laneLen haloLen : ℕ)
    (wps : List (Option FreeWindowParams)) (recvWidths : List ℕ) : ℕ :=
  WriteLocalJobLane.ticks pref r dSub1 prefLen wps + 7 * baseTagLen + 9 * laneLen +
    16 * haloLen + (recvWidths.map fun len => 7 * qDir + 7 * len + 36).sum + 142

/-- Arena words of a job: its segments `pre`, `adm` and `recv`. -/
def jobArena (seg : Segments) : ℕ :=
  seg.pre.length + seg.adm.length + seg.recv.length

/-- A job has at most as many arena words as bits. -/
theorem jobArena_le_bits_length (seg : Segments) : jobArena seg ≤ seg.bits.length := by
  have hAdm : seg.adm.length ≤ (numbersBits seg.adm).length := by
    rw [length_numbersBits]
    induction seg.adm with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hRecv : (WordEmitter.stream true seg.recv).length = 2 * seg.recv.length := by
    simp only [WordEmitter.stream, ↓reduceIte, List.length_flatMap, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  simp only [jobArena, Segments.bits, List.length_append, hRecv, List.length_cons,
    List.length_nil]
  omega

/-- The segments of job `(b, s)`: the base `baseObj`, the lane `s` with windows `wps`, the
claims, the halo words that the rows `haloEntries` select for `s` in `mem`, and the received
blocks that the rows `recvEntries` select for `s`. -/
@[expose] def jobSeg (gcfg : GatherCfg) (baseObj : LocalJobBase)
    (haloEntries : List (ℕ × ℕ × ℕ)) (recvEntries : List (ℕ × ℕ))
    (wps : List (Option FreeWindowParams)) (claims : List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem : ℕ → ℕ) (s : BitString gcfg.rVal) : Segments :=
  let sNum := (BitString.equivFin gcfg.rVal s).val
  let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩
  let haloWords := haloEntries.map fun e => mem (GatherHalo.address gcfg.cBBase sNum e)
  let recvBits := recvEntries.flatMap fun e =>
    dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
  localJobSegments ⟨baseObj, lane⟩ claims haloWords recvBits

/-! ### Bounded records -/

/-- A stored record at `cell` whose cells lie in `[recsBase, recBound)`, whose `claims`, `mid`
and `post` lie below `out0`, and whose `pre`, `adm` and `recv` lie in
`[arenaBase, arenaBound)`. -/
structure StoredBounded (w out0 recsBase recBound arenaBase arenaBound stride cell : ℕ)
    (mem : ℕ → ℕ) (s : Segments) : Prop where
  /-- The record names the segments. -/
  stored : Stored w mem stride cell s
  /-- The record starts at or after `recsBase`. -/
  recLo : recsBase ≤ cell
  /-- The record ends by `recBound`. -/
  recHi : cell + 12 ≤ recBound
  /-- `pre` starts in the arena. -/
  preLo : arenaBase ≤ mem cell
  /-- `pre` ends in the arena. -/
  preHi : mem cell + s.pre.length ≤ arenaBound
  /-- Every claim word lies below `out0`. -/
  claimsHi : ∀ i : Fin s.claims.length, mem (cell + 2) + i.val * stride < out0
  /-- `mid` ends by `out0`. -/
  midHi : mem (cell + 4) + s.mid.length ≤ out0
  /-- `adm` starts in the arena. -/
  admLo : arenaBase ≤ mem (cell + 6)
  /-- `adm` ends in the arena. -/
  admHi : mem (cell + 6) + s.adm.length ≤ arenaBound
  /-- `post` ends by `out0`. -/
  postHi : mem (cell + 8) + s.post.length ≤ out0
  /-- `recv` starts in the arena. -/
  recvLo : arenaBase ≤ mem (cell + 10)
  /-- `recv` ends in the arena. -/
  recvHi : mem (cell + 10) + s.recv.length ≤ arenaBound

/-- A bounded record stays bounded, with larger bounds, in memory that agrees below `out0`, on
its twelve cells and on `[arenaBase, arenaBound)`. -/
theorem StoredBounded.mono {w out0 recsBase recBound recBound' arenaBase arenaBound arenaBound'
    stride cell : ℕ} {mem₁ mem₂ : ℕ → ℕ} {s : Segments}
    (h : StoredBounded w out0 recsBase recBound arenaBase arenaBound stride cell mem₁ s)
    (hRecLe : recBound ≤ recBound') (hArLe : arenaBound ≤ arenaBound')
    (hOut : ∀ a, a < out0 → mem₂ a = mem₁ a)
    (hRec : ∀ a, cell ≤ a → a < cell + 12 → mem₂ a = mem₁ a)
    (hAr : ∀ a, arenaBase ≤ a → a < arenaBound → mem₂ a = mem₁ a) :
    StoredBounded w out0 recsBase recBound' arenaBase arenaBound' stride cell mem₂ s := by
  have inArena {start len : ℕ} (hl : arenaBase ≤ start) (hr : start + len ≤ arenaBound)
      (a : ℕ) (ha : start ≤ a) (hb : a < start + len) : mem₂ a = mem₁ a :=
    hAr a (hl.trans ha) (hb.trans_le hr)
  have bitsAt {slot : ℕ} {bs : List Bool} (hs : slot + 1 < 12)
      (hAt : BitsAt w mem₁ (cell + slot) bs)
      (hEq : ∀ a, mem₁ (cell + slot) ≤ a → a < mem₁ (cell + slot) + bs.length → mem₂ a = mem₁ a) :
      BitsAt w mem₂ (cell + slot) bs := by
    simp (disch := omega) only [BitsAt, hRec]
    exact ⟨hAt.1, hAt.2.1, fun i =>
      (hEq _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)).trans (hAt.2.2 i)⟩
  have hCell {k : ℕ} (hk : k < 12) : mem₂ (cell + k) = mem₁ (cell + k) :=
    hRec _ (by omega) (by omega)
  refine ⟨⟨bitsAt (slot := 0) (by decide) h.stored.pre (inArena h.preLo h.preHi), ?_,
      bitsAt (slot := 4) (by decide) h.stored.mid (fun _ _ ha => hOut _ (ha.trans_le h.midHi)), ?_,
      bitsAt (slot := 8) (by decide) h.stored.post (fun _ _ ha => hOut _ (ha.trans_le h.postHi)),
      bitsAt (slot := 10) (by decide) h.stored.recv (inArena h.recvLo h.recvHi)⟩,
    h.recLo, h.recHi.trans hRecLe,
    by simpa only [Nat.add_zero] using hCell (k := 0) (by decide) ▸ h.preLo,
    by simpa only [Nat.add_zero] using (hCell (k := 0) (by decide) ▸ h.preHi).trans hArLe,
    hCell (k := 2) (by decide) ▸ h.claimsHi, hCell (k := 4) (by decide) ▸ h.midHi,
    hCell (k := 6) (by decide) ▸ h.admLo, (hCell (k := 6) (by decide) ▸ h.admHi).trans hArLe,
    hCell (k := 8) (by decide) ▸ h.postHi, hCell (k := 10) (by decide) ▸ h.recvLo,
    (hCell (k := 10) (by decide) ▸ h.recvHi).trans hArLe⟩
  · simp (disch := omega) only [WordsAt, hRec]
    exact ⟨h.stored.claims.1, h.stored.claims.2.1,
      fun i => (hOut _ (h.claimsHi i)).trans (h.stored.claims.2.2.1 i), h.stored.claims.2.2.2⟩
  · simp (disch := omega) only [WordsAt, hRec]
    exact ⟨h.stored.adm.1, h.stored.adm.2.1,
      fun i => (inArena h.admLo h.admHi _ (Nat.le_add_right ..) (by simp)).trans
        (h.stored.adm.2.2.1 i), h.stored.adm.2.2.2⟩

/-! ### What a job reads -/

/-- What the gather program reads for the jobs of a layout in memory `mem`, beyond `GatherSpec`:
the bits `[true, false]` of `mid` and `[true, false, false]` of `post`; the claims `claims b s` of
job `(b, s)`, one word every `outB * twoPowR` cells from `cABase` plus the job's index; for every
base `b`, its rows `haloEntries b` and `recvEntries b` at the addresses of its entry, and the
words they select; and for every received block at index `a`, its directory bits `dirBits a` and
payload bits `payBits a`, with the width `wFn a` and offset `stFn a` of the payload in the width
and start arrays. All of these lie below `outFrame`. The claims, the words that the halo rows
select and the masks of the halo rows fit a word. -/
structure GatherJobSpec (w hdr0 baseTbl0 : ℕ) (gcfg : GatherCfg) (wcfg : WindowConfig)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (seeds : Fin gcfg.outB → List (ℕ × ℕ))
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (wFn stFn : ℕ → ℕ)
    (mem : ℕ → ℕ) : Prop
    extends GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds wps mem where
  /-- The bits of `mid`, one `0`/`1` word per bit. -/
  midMem : Block.HoldsList gcfg.midPtr ([true, false].map Bool.toNat) mem
  /-- The bits of `post`, one `0`/`1` word per bit. -/
  postMem : Block.HoldsList gcfg.postPtr ([true, false, false].map Bool.toNat) mem
  /-- The bits of `mid` lie below the range frame. -/
  belowMid : gcfg.midPtr + 2 ≤ gcfg.outFrame
  /-- The bits of `post` lie below the range frame. -/
  belowPost : gcfg.postPtr + 3 ≤ gcfg.outFrame
  /-- The claims of every job span `claimsSpan` cells. -/
  claimsSpan : ∀ b s, (claims b s).length * (gcfg.outB * gcfg.twoPowR) = gcfg.claimsSpan
  /-- Claim `i` of job `(b, s)` is at the job's index plus `cABase + i * (outB * twoPowR)`. -/
  claimsMem : ∀ b s (i : Fin (claims b s).length),
    mem (gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      i.val * (gcfg.outB * gcfg.twoPowR)) = (claims b s)[i.val]
  /-- Every claim fits a word. -/
  claimsFit : ∀ b s (i : Fin (claims b s).length), Fits w (claims b s)[i.val]
  /-- The claim words lie below the range frame. -/
  belowClaims : ∀ b s (i : Fin (claims b s).length),
    gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      i.val * (gcfg.outB * gcfg.twoPowR) < gcfg.outFrame
  /-- The entry of base `b` holds the number of its halo rows. -/
  haloLen : ∀ b, (haloEntries b).length = (baseEntries b).haloLen
  /-- The halo rows of base `b`, three words per row. -/
  haloMem : ∀ b, Block.HoldsList (baseEntries b).haloTblPtr (Block.tripleWords (haloEntries b)) mem
  /-- The halo rows lie below the range frame. -/
  belowHalo : ∀ b, (baseEntries b).haloTblPtr + 3 * (haloEntries b).length ≤ gcfg.outFrame
  /-- The words that the halo rows select lie below the range frame. -/
  belowCB : ∀ b s, ∀ e ∈ haloEntries b,
    GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val e < gcfg.outFrame
  /-- Every word that a halo row selects fits a word. -/
  haloValFit : ∀ b s, ∀ e ∈ haloEntries b,
    Fits w (mem (GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val e))
  /-- The mask of every halo row fits a word. -/
  haloMaskFit : ∀ b offset mask stride, (offset, mask, stride) ∈ haloEntries b → Fits w mask
  /-- Every base has `recvCount` received blocks. -/
  recvLen : ∀ b, (recvEntries b).length = gcfg.recvCount
  /-- The rows of the received blocks of base `b`, two words per row. -/
  recvMem : ∀ b, Block.HoldsList (baseEntries b).recvTblPtr (Block.pairWords (recvEntries b)) mem
  /-- The rows of the received blocks lie below the range frame. -/
  belowRecv : ∀ b, (baseEntries b).recvTblPtr + 2 * (recvEntries b).length ≤ gcfg.outFrame
  /-- The directory bits of a received block have `qDir` bits. -/
  dirLen : ∀ b s, ∀ e ∈ recvEntries b,
    (dirBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).length = gcfg.qDir
  /-- The payload bits of a received block have its width. -/
  payLen : ∀ b s, ∀ e ∈ recvEntries b,
    (payBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).length =
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  /-- The directory bits of block `a` are at `dirBase + a * qDir`, one `0`/`1` word per bit. -/
  dirMem : ∀ b s, ∀ e ∈ recvEntries b,
    Block.HoldsList
      (gcfg.dirBase + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) * gcfg.qDir)
      ((dirBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).map Bool.toNat) mem
  /-- The payload bits of block `a` are at `payBase + stFn a`, one `0`/`1` word per bit. -/
  payMem : ∀ b s, ∀ e ∈ recvEntries b,
    Block.HoldsList (gcfg.payBase + stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)))
      ((payBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).map Bool.toNat) mem
  /-- The width array holds the width of every received block. -/
  wMem : ∀ b s, ∀ e ∈ recvEntries b,
    mem (gcfg.widthArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))) =
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  /-- The start array holds the payload offset of every received block. -/
  stMem : ∀ b s, ∀ e ∈ recvEntries b,
    mem (gcfg.startArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))) =
      stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  /-- The directory bits lie below the range frame. -/
  belowDir : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.dirBase + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) * gcfg.qDir +
      gcfg.qDir ≤ gcfg.outFrame
  /-- The payload bits lie below the range frame. -/
  belowPay : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.payBase + stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) +
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) ≤ gcfg.outFrame
  /-- The width and start array cells lie below the range frame. -/
  belowArr : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.widthArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) < gcfg.outFrame ∧
    gcfg.startArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) < gcfg.outFrame

/-! ### The halo and receive phases on `GatherJobSpec` -/

/-- A block reads back as the words it holds. -/
private theorem readMemSlice_of_holdsList {mem : ℕ → ℕ} {base len : ℕ} {xs : List ℕ}
    (h : Block.HoldsList base xs mem) (hl : xs.length = len) : readMemSlice mem base len = xs := by
  subst hl
  exact List.ext_getElem (length_readMemSlice ..) fun i _ hi =>
    (getElem_readMemSlice ..).trans (h.get i hi)

/-- The gathered bits: `q` directory bits and the payload width per row, and seven steps per
bit plus thirty-six per row as a sum over the payload widths. -/
private theorem recv_length_ticks (q : ℕ) {α : Type*} (l : List α) (f : α → List Bool)
    (wd : α → ℕ) (h : ∀ e ∈ l, (f e).length = q + wd e) :
    (l.flatMap f).length = l.length * q + (l.map wd).sum ∧
      7 * (l.flatMap f).length + 36 * l.length =
        ((l.map wd).map fun len => 7 * q + 7 * len + 36).sum := by
  have hLen : (l.flatMap f).length = l.length * q + (l.map wd).sum := by
    rw [List.length_flatMap, List.map_congr_left h, List.sum_map_add, List.map_const',
      List.sum_replicate, smul_eq_mul]
  refine ⟨hLen, ?_⟩
  rw [hLen]
  simp only [List.map_map, Function.comp_def, List.sum_map_add, List.map_const',
    List.sum_replicate, smul_eq_mul, List.sum_map_mul_left]
  ring

/-- The received bits of lane `s`. -/
private abbrev jobRecvBits (gcfg : GatherCfg) (recv : List (ℕ × ℕ))
    (dirBits payBits : ℕ → List Bool) (s : BitString gcfg.rVal) : List Bool :=
  recv.flatMap fun e =>
    let a := e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)
    dirBits a ++ payBits a

variable {w hdr0 baseTbl0 : ℕ} {gcfg : GatherCfg} {wcfg : WindowConfig}
  {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
  {baseEntries : Fin gcfg.outB → BaseEntry} {baseObjs : Fin gcfg.outB → LocalJobBase}
  {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
  {haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ)} {recvEntries : Fin gcfg.outB → List (ℕ × ℕ)}
  {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)}
  {claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ}
  {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ} {mem0 : ℕ → ℕ}

section Spec

variable (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries
  baseObjs seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)

include spec

/-- The blocks that `GatherRecv.code` reads for lane `s` of base `b` are the received bits. -/
private theorem recvBlocks_eq {mem : ℕ → ℕ} (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) :
    ((recvEntries b).flatMap fun e =>
      readMemSlice mem
          (gcfg.dirBase + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) * gcfg.qDir)
          gcfg.qDir ++
        readMemSlice mem
          (gcfg.payBase +
            mem (gcfg.startArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))))
          (mem (gcfg.widthArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))))) =
      (jobRecvBits gcfg (recvEntries b) dirBits payBits s).map Bool.toNat := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  have hD := spec.dirLen b s e he
  have hP := spec.payLen b s e he
  rw [(hBel _ (spec.belowArr b s e he).1).trans (spec.wMem b s e he),
    (hBel _ (spec.belowArr b s e he).2).trans (spec.stMem b s e he), List.map_append]
  congr 1
  · refine readMemSlice_of_holdsList ((spec.dirMem b s e he).frame fun a _ ha => hBel a ?_)
      (by rw [List.length_map, hD])
    rw [List.length_map, hD] at ha
    exact ha.trans_le (spec.belowDir b s e he)
  · refine readMemSlice_of_holdsList ((spec.payMem b s e he).frame fun a _ ha => hBel a ?_)
      (by rw [List.length_map, hP])
    rw [List.length_map, hP] at ha
    exact ha.trans_le (spec.belowPay b s e he)

/-- The halo phase on `GatherJobSpec`: it copies the halo words that the rows of base `b` select
for lane `s` to `arCur`, and names them in record cells `6` and `7`. -/
private theorem emitHalo_of_spec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + (haloEntries b).length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let cell := gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + sNum)
    let words := (haloEntries b).map fun e => mem0 (GatherHalo.address gcfg.cBBase sNum e)
    ∃ y, ExecWithin w stepEmitHalo z y (16 * (haloEntries b).length + 21) ∧
      y.regs arenaPtr = arCur + (haloEntries b).length ∧
      y.mem (cell + 6) = arCur ∧ y.mem (cell + 7) = arCur + (haloEntries b).length ∧
      Block.HoldsList arCur words y.mem ∧
      ∀ a, a ≠ cell + 6 → a ≠ cell + 7 → (a < arCur ∨ arCur + (haloEntries b).length ≤ a) →
        y.mem a = z.mem a := by
  intro sNum cell words
  have hRecAr := (spec.record_bounds b s).2
  have hOutLe : gcfg.outFrame ≤ arCur := (spec.outFrame_le_recsBase b).trans (by omega)
  have hFitOut : Fits w gcfg.outFrame := hFitAr.of_le (by omega)
  have hFitHdr := hFitOut.of_le spec.belowHdr
  have hFitEnt := hFitOut.of_le (spec.entry_end_le b)
  have hTbl := spec.belowHalo b
  have hFitS : Fits w sNum := hFitAr.of_le (by omega)
  obtain ⟨y, hy, ha, h6, h7, out, frame⟩ := stepEmitHalo_exec (entries := haloEntries b) z
    hH hB hCR hA hO hS (spec.mem_hdr hBel 1 gcfg.cBBase)
    (spec.mem_entry hBel b 4 (baseEntries b).haloTblPtr)
    ((spec.mem_entry hBel b 5 (baseEntries b).haloLen).trans (spec.haloLen b).symm)
    ((spec.haloMem b).frame fun a _ ha => hBel a (by
      rw [Block.tripleWords_length] at ha; omega))
    (fun ⟨offset, mask, stride⟩ he => Nat.xor_lt_two_pow (spec.haloMaskFit b offset mask stride he)
      hFitS)
    (fun e he => hFitOut.of_le (spec.belowCB b s e he).le)
    (.inl (hTbl.trans hOutLe))
    (fun i => .inl ((spec.belowCB b s _ (List.getElem_mem i.isLt)).trans_le hOutLe))
    (.inl (by omega)) (hFitHdr.of_le (by omega)) (hFitEnt.of_le (by omega))
    (hFitAr.of_le (by omega)) (hFitOut.of_le hTbl) hFitAr
  refine ⟨y, hy, ha, h6, h7, ?_, frame⟩
  have hw : ((haloEntries b).map fun e => z.mem (GatherHalo.address gcfg.cBBase sNum e)) =
      words :=
    List.map_congr_left fun e he => hBel _ (spec.belowCB b s e he)
  exact hw ▸ out

/-- The receive phase on `GatherJobSpec`: it copies the received bits of lane `s` to `arCur`,
names them in record cells `10` and `11`, and moves the loop registers to the next job. -/
private theorem emitRecv_of_spec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + (jobRecvBits gcfg (recvEntries b) dirBits payBits s).length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let idx := b.val * gcfg.twoPowR + sNum
    let cell := gcfg.recsBase + 12 * idx
    let outBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
    let ws := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w stepEmitRecv z y
        ((ws.map fun len => 7 * gcfg.qDir + 7 * len + 36).sum + 37) ∧
      y.regs sCur = sNum + 1 ∧ y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧
      y.regs idxCur = idx + 1 ∧ y.regs arenaPtr = arCur + outBits.length ∧
      y.mem (cell + 10) = arCur ∧ y.mem (cell + 11) = arCur + outBits.length ∧
      Block.HoldsList arCur (outBits.map Bool.toNat) y.mem ∧
      ∀ a, a ≠ cell + 10 → a ≠ cell + 11 → (a < arCur ∨ arCur + outBits.length ≤ a) →
        y.mem a = z.mem a := by
  intro sNum idx cell outBits ws
  have hRecAr := (spec.record_bounds b s).2
  have hOutLe : gcfg.outFrame ≤ arCur := (spec.outFrame_le_recsBase b).trans (by omega)
  have hFitOut : Fits w gcfg.outFrame := hFitAr.of_le (by omega)
  have hFitHdr := hFitOut.of_le spec.belowHdr
  have hFitEnt := hFitOut.of_le (spec.entry_end_le b)
  obtain ⟨hLen, hTicks⟩ : outBits.length = (recvEntries b).length * gcfg.qDir + ws.sum ∧
      7 * outBits.length + 36 * (recvEntries b).length =
        (ws.map fun len => 7 * gcfg.qDir + 7 * len + 36).sum :=
    recv_length_ticks gcfg.qDir (recvEntries b) _ _ fun e he => by
      simp [spec.dirLen b s e he, spec.payLen b s e he, sNum]
  have hWs : ((recvEntries b).map fun e => z.mem (gcfg.widthArr + (e.1 + (e.2 ^^^ sNum)))) =
      ws :=
    List.map_congr_left fun e he =>
      (hBel _ (spec.belowArr b s e he).1).trans (spec.wMem b s e he)
  have hPayB (e) (he : e ∈ recvEntries b) :
      gcfg.payBase + z.mem (gcfg.startArr + (e.1 + (e.2 ^^^ sNum))) +
        z.mem (gcfg.widthArr + (e.1 + (e.2 ^^^ sNum))) ≤ arCur := by
    rw [(hBel _ (spec.belowArr b s e he).1).trans (spec.wMem b s e he),
      (hBel _ (spec.belowArr b s e he).2).trans (spec.stMem b s e he)]
    exact (spec.belowPay b s e he).trans hOutLe
  obtain ⟨y, hy, hs, hcr, hi, ha, h10, h11, bits, frame⟩ := stepEmitRecv_exec
    (entries := recvEntries b) z hH hB hCR hI hA hO hS
    (spec.mem_entry hBel b 6 (baseEntries b).recvTblPtr) (spec.mem_hdr hBel 2 gcfg.dirBase)
    (spec.mem_hdr hBel 3 gcfg.payBase) (spec.mem_hdr hBel 4 gcfg.widthArr)
    (spec.mem_hdr hBel 5 gcfg.startArr) (spec.mem_hdr hBel 20 gcfg.qDir)
    ((spec.mem_hdr hBel 21 gcfg.recvCount).trans (spec.recvLen b).symm)
    ((spec.recvMem b).frame fun a _ ha => hBel a (by
      rw [Block.pairWords_length] at ha; have := spec.belowRecv b; omega))
    ((spec.belowRecv b).trans hOutLe) (fun e he => (spec.belowDir b s e he).trans hOutLe)
    (fun e he => ⟨(spec.belowArr b s e he).1.trans_le hOutLe,
      (spec.belowArr b s e he).2.trans_le hOutLe⟩)
    hPayB (by rw [hWs, Nat.add_assoc, ← hLen]; exact hFitAr) (hFitHdr.of_le (by omega))
    (hFitEnt.of_le (by omega)) (hFitAr.of_le (by omega)) (hFitAr.of_le (by omega))
    (hFitAr.of_le (by omega)) (recvBlocks_eq spec hBel b s).symm (.inl (by omega))
  rw [List.length_map] at hy ha h11 frame
  exact ⟨y, by rw [← hTicks]; exact hy, hs, hcr, hi, ha, h10, h11, bits, frame⟩

/-- The record of job `(b, s)` names its segments, from the cells and the arena words that the
three phases leave. -/
private theorem mkStoredBounded {arCur : ℕ} {mem : ℕ → ℕ}
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (hFitEnd : Fits w (arCur + jobArena (jobSeg gcfg (baseObjs b) (haloEntries b)
      (recvEntries b) (wps b s) (claims b s) dirBits payBits mem0 s)))
    (hy : let idx := b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val
      let cell := gcfg.recsBase + 12 * idx
      let preBits := delimit (eLocalJobStatic
        ⟨baseObjs b, ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩⟩)
      let recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
      let haloEnd := arCur + preBits.length + (haloEntries b).length
      mem cell = arCur ∧ mem (cell + 1) = arCur + preBits.length ∧
      mem (cell + 2) = gcfg.cABase + idx ∧ mem (cell + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      mem (cell + 4) = gcfg.midPtr ∧ mem (cell + 5) = gcfg.midPtr + 2 ∧
      mem (cell + 6) = arCur + preBits.length ∧ mem (cell + 7) = haloEnd ∧
      mem (cell + 8) = gcfg.postPtr ∧ mem (cell + 9) = gcfg.postPtr + 3 ∧
      mem (cell + 10) = haloEnd ∧ mem (cell + 11) = haloEnd + recvBits.length ∧
      Block.HoldsList arCur (preBits.map Bool.toNat) mem ∧
      Block.HoldsList (arCur + preBits.length) ((haloEntries b).map fun e =>
        mem0 (GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val e)) mem ∧
      Block.HoldsList haloEnd (recvBits.map Bool.toNat) mem) :
    let idx := b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val
    let seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s) (claims b s)
      dirBits payBits mem0 s
    StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1)) gcfg.arenaBase
      (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR) (gcfg.recsBase + 12 * idx) mem seg := by
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hPre, hAdm, hRecv⟩ := hy
  intro idx seg
  set cell := gcfg.recsBase + 12 * idx
  set preBits := delimit (eLocalJobStatic
    ⟨baseObjs b, ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩⟩)
  set recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
  have hPreLen : seg.pre.length = preBits.length := rfl
  have hAdmLen : seg.adm.length = (haloEntries b).length := List.length_map ..
  have hRecvLen : seg.recv.length = recvBits.length := rfl
  have hArLen : jobArena seg = preBits.length + (haloEntries b).length + recvBits.length := by
    simp only [jobArena, hPreLen, hAdmLen, hRecvLen]
  change Fits w (arCur + jobArena seg) at hFitEnd
  have bitsAt {slot start : ℕ} {bs : List Bool} (h0 : mem (cell + slot) = start)
      (h1 : mem (cell + slot + 1) = start + bs.length) (hFit : Fits w (start + bs.length))
      (hb : Block.HoldsList start (bs.map Bool.toNat) mem) : BitsAt w mem (cell + slot) bs :=
    ⟨by rw [h1, h0], h0 ▸ hFit, fun i => h0 ▸ (hb.get i.val (by simp)).trans (by simp)⟩
  have hMid : Block.HoldsList gcfg.midPtr ([true, false].map Bool.toNat) mem :=
    spec.midMem.frame fun a _ ha => hBel a (by have := spec.belowMid; simp at ha; omega)
  have hPost : Block.HoldsList gcfg.postPtr ([true, false, false].map Bool.toNat) mem :=
    spec.postMem.frame fun a _ ha => hBel a (by have := spec.belowPost; simp at ha; omega)
  refine ⟨⟨bitsAt (slot := 0) hy0 hy1 (hFitEnd.of_le (by omega)) hPre, ?_,
      bitsAt (slot := 4) hy4 hy5 spec.fitMid hMid, ?_,
      bitsAt (slot := 8) hy8 hy9 spec.fitPost hPost,
      bitsAt (slot := 10) hy10 hy11 (hFitEnd.of_le (by omega)) hRecv⟩,
    by omega, by omega, hy0 ▸ hArGe, by omega, fun i => hy2 ▸ spec.belowClaims b s i,
    hy4 ▸ spec.belowMid, by omega, by omega, hy8 ▸ spec.belowPost, by omega, by omega⟩
  · refine ⟨?_, ?_, fun i => hy2 ▸ (hBel _ (spec.belowClaims b s i)).trans (spec.claimsMem b s i),
      spec.claimsFit b s⟩
    · rw [hy3, hy2, ← spec.claimsSpan b s]
      rfl
    · rw [hy2]
      change Fits w (_ + (claims b s).length * _)
      rw [spec.claimsSpan b s]
      exact spec.fitClaimsEnd b s
  · refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
    · rw [hy7, hy6, hAdmLen, Nat.mul_one]
    · rw [hy6, hAdmLen, Nat.mul_one]
      exact hFitEnd.of_le (by omega)
    · rw [hy6, Nat.mul_one]
      exact hAdm.get i.val (by simpa using hAdmLen ▸ i.isLt)
    · simpa only [seg, jobSeg, localJobSegments, List.getElem_map] using
        spec.haloValFit b s _ (List.getElem_mem (hAdmLen ▸ i.isLt))

end Spec

/-- From memory that agrees below the range frame with memory `mem0` as `GatherJobSpec`
describes it, with `hdrBase` at the header, `basePtr` at the entry of base `b`, `sCur` at lane
`s`, `curRec` at the record `cell` and `idxCur` at the index `idx` of job `(b, s)`, `one` holding
`1`, and an arena cursor `arCur` in the arena such that the end of the job's arena words fits a
word, `innerBody` runs within `jobTicks …` steps. It stores the record of the job at `cell` with
the bounds of `StoredBounded`: its segments `jobSeg … mem0 s` lie in the arena and end by
`arCur + jobArena seg`, which it leaves in `arenaPtr`. It moves `sCur`, `curRec` and `idxCur` to
the next job and changes only memory cells in `[outFrame, laneBuf + (eLocalJobLane lane).length)`
(the range frame, the window buffer and the lane data), in the record and in
`[arCur, arCur + jobArena seg)`. -/
theorem innerBody_exec
    (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) {arCur : ℕ} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1) (hArGe : gcfg.arenaBase ≤ arCur)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFit : Fits w (arCur + jobArena (jobSeg gcfg (baseObjs b) (haloEntries b)
      (recvEntries b) (wps b s) (claims b s) dirBits payBits mem0 s))) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let idx := b.val * gcfg.twoPowR + sNum
    let cell := gcfg.recsBase + 12 * idx
    let seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
      (claims b s) dirBits payBits mem0 s
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let recvWs := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w innerBody z y
        (jobTicks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length gcfg.qDir
          (baseEntries b).baseTagLen (eLocalJobLane lane).length (haloEntries b).length
          (wps b s) recvWs) ∧
      y.regs sCur = sNum + 1 ∧ y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧
      y.regs idxCur = idx + 1 ∧ y.regs arenaPtr = arCur + jobArena seg ∧
      StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1))
        gcfg.arenaBase (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR) cell y.mem seg ∧
      ∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
        a < cell ∨ cell + 12 ≤ a → a < arCur ∨ arCur + jobArena seg ≤ a → y.mem a = z.mem a := by
  dsimp only
  set cell := gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
  set preBits := delimit (eLocalJobStatic
    ⟨baseObjs b, ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩⟩)
  set recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
  set seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
    (claims b s) dirBits payBits mem0 s
  have hArLen : jobArena seg = preBits.length + (haloEntries b).length + recvBits.length := by
    simp only [jobArena, seg, jobSeg, localJobSegments, List.length_map, preBits, recvBits]
  have hRecAr : cell + 12 ≤ gcfg.arenaBase := (spec.record_bounds b s).2
  have hOutRec := spec.outFrame_le_recsBase b
  have hFitRecv : Fits w (arCur + preBits.length + (haloEntries b).length + recvBits.length) := by
    simpa only [hArLen, ← Nat.add_assoc] using hFit
  have hFitPre : Fits w (arCur + preBits.length) := hFitRecv.of_le (by omega)
  have hPreLen : preBits.length = (delimit (eLocalJobStatic ⟨baseObjs b, _⟩)).length := rfl
  have hRecvLen : recvBits.length = (jobRecvBits gcfg _ dirBits payBits s).length := rfl
  have keepReg (i : Fin 48) (hi : i.val < 10 := by decide) (hne : i ≠ arenaPtr := by decide) :
      stepEmitPre.Preserves i ∧ stepEmitHalo.Preserves i :=
    ⟨stepEmitPre_preserves hi hne, (stepEmitHalo_preserves_iff hi).mpr hne⟩
  obtain ⟨_, _⟩ := keepReg hdrBase
  obtain ⟨_, _⟩ := keepReg basePtr
  obtain ⟨_, _⟩ := keepReg sCur
  obtain ⟨_, _⟩ := keepReg curRec
  obtain ⟨_, _⟩ := keepReg idxCur
  obtain ⟨_, _⟩ := keepReg one
  apply WP.exists_execWithin
  unfold innerBody
  wram_call (stepEmitPre_exec (arCur := arCur) spec.toGatherSpec b s ..) framed
    [hH, hB, hS, hCR, hI, hA, hO, hArGe, hBel, hFitPre]
    with v3 m3 ⟨ha3, hPre, hm3_0, hm3_1, hm3_2, hm3_3, hm3_4, hm3_5, hm3_8, hm3_9, hFr3⟩
  have hBel3 (a) (ha : a < gcfg.outFrame) : m3 a = mem0 a :=
    (hFr3 a (.inl ha) (.inl (by omega)) (.inl (by omega))).trans (hBel a ha)
  wram_call (emitHalo_of_spec (arCur := arCur + preBits.length) spec b s ..) framed
    [preBits, hH, hB, hCR, ha3, hO, hS, hBel3, hFitRecv.of_le (Nat.le_add_right _ _)]
    with v4 m4 ⟨ha4, hm4_6, hm4_7, hAdm, hFr4⟩
  have hBel4 (a) (ha : a < gcfg.outFrame) : m4 a = mem0 a :=
    (hFr4 a (by omega) (by omega) (.inl (by omega))).trans (hBel3 a ha)
  wram_call (emitRecv_of_spec (arCur := arCur + preBits.length + (haloEntries b).length) spec b s
      ..) framed [hH, hB, hCR, hI, ha4, hO, hS, hBel4, hFitRecv]
    with v5 m5 ⟨hs5, hcr5, hi5, ha5, hm5_10, hm5_11, hRecv, hFr5⟩
  have hFr (a : ℕ) (h67 : a ≠ cell + 6 ∧ a ≠ cell + 7 ∧ a ≠ cell + 10 ∧ a ≠ cell + 11)
      (ha : a < arCur + preBits.length ∨ arCur + jobArena seg ≤ a) : m5 a = m3 a :=
    (hFr5 a h67.2.2.1 h67.2.2.2 (by omega)).trans (hFr4 a h67.1 h67.2.1 (by omega))
  have keep (i : ℕ) (hi : i < 6 ∨ i = 8 ∨ i = 9) : m5 (cell + i) = m3 (cell + i) :=
    hFr _ (by omega) (.inl (by omega))
  refine ⟨by dsimp only [jobTicks]; omega, hs5, hcr5, hi5, by omega,
    mkStoredBounded spec b s hArGe
      (fun a ha => (hFr a (by omega) (.inl (by omega))).trans (hBel3 a ha)) hFit
      ⟨(keep 0 (by decide)).trans hm3_0, (keep 1 (by decide)).trans hm3_1,
       (keep 2 (by decide)).trans hm3_2, (keep 3 (by decide)).trans hm3_3,
       (keep 4 (by decide)).trans hm3_4, (keep 5 (by decide)).trans hm3_5,
       (hFr5 _ (by omega) (by omega) (.inl (by omega))).trans hm4_6,
       (hFr5 _ (by omega) (by omega) (.inl (by omega))).trans hm4_7,
       (keep 8 (by decide)).trans hm3_8, (keep 9 (by decide)).trans hm3_9, hm5_10, hm5_11,
       hPre.frame fun a _ h2 => hFr a (by omega) (.inl (by simpa only [List.length_map] using h2)),
       hAdm.frame fun a _ h2 => hFr5 a (by omega) (by omega)
         (.inl (by simpa only [List.length_map] using h2)), hRecv⟩,
    fun a ha hc har => ?_⟩
  rw [hFr a (by omega) (by omega), hFr3 a ha (by omega) (by omega)]

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
