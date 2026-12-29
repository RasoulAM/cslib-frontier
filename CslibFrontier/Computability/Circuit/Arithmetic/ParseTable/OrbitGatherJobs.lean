/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherProgram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJob
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHalfArcXor
import CslibFrontier.Computability.WordRAM.ListSlice
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Gathering the jobs of a layout from the static region

`packStaticRegion` stores the header of the gather program `LocalDirectoryGather.code` and, for
every layout of the diagonal verifier, the base entries and the seed, halo and receive tables of
its output bases. The rest of what a job reads lies in the guard region of the memory map: the
claims in column A, the halo bits among the guard bits, and the directory bits, payload bits,
widths and starts of the received arcs, which a directory record `dir` describes.

This file runs `LocalDirectoryGather.code` on one layout of the packed region. The jobs are taken
in position order: job `i` belongs to the output base and lane that `finProdFinEquiv` and
`BitString.equivFin` number `i`, and its record is the `i`-th record. Its claims are the words of
column A at its position. It also identifies the segments that the gather stores for the job of a
lane orbit with those of `orbitLocalJob`.

## Main results

* `NativeLocalJob.LocalDirectoryGather.exec_packStaticRegion`:
  from memory that holds the packed region and the guard region of a directory record, the gather
  runs within `totalTicks` steps, stores the record of job `i` at `recsBase + 12 * i` and changes
  no memory below tier 3.
* `NativeLocalJob.LocalDirectoryGather.jobSeg_eq_localJobSegments_orbit`:
  fed the static halo and receive entries of a lane orbit, the guessed bits and the directory
  record, `jobSeg` gives the segments with the halo words `orbitHaloWords` and the received bits
  `recvList`, as in `orbitLocalJob`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace LocalDirectoryGather

/-! ### What a job reads from the guard region -/

/-- The directory bits of arc number `a` of `dir`; none past the last arc. -/
private def dirBitsOf {n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size) (a : ℕ) :
    List Bool :=
  if h : a < n * d * 2 ^ r then List.ofFn (dir.1 ((arcNumber n d r).symm ⟨a, h⟩)) else []

/-- The payload bits of arc number `a` of `dir`; none past the last arc. -/
private def payBitsOf {n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size) (a : ℕ) :
    List Bool :=
  if h : a < n * d * 2 ^ r then
    ((List.ofFn dir.2).drop ((DirectoryTape.layout (DirectoryTape.width dir)).slice
      ((arcNumber n d r).symm ⟨a, h⟩)).start).take
      (DirectoryTape.width dir ((arcNumber n d r).symm ⟨a, h⟩))
  else []

/-- The payload width of arc number `a` of `dir`; `0` past the last arc. -/
private def widthOf {n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size) (a : ℕ) : ℕ :=
  if h : a < n * d * 2 ^ r then DirectoryTape.width dir ((arcNumber n d r).symm ⟨a, h⟩) else 0

/-- The payload offset of arc number `a` of `dir`; `0` past the last arc. -/
private def startOf {n d r q size : ℕ} (dir : DirectoryTape.Rec n d r q size) (a : ℕ) : ℕ :=
  if h : a < n * d * 2 ^ r then
    ((DirectoryTape.layout (DirectoryTape.width dir)).slice
      ((arcNumber n d r).symm ⟨a, h⟩)).start
  else 0

/-- The claims of the job of base `b` and lane `s`: the `Kcard` words of column A at its
position, one row of `J` words apart. -/
private def claimsOf (inp : StaticRegionInput) (mem : ℕ → ℕ) (b : Fin inp.outB)
    (s : BitString inp.r) : List ℕ :=
  List.ofFn fun i : Fin inp.Kcard =>
    mem (inp.cABase + (b.val * 2 ^ inp.r + (BitString.equivFin inp.r s).val) +
      i.val * (inp.outB * 2 ^ inp.r))

/-- The position of base `b` and lane `s` is below `n * 2 ^ r`. -/
private theorem position_lt {n r : ℕ} (b : Fin n) (s : BitString r) :
    b.val * 2 ^ r + (BitString.equivFin r s).val < n * 2 ^ r :=
  Nat.mul_comm (2 ^ r) b.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt b.isLt (BitString.equivFin r s).isLt

/-- Position `i` is the position of the base and lane that it numbers. -/
private theorem position_val {n r : ℕ} (i : Fin (n * 2 ^ r)) :
    (finProdFinEquiv.symm i).1.val * 2 ^ r +
      (BitString.equivFin r ((BitString.equivFin r).symm (finProdFinEquiv.symm i).2)).val =
        i.val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  rw [finProdFinEquiv_apply_val] at h
  rw [Equiv.apply_symm_apply, Nat.mul_comm, Nat.add_comm]
  exact h

variable {w : ℕ} {inp : StaticRegionInput} {mem : ℕ → ℕ}
  {dir : DirectoryTape.Rec inp.outB inp.deg inp.r inp.qDir inp.Rc}

/-- An arc number below `E` reads the payload width and offset of its arc. -/
private theorem widthOf_startOf {a : ℕ} (ha : a < inp.E) :
    widthOf dir a =
        DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, ha⟩) ∧
      startOf dir a = ((DirectoryTape.layout (DirectoryTape.width dir)).slice
        ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, ha⟩)).start :=
  ⟨dite_eq_left ha, dite_eq_left ha⟩

/-- An arc number below `E` has `qDir` directory bits and as many payload bits as its width;
they, its width and its offset lie below tier 3. -/
private theorem arc_bounds
    (hExtent : (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc) {a : ℕ}
    (ha : a < inp.E) :
    (dirBitsOf dir a).length = inp.qDir ∧ (payBitsOf dir a).length = widthOf dir a ∧
      inp.dirBase + a * inp.qDir + inp.qDir ≤ inp.tier3Base ∧
      inp.payBase + startOf dir a + widthOf dir a ≤ inp.tier3Base ∧
      inp.widthBase + a < inp.tier3Base ∧ inp.startBase + a < inp.tier3Base := by
  have hEnd := ((DirectoryTape.layout (DirectoryTape.width dir)).slice
    ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, ha⟩)).endpoint.trans hExtent
  change _ + DirectoryTape.width dir _ ≤ _ at hEnd
  have ha' : a < inp.outB * inp.deg * 2 ^ inp.r := ha
  have hq := Nat.mul_le_mul_right inp.qDir (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at hq
  have hPW := inp.payBase_add_Rc
  have hW3 := inp.widthBase_le_tier3Base
  have hP : inp.payBase = inp.dirBase + inp.E * inp.qDir := rfl
  have hT : inp.tier3Base = inp.widthBase + inp.E + inp.E := rfl
  have hS : inp.startBase = inp.widthBase + inp.E := rfl
  obtain ⟨hw, hs⟩ := widthOf_startOf (dir := dir) ha
  rw [hw, hs, dirBitsOf, payBitsOf, dite_eq_left ha', dite_eq_left ha', List.length_ofFn,
    List.length_take, List.length_drop, List.length_ofFn]
  exact ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩

/-- The directory bits of an arc are at `dirBase + a * qDir`. -/
private theorem holds_dirBitsOf
    (hDir : ∀ a, Block.HoldsList
      (inp.dirBase + (arcNumber inp.outB inp.deg inp.r a).val * inp.qDir)
      ((List.ofFn (dir.1 a)).map Bool.toNat) mem) {a : ℕ} (ha : a < inp.E) :
    Block.HoldsList (inp.dirBase + a * inp.qDir) ((dirBitsOf dir a).map Bool.toNat) mem := by
  have ha' : a < inp.outB * inp.deg * 2 ^ inp.r := ha
  have h := hDir ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, ha⟩)
  rw [Equiv.apply_symm_apply] at h
  rwa [dirBitsOf, dite_eq_left ha']

/-- The payload bits of an arc are at `payBase` plus its offset. -/
private theorem holds_payBitsOf
    (hPay : Block.HoldsList inp.payBase ((List.ofFn dir.2).map Bool.toNat) mem) {a : ℕ}
    (ha : a < inp.E) :
    Block.HoldsList (inp.payBase + startOf dir a) ((payBitsOf dir a).map Bool.toNat) mem := by
  have ha' : a < inp.outB * inp.deg * 2 ^ inp.r := ha
  rw [payBitsOf, startOf, dite_eq_left ha', dite_eq_left ha', List.map_take, List.map_drop]
  exact hPay.drop_take _ _

/-- The claims of a job lie in column A, below the widths. -/
private theorem claim_lt (b : Fin inp.outB) (s : BitString inp.r) {i : ℕ} (hi : i < inp.Kcard) :
    inp.cABase + (b.val * 2 ^ inp.r + (BitString.equivFin inp.r s).val) +
      i * (inp.outB * 2 ^ inp.r) < inp.widthBase := by
  have := position_lt b s
  have hk := Nat.mul_le_mul_right (inp.outB * 2 ^ inp.r) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hk
  have hW : inp.widthBase = inp.cABase + inp.Kcard * (inp.outB * 2 ^ inp.r) + inp.guardBits :=
    rfl
  omega

/-- The claims of a job end below the arena. -/
private theorem claimsEnd_le (b : Fin inp.outB) (s : BitString inp.r) :
    inp.cABase + (b.val * 2 ^ inp.r + (BitString.equivFin inp.r s).val) +
      inp.Kcard * (inp.outB * 2 ^ inp.r) ≤ inp.arenaBase := by
  have := position_lt b s
  have hA : inp.arenaBase = inp.cABase + inp.Kcard * (inp.outB * 2 ^ inp.r) + inp.guardBits +
      inp.E + inp.E + 8 + inp.winCap + inp.laneCap + 12 * (inp.outB * 2 ^ inp.r) := rfl
  omega

/-- Claim `i` of a job is the word of column A at its position in row `i`. -/
private theorem claimsOf_getElem (b : Fin inp.outB) (s : BitString inp.r)
    (i : Fin (claimsOf inp mem b s).length) :
    mem (inp.cABase + (b.val * 2 ^ inp.r + (BitString.equivFin inp.r s).val) +
      i.val * (inp.outB * 2 ^ inp.r)) = (claimsOf inp mem b s)[i.val] := by
  simp [claimsOf]

/-- The claims of a job fit a word if the words from `cABase` to `widthBase` do. -/
private theorem claimsOf_fits (hFit : ∀ q, inp.cABase ≤ q → q < inp.widthBase → Fits w (mem q))
    (b : Fin inp.outB) (s : BitString inp.r) (i : Fin (claimsOf inp mem b s).length) :
    Fits w (claimsOf inp mem b s)[i.val] :=
  claimsOf_getElem b s i ▸ hFit _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (claim_lt b s (by simpa [claimsOf] using i.isLt))

/-! ### The gather specification of a packed layout -/

variable (lam : Fin inp.numLayouts)
  (wps : Fin inp.outB → BitString inp.r → List (Option FreeWindowParams))

/-- The header, the base entries and the seed tables of the layout, read from the packed region,
with the window and lane capacities and the seeds of every job. -/
private theorem gatherSpec_packStaticRegion (rd : StaticRegionRead inp mem)
    (hend : inp.topPtr + (packStaticRegion inp).rawWords.length ≤ inp.tier3Base)
    (hFitArena : Fits w inp.arenaBase)
    (hWinCap : ∀ b s win, some win ∈ wps b s →
      inp.winBuf + 1 + (eFreeWindowParamsBin win).length ≤ inp.laneBuf)
    (hLaneCap : ∀ b s, inp.laneBuf + (eLocalJobLane
      ⟨List.replicate inp.prefZeros false ++ List.ofFn s, wps b s⟩).length ≤ inp.recsBase)
    (hSeeds : ∀ b s, List.Forall₂ (fun p ow => WriteLocalJobLane.SeedSpec w (inp.topPtr + 48)
      inp.tier3Base inp.dest (2 ^ w) ((BitString.equivFin inp.r s).val <<< inp.prefZeros)
      (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl inp.prefBits mem p.1 p.2 ow)
      (inp.seeds lam b) (wps b s)) :
    GatherSpec w (inp.topPtr + 25) ((packStaticRegion inp).layoutPtrs lam)
      (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl
      inp.prefBits ((packStaticRegion inp).baseEntries lam) (inp.baseObjs lam) (inp.seeds lam)
      wps mem := by
  have bd := packStaticRegion_bounds inp
  have hl := bd.layoutEnd lam
  have below {a b : ℕ} (h : a + b ≤ 95) : inp.topPtr + a + b ≤ inp.tier3Base :=
    (Nat.add_assoc ..).symm ▸ (Nat.add_le_add_left h _).trans (bd.hdrEnd.trans hend)
  have hFitTier3 : Fits w inp.tier3Base := hFitArena.of_le inp.tier3Base_le_arenaBase
  exact
    { twoPow := rfl
      gcfgMem := rd.gcfgMem
      baseMem := rd.layoutBaseMem lam
      baseTagLen := fun _ => packOneLayout_baseTagLen _
      baseTagMem := rd.layoutBaseTagMem lam
      seedCount := fun _ => packOneLayout_seedCount _
      seedsMem := rd.layoutSeedsMem lam
      seedsSpec := hSeeds
      belowHdr := below (a := 25) (b := 23) (by decide)
      belowBaseTbl := hl.1.trans hend
      belowBaseTag := fun b => (hl.2 b).1.trans hend
      belowSeeds := fun b => (hl.2 b).2.1.trans hend
      fitMid := hFitTier3.of_le (below (a := 90) (b := 2) (by decide))
      fitPost := hFitTier3.of_le (below (a := 92) (b := 3) le_rfl)
      outLane := (Nat.le_add_right inp.tier3Base 8).trans (Nat.le_add_right inp.winBuf inp.winCap)
      winCap := fun b s win h => ⟨le_rfl, hWinCap b s win h⟩
      laneRecs := hLaneCap
      recsAr := le_rfl
      fitClaimsEnd := fun b s => hFitArena.of_le (claimsEnd_le b s) }

/-- What the gather reads for the jobs of the layout: the static part from the packed region,
the claims from column A, and the halo bits and the received arcs from the guard region. -/
private theorem gatherJobSpec_packStaticRegion (rd : StaticRegionRead inp mem)
    (hend : inp.topPtr + (packStaticRegion inp).rawWords.length ≤ inp.tier3Base)
    (hFitArena : Fits w inp.arenaBase)
    (hFit : ∀ q, inp.cABase ≤ q → q < inp.widthBase → Fits w (mem q))
    (hExtent : (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc)
    (hDir : ∀ a, Block.HoldsList
      (inp.dirBase + (arcNumber inp.outB inp.deg inp.r a).val * inp.qDir)
      ((List.ofFn (dir.1 a)).map Bool.toNat) mem)
    (hPay : Block.HoldsList inp.payBase ((List.ofFn dir.2).map Bool.toNat) mem)
    (hWidth : ∀ q : Fin inp.E, mem (inp.widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm q))
    (hStart : ∀ q : Fin inp.E, mem (inp.startBase + q.val) =
      ((DirectoryTape.layout (DirectoryTape.width dir)).slice
        ((arcNumber inp.outB inp.deg inp.r).symm q)).start)
    (hHalo : ∀ b s, ∀ e ∈ inp.halos lam b,
      GatherHalo.address inp.cBBase (BitString.equivFin inp.r s).val e < inp.widthBase)
    (hMask : ∀ b offset mask stride, (offset, mask, stride) ∈ inp.halos lam b → Fits w mask)
    (hRecvLen : ∀ b, (inp.recvs lam b).length = 2 * inp.deg)
    (hRecvArc : ∀ b s, ∀ e ∈ inp.recvs lam b,
      e.1 + (e.2 ^^^ (BitString.equivFin inp.r s).val) < inp.E)
    (hWinCap : ∀ b s win, some win ∈ wps b s →
      inp.winBuf + 1 + (eFreeWindowParamsBin win).length ≤ inp.laneBuf)
    (hLaneCap : ∀ b s, inp.laneBuf + (eLocalJobLane
      ⟨List.replicate inp.prefZeros false ++ List.ofFn s, wps b s⟩).length ≤ inp.recsBase)
    (hSeeds : ∀ b s, List.Forall₂ (fun p ow => WriteLocalJobLane.SeedSpec w (inp.topPtr + 48)
      inp.tier3Base inp.dest (2 ^ w) ((BitString.equivFin inp.r s).val <<< inp.prefZeros)
      (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl inp.prefBits mem p.1 p.2 ow)
      (inp.seeds lam b) (wps b s)) :
    GatherJobSpec w (inp.topPtr + 25) ((packStaticRegion inp).layoutPtrs lam)
      (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl
      inp.prefBits ((packStaticRegion inp).baseEntries lam) (inp.baseObjs lam) (inp.seeds lam)
      (inp.halos lam) (inp.recvs lam) wps (claimsOf inp mem) (dirBitsOf dir) (payBitsOf dir)
      (widthOf dir) (startOf dir) mem := by
  have bd := packStaticRegion_bounds inp
  have hl := bd.layoutEnd lam
  have below {a b : ℕ} (h : a + b ≤ 95) : inp.topPtr + a + b ≤ inp.tier3Base :=
    (Nat.add_assoc ..).symm ▸ (Nat.add_le_add_left h _).trans (bd.hdrEnd.trans hend)
  have hW3 := inp.widthBase_le_tier3Base
  have hi {b s} (i : Fin (claimsOf inp mem b s).length) : i.val < inp.Kcard := by
    simpa [claimsOf] using i.isLt
  exact
    { toGatherSpec := gatherSpec_packStaticRegion lam wps rd hend hFitArena hWinCap hLaneCap
        hSeeds
      midMem := rd.midMem
      postMem := rd.postMem
      belowMid := below (a := 90) (b := 2) (by decide)
      belowPost := below (a := 92) (b := 3) le_rfl
      claimsSpan := fun _ _ => congrArg (· * _) (List.length_ofFn ..)
      claimsMem := claimsOf_getElem
      claimsFit := claimsOf_fits hFit
      belowClaims := fun b s i => (claim_lt b s (hi i)).trans_le hW3
      haloLen := fun _ => (packOneLayout_haloLen _).symm
      haloMem := rd.layoutHalosMem lam
      belowHalo := fun b => (hl.2 b).2.2.1.trans hend
      belowCB := fun b s e he => (hHalo b s e he).trans_le hW3
      haloValFit := fun b s e he => hFit _
        ((Nat.le_add_right _ (inp.Kcard * inp.J)).trans (Nat.le_add_right _ _)) (hHalo b s e he)
      haloMaskFit := hMask
      recvLen := hRecvLen
      recvMem := rd.layoutRecvsMem lam
      belowRecv := fun b => (hl.2 b).2.2.2.trans hend
      dirLen := fun b s e he => (arc_bounds hExtent (hRecvArc b s e he)).1
      payLen := fun b s e he => (arc_bounds hExtent (hRecvArc b s e he)).2.1
      dirMem := fun b s e he => holds_dirBitsOf hDir (hRecvArc b s e he)
      payMem := fun b s e he => holds_payBitsOf hPay (hRecvArc b s e he)
      wMem := fun b s e he =>
        (hWidth ⟨_, hRecvArc b s e he⟩).trans (widthOf_startOf (hRecvArc b s e he)).1.symm
      stMem := fun b s e he =>
        (hStart ⟨_, hRecvArc b s e he⟩).trans (widthOf_startOf (hRecvArc b s e he)).2.symm
      belowDir := fun b s e he => (arc_bounds hExtent (hRecvArc b s e he)).2.2.1
      belowPay := fun b s e he => (arc_bounds hExtent (hRecvArc b s e he)).2.2.2.1
      belowArr := fun b s e he => (arc_bounds hExtent (hRecvArc b s e he)).2.2.2.2 }

/-! ### The gather in position order -/

section Numbered

variable {w hdr0 baseTbl0 lamIdx : ℕ} {gcfg : GatherCfg} {wcfg : WindowConfig}
  {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
  {baseEntries : Fin gcfg.outB → BaseEntry} {baseObjs : Fin gcfg.outB → LocalJobBase}
  {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
  {haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ)}
  {recvEntries : Fin gcfg.outB → List (ℕ × ℕ)}
  {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)}
  {claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ}
  {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ}

/-- `exec` with the jobs listed in position order: job `i` is the job of the base and lane that
`finProdFinEquiv` and `BitString.equivFin` number `i`, with its claims written as `claimsAt i`. -/
private theorem exec_ofFn (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx)) (hFrameRecs : gcfg.outFrame ≤ gcfg.recsBase)
    (spec : GatherJobSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn x.mem)
    (claimsAt : Fin (gcfg.outB * 2 ^ gcfg.rVal) → List ℕ)
    (hclaims : ∀ i, claims (finProdFinEquiv.symm i).1
      ((BitString.equivFin gcfg.rVal).symm (finProdFinEquiv.symm i).2) = claimsAt i) :
    let segs := List.ofFn fun i : Fin (gcfg.outB * 2 ^ gcfg.rVal) =>
      let b := (finProdFinEquiv.symm i).1
      let s := (BitString.equivFin gcfg.rVal).symm (finProdFinEquiv.symm i).2
      jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s) (claimsAt i) dirBits
        payBits x.mem s
    Fits w (gcfg.arenaBase + (segs.map jobArena).sum) →
    ∃ y, ExecWithin w code x y
        (totalTicks gcfg wcfg prefBits.length baseEntries haloEntries recvEntries wps wFn) ∧
      (∀ i : Fin segs.length, Stored w y.mem (gcfg.outB * gcfg.twoPowR)
        (gcfg.recsBase + 12 * i.val) segs[i.val]) ∧
      ∀ a, a < gcfg.outFrame → y.mem a = x.mem a := by
  intro segs hFit
  have harena : totalArena gcfg baseObjs haloEntries recvEntries wps claims dirBits payBits
      x.mem = (segs.map jobArena).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [totalArena, slotArena, spec.twoPow, List.sum_map_range, Fin.isLt, dite_true,
      Fin.eta]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by
      simp only [Function.comp_apply, ← hclaims, Equiv.symm_apply_apply]
  obtain ⟨y, hrun, hstored, hframe⟩ :=
    exec x hHdr hLam hLayout hFitLam hFrameRecs spec (harena ▸ hFit)
  refine ⟨y, hrun, fun i => ?_, hframe⟩
  have hi : i.val < gcfg.outB * 2 ^ gcfg.rVal := by simpa [segs] using i.isLt
  let p := finProdFinEquiv.symm (⟨i.val, hi⟩ : Fin (gcfg.outB * 2 ^ gcfg.rVal))
  have hv : p.1.val * gcfg.twoPowR +
      (BitString.equivFin gcfg.rVal ((BitString.equivFin gcfg.rVal).symm p.2)).val = i.val := by
    rw [spec.twoPow]
    exact position_val _
  have h := hstored p.1 ((BitString.equivFin gcfg.rVal).symm p.2)
  rw [hv, hclaims] at h
  simpa only [segs, List.getElem_ofFn] using h

end Numbered

/-- **The gather of a packed layout, in position order.** Let memory `x.mem` hold the static
region `packStaticRegion inp` (`rd`), which ends by tier 3 (`hend`), with `hdrBase` at its gather
header and `basePtr` at the layout `lam`. Let the words from `cABase` to `widthBase` fit a word,
and let the guard region hold the directory bits, the payload bits, the widths and the starts of
the arcs of the directory record `dir`, whose payloads fit in its `Rc` bits. Let every halo row of
the layout select a word below `widthBase` and have a mask that fits a word, let every base
receive `2 * deg` blocks from arcs of the level, let the windows `wps` and the lane data fit their
buffers, and let the seeds give the windows of every lane. Number job `i` by its base and lane
through `finProdFinEquiv` and `BitString.equivFin`, with the claims of column A at its position.
If the end of the arena words of all jobs fits a word, `LocalDirectoryGather.code` runs within
`totalTicks` steps, stores the record of job `i` at `recsBase + 12 * i` and changes no memory
below tier 3. -/
theorem exec_packStaticRegion (x : Data 48) (hHdr : x.regs hdrBase = inp.topPtr + 25)
    (hLam : x.regs basePtr = lam.val) (rd : StaticRegionRead inp x.mem)
    (hend : inp.topPtr + (packStaticRegion inp).rawWords.length ≤ inp.tier3Base)
    (hFit : ∀ q, inp.cABase ≤ q → q < inp.widthBase → Fits w (x.mem q))
    (hExtent : (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc)
    (hDir : ∀ a, Block.HoldsList
      (inp.dirBase + (arcNumber inp.outB inp.deg inp.r a).val * inp.qDir)
      ((List.ofFn (dir.1 a)).map Bool.toNat) x.mem)
    (hPay : Block.HoldsList inp.payBase ((List.ofFn dir.2).map Bool.toNat) x.mem)
    (hWidth : ∀ q : Fin inp.E, x.mem (inp.widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm q))
    (hStart : ∀ q : Fin inp.E, x.mem (inp.startBase + q.val) =
      ((DirectoryTape.layout (DirectoryTape.width dir)).slice
        ((arcNumber inp.outB inp.deg inp.r).symm q)).start)
    (hHalo : ∀ b s, ∀ e ∈ inp.halos lam b,
      GatherHalo.address inp.cBBase (BitString.equivFin inp.r s).val e < inp.widthBase)
    (hMask : ∀ b offset mask stride, (offset, mask, stride) ∈ inp.halos lam b → Fits w mask)
    (hRecvLen : ∀ b, (inp.recvs lam b).length = 2 * inp.deg)
    (hRecvArc : ∀ b s, ∀ e ∈ inp.recvs lam b,
      e.1 + (e.2 ^^^ (BitString.equivFin inp.r s).val) < inp.E)
    (hWinCap : ∀ b s win, some win ∈ wps b s →
      inp.winBuf + 1 + (eFreeWindowParamsBin win).length ≤ inp.laneBuf)
    (hLaneCap : ∀ b s, inp.laneBuf + (eLocalJobLane
      ⟨List.replicate inp.prefZeros false ++ List.ofFn s, wps b s⟩).length ≤ inp.recsBase)
    (hSeeds : ∀ b s, List.Forall₂ (fun p ow => WriteLocalJobLane.SeedSpec w (inp.topPtr + 48)
      inp.tier3Base inp.dest (2 ^ w) ((BitString.equivFin inp.r s).val <<< inp.prefZeros)
      (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl inp.prefBits x.mem p.1 p.2 ow)
      (inp.seeds lam b) (wps b s)) :
    let dirBits (a : ℕ) : List Bool :=
      if h : a < inp.E then List.ofFn (dir.1 ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, h⟩))
      else []
    let payBits (a : ℕ) : List Bool :=
      if h : a < inp.E then
        ((List.ofFn dir.2).drop ((DirectoryTape.layout (DirectoryTape.width dir)).slice
          ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, h⟩)).start).take
          (DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, h⟩))
      else []
    let wFn (a : ℕ) : ℕ :=
      if h : a < inp.E then
        DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm ⟨a, h⟩)
      else 0
    let segs := List.ofFn fun i : Fin (inp.outB * 2 ^ inp.r) =>
      let b := (finProdFinEquiv.symm i).1
      let s := (BitString.equivFin inp.r).symm (finProdFinEquiv.symm i).2
      jobSeg (packStaticRegion inp).gcfg (inp.baseObjs lam b) (inp.halos lam b)
        (inp.recvs lam b) (wps b s)
        (List.ofFn fun k : Fin inp.Kcard => x.mem (inp.cABase + i.val + k.val * inp.J))
        dirBits payBits x.mem s
    Fits w (inp.arenaBase + (segs.map jobArena).sum) →
    ∃ y, ExecWithin w code x y (totalTicks (packStaticRegion inp).gcfg
        (packStaticRegion inp).wcfg inp.prefBits.length ((packStaticRegion inp).baseEntries lam)
        (inp.halos lam) (inp.recvs lam) wps wFn) ∧
      (∀ i : Fin segs.length,
        Stored w y.mem inp.J (inp.recsBase + 12 * i.val) segs[i.val]) ∧
      ∀ a < inp.tier3Base, y.mem a = x.mem a := by
  intro dirBits payBits wFn segs hFitEnd
  have hFitArena : Fits w inp.arenaBase := by fits
  have spec := gatherJobSpec_packStaticRegion lam wps rd hend hFitArena hFit hExtent hDir hPay
    hWidth hStart hHalo hMask hRecvLen hRecvArc hWinCap hLaneCap hSeeds
  have hFitLam : Fits w ((packStaticRegion inp).gcfg.layoutTblPtr + lam.val) :=
    hFitArena.of_le (((Nat.add_lt_add_left lam.isLt _).le.trans
      (packStaticRegion_bounds inp).layoutTblEnd).trans
        (hend.trans inp.tier3Base_le_arenaBase))
  have hFrameRecs : inp.tier3Base ≤ inp.recsBase :=
    show _ ≤ inp.tier3Base + 8 + inp.winCap + inp.laneCap by omega
  exact exec_ofFn x hHdr hLam (rd.layoutTblMem lam) hFitLam hFrameRecs spec _
    (fun i => congrArg List.ofFn (funext fun k => congrArg
      (fun t => x.mem (inp.cABase + t + k.val * inp.J)) (position_val (r := inp.r) i))) hFitEnd

end LocalDirectoryGather

/-! ### The jobs of a lane orbit -/

section Orbit

open BinaryLane.BlockTables BinaryLane.PlacementTable.NativeBlock


/-- **The gathered segments of a lane-orbit job.** Let the gather configuration `gcfg` have
`r` lane bits after `inputLanes r depth - r` zeros, and let memory hold the guess bits `c` at
`cBBase`. Fed a base `baseObj`, windows `wps` and claims `claims`, the halo rows `orbitHaloEntry`
and the receive rows `levelArcEntry` of the base `b`, and the directory and payload bits of the
directory record `dir`, `jobSeg` gives at lane `s` the segments of the job with these base,
windows and claims, the shift of `s`, the halo words `orbitHaloWords` of `(b, s)` and the bits
`recvList` of `dir` at `(b, s)`. With the base, windows and claims of `orbitLocalJob`, these are
the segments of `orbitLocalJob`. -/
theorem LocalDirectoryGather.jobSeg_eq_localJobSegments_orbit {K D : Type} [Fintype D]
    {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D)) {r depth k : ℕ}
    (L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)) (Wd : ℕ)
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    {deg qDir Rc : ℕ} (L' : Level (T.outputBases depth k) deg r)
    (dir : DirectoryTape.Rec (T.outputBases depth k) deg r qDir Rc) (baseObj : LocalJobBase)
    (wps : List (Option FreeWindowParams)) (claims : List ℕ) (gcfg : GatherCfg) (mem : ℕ → ℕ)
    (b : Fin (T.outputBases depth k)) (s : BitString r) (hrEq : gcfg.rVal = r)
    (hPrefEq : gcfg.prefZeros = T.inputLanes r depth - r)
    (hCBMem : ∀ q : Fin (guessBitCharge T T.fieldGrowth r depth k Wd),
      mem (gcfg.cBBase + q.val) = (c q).toNat) :
    let outB := T.outputBases depth k
    let dirBits (a : ℕ) : List Bool :=
      if h : a < outB * deg * 2 ^ r then List.ofFn (dir.1 ((arcNumber outB deg r).symm ⟨a, h⟩))
      else []
    let payBits (a : ℕ) : List Bool :=
      if h : a < outB * deg * 2 ^ r then
        ((List.ofFn dir.2).drop ((DirectoryTape.layout (DirectoryTape.width dir)).slice
          ((arcNumber outB deg r).symm ⟨a, h⟩)).start).take
          (DirectoryTape.width dir ((arcNumber outB deg r).symm ⟨a, h⟩))
      else []
    LocalDirectoryGather.jobSeg gcfg baseObj (List.ofFn (orbitHaloEntry e T.fieldGrowth L Wd b))
        (List.ofFn (levelArcEntry L' b)) wps claims dirBits payBits mem (hrEq.symm ▸ s) =
      localJobSegments ⟨baseObj, ⟨List.ofFn (T.iterationLaneEmbed r depth s), wps⟩⟩ claims
        (orbitHaloWords e L c (b, s)) (DirectoryTape.recvList L' (b, s) dir) := by
  subst hrEq
  intro outB dirBits payBits
  unfold LocalDirectoryGather.jobSeg
  have shift : List.replicate gcfg.prefZeros false ++ List.ofFn s =
      List.ofFn (T.iterationLaneEmbed gcfg.rVal depth s) :=
    hPrefEq ▸ (T.isPrefixZeroEmbed_iterationLaneEmbed gcfg.rVal depth s).symm
  rw [shift]
  refine congrArg₂ (localJobSegments _ _) ?_ ?_
  · unfold orbitHaloWords
    rw [List.map_ofFn, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, GatherHalo.address]
    rw [← orbitEmbedding_eq_xor e T.fieldGrowth L Wd b s i]
    exact hCBMem _
  · unfold DirectoryTape.recvList
    rw [List.flatMap_def, List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun side => ?_))
    simp only [Function.comp_apply]
    rw [← arcNumber_halfArc_eq_xor L' b s side]
    simp only [dirBits, payBits, outB, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_apply]

end Orbit

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
