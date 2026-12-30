/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitGatherJobs

/-!
# Gathering the local jobs of a summand from its orbit tables

Let `paths` be the placement histories of the summands of an iteration decision, selected on the
fixed grid (`fixed`). `StaticRegionInput.installOrbits` puts the tables of their lane orbits into a
static input: the output bases, the degree and the lane bits of the terminal levels, the number of
guess bits as the number of admission bits, the number of zeros before the lane bits, and, for each
layout number and each base, the row of the seed table `BlockTables.orbitSeedTable`, the halo rows
`orbitHaloEntry` and the receive rows `levelArcEntry` of the terminal level of a summand with that
layout number.

`LocalDirectoryGather.exec_installOrbits` runs the gather `LocalDirectoryGather.code` on the
layout of the summand `paths idx`. It is `LocalDirectoryGather.exec_packStaticRegion` on the
installed input: the bounds on the halo rows and the receive rows hold for these tables, and
`seedSpec_orbitLocalJobLane` gives the seeds their windows from the window records of the lanes.
The segments that the gather stores for job `i` are those of the local job of the summand at the
base and lane numbered `i`: its base, the lane data `orbitLocalJobLane`, the claims of column A at
its position, the halo words `orbitHaloWords` of the guess bits and the received bits
`DirectoryTape.recvList` of the terminal level `F idx` (`jobSeg_eq_localJobSegments_orbit`).

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.installOrbits`: a static
  input with the orbit tables of the selected summands.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalDirectoryGather.exec_installOrbits`:
  the gather on the layout of a summand stores the segments of its local jobs.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.installOrbits_halos_fit`:
  the three numbers of every installed halo row fit a word if the arena does.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The orbit tables of the selected summands in a static input.** Set the output bases `outB`,
the degree `deg` and the lane bits `r` to those of the terminal levels of `paths`, the number of
admission bits `G` to the number of guess bits `guessBitCharge T T.fieldGrowth r depth k Wd`, the
number of zeros before the lane bits `prefZeros` to `T.inputLanes r depth - r`, and the number of
layouts to `2 ^ (depth * T.degrees.length)`, the range of the layout numbers
`VertexIteration.layoutNumber`. Since `outB`, `deg`, `r` and `G` are numbers of the memory map, the
installed values also fix the column stride `J` and every address from the guard bits `cBBase` on.
At the layout `lam` and the base `b`, the base is `baseObjs lam b`, the seeds are the row of
`orbitSeedTable` at the value of `lam`, each seed written as its cursor and the value of its lane
base, the halo rows are the triples `orbitHaloEntry` of `b`, and the receive rows are the entries
`levelArcEntry` of `b` in the terminal level of the summand `layoutIndex paths lam`. Every other
field is copied from `inp`. -/
@[expose] noncomputable def StaticRegionInput.installOrbits [hI : Nonempty I]
    (inp : StaticRegionInput) (Wd : ℕ)
    (baseObjs : Fin (2 ^ (depth * T.degrees.length)) → Fin (T.outputBases depth k) →
      LocalJobBase) : StaticRegionInput :=
  { inp with
    outB := T.outputBases depth k
    deg := 2 ^ T.degrees.headD T.port
    r := r
    G := guessBitCharge T T.fieldGrowth r depth k Wd
    prefZeros := T.inputLanes r depth - r
    numLayouts := 2 ^ (depth * T.degrees.length)
    baseObjs := baseObjs
    seeds := fun lam b => ((orbitSeedTable (laneOrders canonicalOrders) scalar fixed b).getD
      lam.val []).map fun q => (q.cursor, BitString.lsbValue q.laneBase)
    halos := fun _ b => List.ofFn (orbitHaloEntry e T.fieldGrowth L Wd b)
    recvs := fun lam b => List.ofFn (levelArcEntry (F (layoutIndex paths lam)) b) }

/-- **The halo rows of the installed tables fit** a word if the arena does: the offset and the
stride of a halo row are at most the number `G` of admission bits, its mask is below `2 ^ r`, and
`G` and `2 ^ r` lie below the arena. -/
theorem StaticRegionInput.installOrbits_halos_fit [Nonempty I] {inp : StaticRegionInput} {Wd : ℕ}
    {baseObjs : Fin (2 ^ (depth * T.degrees.length)) → Fin (T.outputBases depth k) → LocalJobBase}
    {w : ℕ} (hFit : Fits w (inp.installOrbits e scalar fixed Wd baseObjs).arenaBase)
    (lam : Fin (2 ^ (depth * T.degrees.length))) (b : Fin (T.outputBases depth k))
    (offset mask stride : ℕ)
    (hh : (offset, mask, stride) ∈ (inp.installOrbits e scalar fixed Wd baseObjs).halos lam b) :
    Fits w offset ∧ Fits w mask ∧ Fits w stride := by
  set orb := inp.installOrbits e scalar fixed Wd baseObjs
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hh
  have hb := orbitHaloEntry_bounds e T.fieldGrowth L Wd b i
  simp only [hi] at hb
  have hT := hFit.of_le orb.tier3Base_le_arenaBase
  have hG : orb.G ≤ orb.tier3Base := le_trans (by
    simp only [DiagonalLayout.widthBase, DiagonalLayout.guardBits, guardBitCount]
    omega) orb.widthBase_le_tier3Base
  have hE : 2 ^ r ≤ orb.tier3Base := (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt b.isLt) (Nat.two_pow_pos _))).trans (Nat.le_add_left orb.E _)
  exact ⟨hT.of_le (hb.1.le.trans hG), hT.of_le (hb.2.1.le.trans hE), hT.of_le (hb.2.2.trans hG)⟩

namespace LocalDirectoryGather

variable {inp : StaticRegionInput} {Wd : ℕ}
  {baseObjs : Fin (2 ^ (depth * T.degrees.length)) → Fin (T.outputBases depth k) → LocalJobBase}

section Helpers

variable [Nonempty I]

local notation "orb" => StaticRegionInput.installOrbits e scalar fixed inp Wd baseObjs

/-- A halo row selects a guess bit of the selection, below the arc widths. -/
private theorem halo_lt (lam : Fin (orb).numLayouts) (b : Fin (orb).outB) (s : BitString r)
    (h : ℕ × ℕ × ℕ) (hh : h ∈ (orb).halos lam b) :
    GatherHalo.address (orb).cBBase (BitString.equivFin r s).val h < (orb).widthBase := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hh
  have hlt := (orbitEmbedding e T.fieldGrowth L Wd (b, s) i).isLt
  rw [orbitEmbedding_eq_xor e T.fieldGrowth L Wd b s i] at hlt
  have hG : (orb).G = guessBitCharge T T.fieldGrowth r depth k Wd := rfl
  change (orb).cBBase + _ < (orb).cBBase + ((orb).G + _ + _)
  omega

/-- From the guard bits `cBBase` to `widthBase`, memory holds bits: the guess bits `c`, the
directory bits and the payload bits of `dir`. Each fits a word if the arena does. -/
private theorem guard_fits {w : ℕ} (hFit : Fits w (orb).arenaBase)
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (dir : DirectoryTape.Rec (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r inp.qDir
      inp.Rc) (mem : ℕ → ℕ)
    (hCB : ∀ q : Fin (guessBitCharge T T.fieldGrowth r depth k Wd),
      mem ((orb).cBBase + q.val) = (c q).toNat)
    (hDir : ∀ a, Block.HoldsList
      ((orb).dirBase + (arcNumber (T.outputBases depth k) _ r a).val * inp.qDir)
      ((List.ofFn (dir.1 a)).map Bool.toNat) mem)
    (hPay : Block.HoldsList (orb).payBase ((List.ofFn dir.2).map Bool.toNat) mem)
    (q : ℕ) (hq : (orb).cBBase ≤ q) (hqW : q < (orb).widthBase) : Fits w (mem q) := by
  have hOne : Fits w 1 := hFit.of_le (by
    simp only [DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
      DiagonalLayout.winBuf]
    omega)
  refine hOne.of_le ?_
  have hD0 : (orb).dirBase = (orb).cBBase + guessBitCharge T T.fieldGrowth r depth k Wd := rfl
  have hP0 : (orb).payBase = (orb).dirBase + inp.qDir * (orb).E := by
    rw [Nat.mul_comm]
    rfl
  have hW0 : (orb).payBase + inp.Rc = (orb).widthBase := (orb).payBase_add_Rc
  by_cases hD : q < (orb).dirBase
  · have hlt : q - (orb).cBBase < guessBitCharge T T.fieldGrowth r depth k Wd := by omega
    rw [← Nat.add_sub_cancel' hq, hCB ⟨_, hlt⟩]
    exact Bool.toNat_le _
  by_cases hP : q < (orb).payBase
  · have hqD : 0 < inp.qDir := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.zero_mul, Nat.add_zero] at hP0
      omega
    have ha : (q - (orb).dirBase) / inp.qDir < (orb).E := Nat.div_lt_of_lt_mul (by omega)
    have h := (hDir ((arcNumber (T.outputBases depth k) _ r).symm ⟨_, ha⟩)).get
      ((q - (orb).dirBase) % inp.qDir) (by simpa using Nat.mod_lt _ hqD)
    rw [Equiv.apply_symm_apply, Nat.add_assoc, Nat.div_add_mod',
      Nat.add_sub_cancel' (not_lt.mp hD)] at h
    rw [h, List.getElem_map]
    exact Bool.toNat_le _
  have h := hPay.get (q - (orb).payBase) (by simp only [List.length_map, List.length_ofFn]; omega)
  rw [Nat.add_sub_cancel' (not_lt.mp hP)] at h
  rw [h, List.getElem_map]
  exact Bool.toNat_le _

/-- A receive row of a base, xor a lane, is the number of an arc of the terminal level. -/
private theorem recv_lt (lam : Fin (orb).numLayouts) (b : Fin (orb).outB) (s : BitString r)
    (h : ℕ × ℕ) (hh : h ∈ (orb).recvs lam b) :
    h.1 + (h.2 ^^^ (BitString.equivFin r s).val) < (orb).E := by
  obtain ⟨side, rfl⟩ := List.mem_ofFn.mp hh
  exact (arcNumber_halfArc_eq_xor _ b s side).symm ▸ (arcNumber _ _ _ _).isLt

/-- The gathered segments of the job of base `b` and lane `s` on the layout of the summand
`paths idx` are those of its local job. -/
private theorem jobSeg_eq (idx : I) (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (dir : DirectoryTape.Rec (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r (orb).qDir
      (orb).Rc) (mem : ℕ → ℕ)
    (hCB : ∀ q : Fin (guessBitCharge T T.fieldGrowth r depth k Wd),
      mem ((orb).cBBase + q.val) = (c q).toNat)
    (wps : List (Option FreeWindowParams)) (claims : List ℕ) (b : Fin (T.outputBases depth k))
    (s : BitString r) :
    let lam := (paths idx).layoutNumber
    let dirBits (a : ℕ) : List Bool :=
      if h : a < (orb).E then
        List.ofFn (dir.1 ((arcNumber (orb).outB (orb).deg (orb).r).symm ⟨a, h⟩))
      else []
    let payBits (a : ℕ) : List Bool :=
      if h : a < (orb).E then
        ((List.ofFn dir.2).drop ((DirectoryTape.layout (DirectoryTape.width dir)).slice
          ((arcNumber (orb).outB (orb).deg (orb).r).symm ⟨a, h⟩)).start).take
          (DirectoryTape.width dir ((arcNumber (orb).outB (orb).deg (orb).r).symm ⟨a, h⟩))
      else []
    jobSeg (packStaticRegion orb).gcfg (baseObjs lam b) ((orb).halos lam b) ((orb).recvs lam b)
        wps claims dirBits payBits mem s =
      localJobSegments ⟨baseObjs lam b, ⟨List.ofFn (T.iterationLaneEmbed r depth s), wps⟩⟩
        claims (orbitHaloWords e L c (b, s)) (DirectoryTape.recvList (F idx) (b, s) dir) := by
  intro lam dirBits payBits
  have hfinal : F (layoutIndex paths lam) = F idx :=
    (VertexIteration.eq_of_layouts _ _ (layouts_layoutIndex paths idx)).1
  have hrecvs : (orb).recvs lam b = List.ofFn (levelArcEntry (F idx) b) := hfinal ▸ rfl
  rw [hrecvs]
  exact jobSeg_eq_localJobSegments_orbit e L Wd c (F idx) dir (baseObjs lam b) wps claims
    (packStaticRegion orb).gcfg mem b s rfl rfl hCB

end Helpers

variable (inp Wd baseObjs) (idx : I)

local notation "orb" =>
  StaticRegionInput.installOrbits e scalar fixed (hI := Nonempty.intro idx) inp Wd baseObjs

/-- **The gather of the local jobs of a summand.** Install the orbit tables of the selection `fixed`
in `inp` (`installOrbits`), and let memory `x.mem` hold the static region of the result (`rd`),
which ends by tier 3 (`hend`), with `hdrBase` at its gather header and `basePtr` at the layout
number of the summand `paths idx`. Let the claim words of column A, from `cABase` to `cBBase`, fit a
word, let the guard region hold the guess bits `c` and the directory and payload bits of the
directory record `dir`, and the two following blocks the widths and the starts of its arcs, whose
payloads fit in its `Rc` bits, and let the window records of the lane data `orbitLocalJobLane` and
the lane data fit their buffers. Let the window header have `0 < winTwoLow`, and let the lane writer
read, for every lane `ℓ < 2 ^ T.inputLanes r depth`, what `WriteLocalJobLane.WindowSpec` states for
the window record `freeWindowForLane` of `ℓ`. Number job `i` by its base and lane through
`finProdFinEquiv` and `BitString.equivFin`. If the end of the arena words of all jobs fits a word,
`LocalDirectoryGather.code` runs within `totalTicks` steps, stores at `recsBase + 12 * i` the
segments `localJobSegments` of the local job of the summand `paths idx` at the base and lane
numbered `i`, with the base `baseObjs` at the layout number of the summand, the lane data
`orbitLocalJobLane`, the claims of column A at its position, the halo words `orbitHaloWords` of `c`
and the received bits `DirectoryTape.recvList` of `dir` in the terminal level `F idx`, and changes
no memory below tier 3. -/
theorem exec_installOrbits
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ)
    (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (dir : DirectoryTape.Rec (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r inp.qDir
      inp.Rc)
    {wMem : ℕ} (x : Data 48) (rd : StaticRegionRead (orb) x.mem)
    (hHdr : x.regs hdrBase = inp.topPtr + 25)
    (hLam : x.regs basePtr = (paths idx).layoutNumber.val)
    (hend : inp.topPtr + (packStaticRegion (orb)).rawWords.length ≤ (orb).tier3Base)
    (hFit : ∀ q, inp.cABase ≤ q → q < (orb).cBBase → Fits wMem (x.mem q))
    (hExtent : (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc)
    (hDir : ∀ a, Block.HoldsList
      ((orb).dirBase + (arcNumber (T.outputBases depth k) _ r a).val * inp.qDir)
      ((List.ofFn (dir.1 a)).map Bool.toNat) x.mem)
    (hPay : Block.HoldsList (orb).payBase ((List.ofFn dir.2).map Bool.toNat) x.mem)
    (hWidth : ∀ q : Fin (orb).E, x.mem ((orb).widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber (T.outputBases depth k) _ r).symm q))
    (hStart : ∀ q : Fin (orb).E, x.mem ((orb).startBase + q.val) =
      ((DirectoryTape.layout (DirectoryTape.width dir)).slice
        ((arcNumber (T.outputBases depth k) _ r).symm q)).start)
    (hCB : ∀ q : Fin (guessBitCharge T T.fieldGrowth r depth k Wd),
      x.mem ((orb).cBBase + q.val) = (c q).toNat)
    (hWinCap : ∀ b s win, some win ∈ (orbitLocalJobLane scalar fixed emit addr sel cmp family
      alu w n t p pc origStartRow adviceV dst headLen R wc sz low clock mLit ν (paths idx).layouts
      (b, s)).windowParams →
        (orb).winBuf + 1 + (eFreeWindowParamsBin win).length ≤ (orb).laneBuf)
    (hLaneCap : ∀ b s, (orb).laneBuf + (eLocalJobLane ⟨List.replicate (T.inputLanes r depth - r)
      false ++ List.ofFn s, (orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst headLen R wc sz low clock mLit ν (paths idx).layouts
      (b, s)).windowParams⟩).length ≤ (orb).recsBase)
    (hLow : 0 < inp.winTwoLow)
    (hWin : ∀ ℓ < 2 ^ T.inputLanes r depth, WriteLocalJobLane.WindowSpec wMem (inp.topPtr + 48)
      (orb).tier3Base inp.dest (2 ^ wMem) ℓ (packStaticRegion (orb)).wcfg inp.argTbl inp.gateTbl
      inp.prefBits (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow
        adviceV headLen R wc sz (T.inputLanes r depth) low clock mLit ν ℓ) x.mem) :
    let lam := (paths idx).layoutNumber
    let lane (b : Fin (T.outputBases depth k)) (s : BitString r) :=
      orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst headLen R wc sz low clock mLit ν (paths idx).layouts (b, s)
    let wFn (a : ℕ) : ℕ :=
      if h : a < (orb).E then
        DirectoryTape.width dir ((arcNumber (T.outputBases depth k) _ r).symm ⟨a, h⟩)
      else 0
    let segs := List.ofFn fun i : Fin (T.outputBases depth k * 2 ^ r) =>
      let b := (finProdFinEquiv.symm i).1
      let s := (BitString.equivFin r).symm (finProdFinEquiv.symm i).2
      localJobSegments ⟨baseObjs lam b, lane b s⟩
        (List.ofFn fun q : Fin inp.Kcard => x.mem (inp.cABase + i.val + q.val * (orb).J))
        (orbitHaloWords e L c (b, s)) (DirectoryTape.recvList (F idx) (b, s) dir)
    Fits wMem ((orb).arenaBase + (segs.map jobArena).sum) →
    ∃ y, ExecWithin wMem code x y (totalTicks (packStaticRegion (orb)).gcfg
        (packStaticRegion (orb)).wcfg inp.prefBits.length ((packStaticRegion (orb)).baseEntries lam)
        ((orb).halos lam) ((orb).recvs lam) (fun b s => (lane b s).windowParams) wFn) ∧
      (∀ i : Fin segs.length,
        Stored wMem y.mem (orb).J ((orb).recsBase + 12 * i.val) segs[i.val]) ∧
      ∀ a < (orb).tier3Base, y.mem a = x.mem a := by
  intro lam lane wFn segs hFitEnd
  have : Nonempty I := ⟨idx⟩
  have hFitArena : Fits wMem (orb).arenaBase := by fits
  have hSeeds (b : Fin (T.outputBases depth k)) (s : BitString r) := by
    have h := seedSpec_orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst headLen R wc sz low clock mLit ν (paths idx).layouts b s hLow hWin
    rwa [← VertexIteration.val_layoutNumber] at h
  have hsegs : _ = segs := congrArg List.ofFn <| funext fun i : Fin (_ * 2 ^ r) =>
    let b := (finProdFinEquiv.symm i).1
    let s := (BitString.equivFin r).symm (finProdFinEquiv.symm i).2
    jobSeg_eq e scalar fixed idx c dir x.mem hCB (lane b s).windowParams
      (List.ofFn fun q : Fin inp.Kcard => x.mem (inp.cABase + i.val + q.val * (orb).J)) b s
  have h := exec_packStaticRegion (inp := orb) (dir := dir) lam
    (fun b s => (lane b s).windowParams) x hHdr hLam rd hend
    (fun q hA hW => if hB : q < (orb).cBBase then hFit q hA hB else
      guard_fits e scalar fixed hFitArena c dir x.mem hCB hDir hPay q (not_lt.mp hB) hW)
    hExtent hDir hPay hWidth hStart
    (halo_lt e scalar fixed lam)
    (fun b _ _ _ h =>
      (StaticRegionInput.installOrbits_halos_fit e scalar fixed hFitArena lam b _ _ _ h).2.1)
    (fun _ => List.length_ofFn.trans (Nat.two_mul _).symm) (recv_lt e scalar fixed lam) hWinCap
    hLaneCap hSeeds
  rw [← hsegs] at hFitEnd
  obtain ⟨y, hrun, hst, hfr⟩ := h hFitEnd
  have stored {A B : List Segments} (hAB : A = B) (hA : ∀ i : Fin A.length,
      Stored wMem y.mem (orb).J ((orb).recsBase + 12 * i.val) A[i.val]) :
      ∀ i : Fin B.length, Stored wMem y.mem (orb).J ((orb).recsBase + 12 * i.val) B[i.val] :=
    hAB ▸ hA
  exact ⟨y, hrun, stored hsegs hst, hfr⟩

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
