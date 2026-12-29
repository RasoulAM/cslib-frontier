/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdmissionStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardCoefficient
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLayoutGather

/-!
# The admitted branch of the diagonal verifier

The local guard tail draws the claims `cA` of column A and the flat guard array `cB`, runs the
admission `AdmissionAndDirectory.code` on the static region, and, if the admission accepts, runs
the gather `LocalDirectoryGather.code`. This file runs both on one static region: the input `inp`
with the orbit tables of the selected summands (`StaticRegionInput.installOrbits`) and then the
window header (`StaticRegionInput.installWindows`).

The admission's verdict (`AdmissionAndDirectory.exec_packStaticRegion`) is the flat guard
`flatGuard` of the admission bits and the directory record that `flatGuard_read` locates in `cB`.
On acceptance it returns the layout number of the accepted summand, and the widths and starts of
the directory hold at `widthBase` and `startBase`; with the guard words and the claims of column A
these discharge the memory premises of the gather (`LocalDirectoryGather.exec_installOrbits`). The
window header gives the lane writer what it reads (`StaticRegionInput.windowSpec_installWindows`),
so the gather stores the segments of the local jobs of the accepted summand, with the claims of
column A that `cA` encodes. `installOrbits` writes no field that `installWindows` reads or writes,
so both orders give the same region by `rfl`.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exec_admittedBranch`: on the drawn claims
  and guard bits, the admission accepts exactly when the flat guard holds and keeps the memory below
  the arc widths; if it accepts a summand, it returns its layout number, and the gather then
  stores the segments of the local jobs of that summand.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open CompressorClaims

/-- The directory and the payload of a flat guard array `cB` stored from `base` on, as blocks of
memory. -/
private theorem flatGuard_holdsList {G outB deg r qDir Rc : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1)
    (hRead : ∀ i, mem (base + i.val) = (BitString.equivFin 1 (cB i)).val) :
    (∀ a, Block.HoldsList (base + G + (arcNumber outB deg r a).val * qDir)
      ((List.ofFn ((flatDirectoryRec G outB deg r qDir Rc cB).1 a)).map Bool.toNat) mem) ∧
    Block.HoldsList (base + G + outB * deg * 2 ^ r * qDir)
      ((List.ofFn (flatDirectoryRec G outB deg r qDir Rc cB).2).map Bool.toNat) mem := by
  obtain ⟨-, hDir, hPay⟩ := flatGuard_read cB hRead
  refine ⟨fun a j => ?_, fun q => ?_⟩
  · have hj : j.val < qDir := by simpa using j.isLt
    exact (congrArg mem (Nat.add_assoc _ _ _)).trans ((hDir a ⟨j.val, hj⟩).trans (by simp))
  · have hq : q.val < Rc := by simpa using q.isLt
    exact (hPay ⟨q.val, hq⟩).trans (by simp)

/-- Column `i` of a `Kc`-by-`J` array of words installed from `base` on holds the claims
`guessedClaims cA i`. -/
private theorem ofFn_install_column {Kc J d base : ℕ} {mem m : ℕ → ℕ}
    (cA : Fin (Kc * J) → BitString d)
    (hm : ∀ q < base + Kc * J, m q = PackedWords.install mem base cA q) (i : Fin J) :
    (List.ofFn fun q : Fin Kc => m (base + i.val + q.val * J)) =
      CompressorClaimRow.words (guessedClaims cA i) := by
  refine congrArg List.ofFn (funext fun q => ?_)
  have hlt : q.val * J + i.val < Kc * J :=
    Nat.mul_comm J q.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt i.isLt
  rw [show base + i.val + q.val * J = base + (q.val * J + i.val) by omega, hm _ (by omega)]
  exact PackedWords.install_read mem base cA ⟨_, hlt⟩

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {card : ℕ} (scalar : Fin card → K)
  (inp : StaticRegionInput) {r k : ℕ} (Wd : ℕ)
  {N : (paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
    (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)).Network K}
  {I : Type} [Nonempty I]
  {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port) r}
  {M : (idx : I) → (F idx).Network K}
  {paths : (idx : I) → VertexIteration T r (k + 1) (paddedButterflyLevel
    (T.inputLanes_two_le v.degrees_ne_nil r (k + 1) (Nat.zero_lt_succ k))
    (2 ^ T.degrees.headD T.port)) (F idx)}
  {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
  (fixed : ∀ idx, (paths idx).MatchesGridWords T v N (M idx) (decoder.write idx))
  (baseObjs : Fin (2 ^ ((k + 1) * T.degrees.length)) →
    Fin (T.outputBases (k + 1) (T.inputLanes r (k + 1))) → LocalJobBase)
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (wV n tV : ℕ) (p : List (Instruction .exact rV)) (st : Registers rV) (dst : Fin 23)
  (origStartRow : List ℕ) (headLen R wc sz low clock mLit : ℕ)

/-- The static input with the orbit tables of the selection `fixed` and the window header. -/
local notation "installed" =>
  StaticRegionInput.installWindows emit addr sel cmp family alu wV n tV p (Registers.pc st) dst
    (StaticRegionInput.installOrbits e scalar fixed inp Wd baseObjs) origStartRow headLen R wc sz
    (T.inputLanes r (k + 1)) low clock mLit

/-- The padded butterfly level of the iteration. -/
local notation "lvl" => paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
  (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)

/-- The gather of the admitted branch, on a memory `x.mem` that agrees below the arc widths with
`mem` after the draws of `cA` and `cB` (`hY`), and that holds the widths and starts of the
directory record of `cB`. -/
private theorem exec_drawnGather {w : ℕ} {mem : ℕ → ℕ}
    (hRaw : Block.HoldsList inp.topPtr (packStaticRegion installed).rawWords mem)
    (hRawEnd : inp.topPtr + (packStaticRegion installed).rawWords.length ≤ inp.cABase)
    (hMemFit : ∀ q, Fits w (mem q)) (hDig : inp.digits ≤ w)
    (adviceV : List (Fin (2 ^ ((wV + 1) + 1)) × Fin (2 ^ (wV + 1))))
    (hfitW : WriterFits rV (wV + 1) n tV) (ν : Param (n * 2) sz n →₀ ℕ)
    (hLen : adviceV.length = inp.adviceLen)
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length)
    (hVals : Block.HoldsList inp.dest (adviceV.map (·.2.val)) mem)
    (hSpan : counterSpan (n * 2) sz n ≤ inp.h)
    (hQuery : Block.HoldsList inp.mBase
      (List.ofFn fun j => ν ((counterIndex (n * 2) sz n).symm j)) mem)
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) (hn : 0 < n)
    (hVert : Fits w (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu wV n tV p st adviceV dst hfitW)))
    (hRows : Fits w (2 ^ (T.inputLanes r (k + 1) + low))) (hLit : Fits w (mLit + 7))
    (hQEnd : Fits w (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n))
    (cA : Fin (inp.Kcard * (installed).J) → BitString inp.digits)
    (cB : Fin (installed).guardBits → BitString 1) (idx : I) (x : Data 48)
    (hY : ∀ q < (installed).widthBase, x.mem q =
      PackedWords.install (PackedWords.install mem inp.cABase cA) (installed).cBBase cB q) :
    let G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let deg := 2 ^ T.degrees.headD T.port
    let dir := flatDirectoryRec G outB deg r inp.qDir inp.Rc cB
    let lam := (paths idx).layoutNumber
    let lane (b : Fin outB) (s : BitString r) :=
      orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
        origStartRow adviceV dst headLen R wc sz low clock mLit ν (paths idx).layouts (b, s)
    let wFn (a : ℕ) : ℕ :=
      if h : a < (installed).E then DirectoryTape.width dir ((arcNumber outB deg r).symm ⟨a, h⟩)
      else 0
    let seg (i : Fin (outB * 2 ^ r)) :=
      let b := (finProdFinEquiv.symm i).1
      let s := (BitString.equivFin r).symm (finProdFinEquiv.symm i).2
      localJobSegments ⟨baseObjs lam b, lane b s⟩
        (CompressorClaimRow.words (guessedClaims cA i))
        (orbitHaloWords e lvl (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (b, s))
        (DirectoryTape.recvList (F idx) (b, s) dir)
    (∀ q : Fin (installed).E, x.mem ((installed).widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber outB deg r).symm q)) →
    (∀ q : Fin (installed).E, x.mem ((installed).startBase + q.val) =
      ((DirectoryTape.layout (DirectoryTape.width dir)).slice
        ((arcNumber outB deg r).symm q)).start) →
    (DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc →
    (∀ b s win, some win ∈ (lane b s).windowParams →
      (installed).winBuf + 1 + (eFreeWindowParamsBin win).length ≤ (installed).laneBuf) →
    (∀ b s, (installed).laneBuf + (eLocalJobLane ⟨List.replicate
      (T.inputLanes r (k + 1) - r) false ++ List.ofFn s, (lane b s).windowParams⟩).length ≤
        (installed).recsBase) →
    Fits w ((installed).arenaBase + ∑ i, LocalDirectoryGather.jobArena (seg i)) →
    x.regs LocalDirectoryGather.hdrBase = inp.topPtr + 25 →
    x.regs LocalDirectoryGather.basePtr = lam.val →
    ∃ y', ExecWithin w LocalDirectoryGather.code x y'
        (LocalDirectoryGather.totalTicks (packStaticRegion installed).gcfg
          (packStaticRegion installed).wcfg (installed).prefBits.length
          ((packStaticRegion installed).baseEntries lam) ((installed).halos lam)
          ((installed).recvs lam) (fun b s => (lane b s).windowParams) wFn) ∧
      (∀ j : Fin (outB * 2 ^ r),
        Stored w y'.mem (installed).J ((installed).recsBase + 12 * j.val) (seg j)) ∧
      ∀ q < (installed).tier3Base, y'.mem q = x.mem q := by
  intro G outB deg dir lam lane wFn seg hWidth hStart hExt hWinCap hLaneCap hArena hHdr hBase
  have hMB : inp.mBase = inp.dest + inp.adviceLen := rfl
  have hCA : inp.cABase = inp.mBase + inp.h := rfl
  have hA (q) (hq : q < (installed).cBBase) : x.mem q = PackedWords.install mem inp.cABase cA q :=
    (hY q (hq.trans_le (Nat.le_add_right _ _))).trans
      (PackedWords.install_outside _ _ _ (Or.inl hq))
  have hLow (q) (hq : q < inp.cABase) : x.mem q = mem q :=
    (hA q (hq.trans_le (Nat.le_add_right _ _))).trans
      (PackedWords.install_outside _ _ _ (Or.inl hq))
  have rd : StaticRegionRead installed x.mem :=
    packStaticRegion_read _ _ (hRaw.frame fun q _ hq => hLow q (hq.trans_le hRawEnd))
  have hEnd := hRawEnd.trans (installed).cABase_le_tier3Base
  have hReadB (i : Fin (installed).guardBits) :
      x.mem ((installed).cBBase + i.val) = (BitString.equivFin 1 (cB i)).val :=
    (hY _ (Nat.add_lt_add_left i.isLt _)).trans (PackedWords.install_read _ _ cB i)
  obtain ⟨hTape, -, -⟩ := flatGuard_read (G := G) (outB := outB) (deg := deg) (r := r)
    (qDir := inp.qDir) (Rc := inp.Rc) cB hReadB
  obtain ⟨hDir, hPay⟩ := flatGuard_holdsList (G := G) (outB := outB) (deg := deg) (r := r)
    (qDir := inp.qDir) (Rc := inp.Rc) cB hReadB
  have hWin := StaticRegionInput.windowSpec_installWindows emit addr sel cmp family alu wV n tV p
    dst (StaticRegionInput.installOrbits e scalar fixed inp Wd baseObjs) st origStartRow adviceV
    hfitW headLen R wc sz (T.inputLanes r (k + 1)) low clock mLit ν (top := 2 ^ w) rd hEnd hLen
    hAddrs (hVals.frame fun q _ hq => hLow q (by simp only [List.length_map] at hq; omega)) hSpan
    (hQuery.frame fun q _ hq => hLow q (by simp only [List.length_ofFn] at hq; omega)) hmLit hn
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have h := (hVals.get j (by simpa using hj)).trans (List.getElem_map _)
      fits [hMemFit (inp.dest + j)])
    (fun j => by
      have h := hQuery.get j.val (by rw [List.length_ofFn]; exact j.isLt)
      simp only [List.getElem_ofFn, Fin.eta] at h
      fits [hMemFit (inp.mBase + j.val)])
    (by
      simp only [DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
        DiagonalLayout.winBuf] at hArena
      exact (by fits : Fits w ((installed).tier3Base + 8)))
    hVert hRows hLit hQEnd
  have hcl := ofFn_install_column cA hA
  obtain ⟨y', run', stored, frame'⟩ := LocalDirectoryGather.exec_installOrbits e scalar fixed
    (StaticRegionInput.installWindows emit addr sel cmp family alu wV n tV p st.pc dst inp
      origStartRow headLen R wc sz (T.inputLanes r (k + 1)) low clock mLit) Wd baseObjs idx emit
    addr sel cmp family alu wV n tV p st.pc origStartRow adviceV dst headLen R wc sz low clock
    mLit ν (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) dir (wMem := w) x rd hHdr hBase hEnd
    (fun q _ hq => hA q hq ▸ PackedWords.install_fits hDig _ _ cA hMemFit q) hExt hDir hPay hWidth
    hStart hTape hWinCap hLaneCap (Nat.two_pow_pos low) hWin (hArena.of_le (le_of_eq (by
      rw [List.map_ofFn, List.sum_ofFn]
      exact congrArg _ (Finset.sum_congr rfl fun i _ =>
        congrArg LocalDirectoryGather.jobArena (congrArg (localJobSegments _ · _ _) (hcl i))))))
  refine ⟨y', run', fun j => ?_, frame'⟩
  have h := stored ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩
  rw [List.getElem_ofFn] at h
  exact (congrArg (Stored w y'.mem (installed).J ((installed).recsBase + 12 * j.val))
    (congrArg (localJobSegments _ · _ _) (hcl j))).mp h

/-- **The admitted branch of the diagonal verifier.** Let the static region of `installed`, the
input `inp` with the orbit tables of the selection `fixed` and then the window header, lie in
memory `mem` below column A (`hRaw`, `hRawEnd`), and draw the claims `cA` into column A and the flat
guard array `cB` into the guard region (`memAB`). Start the admission `AdmissionAndDirectory.code`
with the admission header of the region in its input registers, on `memAB`. It runs within its
clock, returns in `pOkOut` a nonzero word exactly when the flat guard `flatGuard` holds, with the
admission bits of `cB` admitted when the decoder of `decision` reads a summand from their
candidate, and keeps the memory below the arc widths. If the decoder reads the summand `idx`, the
admission returns its layout number in `pLamOut`. If moreover the layout of the directory widths
has extent at most `Rc`, the window records of the lanes of `idx` fit the window buffer, the lane
data fit the lane buffer and the end of the arena of the segments fits a word, then the gather
`LocalDirectoryGather.code`, started on the admission's memory with the gather header in `hdrBase`
and the layout number in `basePtr`, runs within `LocalDirectoryGather.totalTicks`, stores at
`recsBase + 12 * i` the segments of the local job at the base and lane numbered `i`, with the
claims `guessedClaims cA i`, and keeps the memory below the arc widths.

The theorem assumes these callee premises, passed through: the program, decision and network
premises of `AdmissionAndDirectory.exec_packStaticRegion` (`generate`, `machine`, `power`,
`widths`, `decision`), its word size premises (`width` to `table`, `hFitStages`, `hFitTot`) and its
tables `hInit`, `hStages` and `configuration`; and the advice and query premises of
`StaticRegionInput.windowSpec_installWindows` (`hfitW` to `hQEnd`). It also assumes `hRaw`,
`hRawEnd`, `hMemFit` and `hDig`, from which the callees' static reads, region ends, memory fits
and claim fits are derived; the admission's `qDir ≤ w` is derived from `hFitTot`. The gather
premises of `LocalDirectoryGather.exec_installOrbits` that the admission does not discharge (the
extent, the two buffer caps and the arena fit) are hypotheses of the conclusion. The window
machine has word size `wV`, the memory word size `w`. -/
theorem exec_admittedBranch {i t : Params} {extra per : ℕ}
    {prep : Code .exact (23 + ((14 + extra) + 2))} (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (power : 0 < T.grid.power)
    (widths : ∀ a, N.width a = paddedButterflyWidth Wd a)
    (decision : T.IterationDecision v r (k + 1) lvl N I F M paths decoder) {w : ℕ}
    (width : Nat.clog 2 (Wd + 1) + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) ≤ w)
    (seed : Fits w ((Wd + 2) * (T.fieldGrowth + 1) ^ (k + 1)))
    (grid : ∀ z, Fits w (T.grid.shape z).bound)
    (writer : Fits w (writerCapacity T i t (stateAt T i t inp.srcAddr r (k + 1) Wd)))
    (table : Fits w (tableBound T r (stateAt T i t inp.srcAddr r (k + 1) Wd).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t inp.srcAddr r (k + 1) Wd).cursor
      (stateAt T i t inp.srcAddr r (k + 1) Wd).raw))
    (hInit : List.ofFn (programInitial T i t extra (installed).tier3Base inp.srcAddr r k Wd
      (fun _ => 0)).regs <+: inp.initTab)
    (hStages : inp.stages = iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
      (stateAt T i t inp.srcAddr r (k + 1) Wd).cursor)
    (configuration : (installed).tier3Base + 28 * (k + 1) ≤ inp.srcAddr)
    (hFitStages :
      let s := stateAt T i t inp.srcAddr r (k + 1) Wd
      let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor
      ∀ m : Fin stages.length, Fits w (stages[m.val].2 *
        (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2)))
    (hFitTot : Fits w ((installed).E * 2 ^ inp.qDir)) {mem : ℕ → ℕ}
    (hRaw : Block.HoldsList inp.topPtr (packStaticRegion installed).rawWords mem)
    (hRawEnd : inp.topPtr + (packStaticRegion installed).rawWords.length ≤ inp.cABase)
    (hMemFit : ∀ q, Fits w (mem q)) (hDig : inp.digits ≤ w)
    (adviceV : List (Fin (2 ^ ((wV + 1) + 1)) × Fin (2 ^ (wV + 1))))
    (hfitW : WriterFits rV (wV + 1) n tV) (ν : Param (n * 2) sz n →₀ ℕ)
    (hLen : adviceV.length = inp.adviceLen)
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length)
    (hVals : Block.HoldsList inp.dest (adviceV.map (·.2.val)) mem)
    (hSpan : counterSpan (n * 2) sz n ≤ inp.h)
    (hQuery : Block.HoldsList inp.mBase
      (List.ofFn fun j => ν ((counterIndex (n * 2) sz n).symm j)) mem)
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) (hn : 0 < n)
    (hVert : Fits w (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu wV n tV p st adviceV dst hfitW)))
    (hRows : Fits w (2 ^ (T.inputLanes r (k + 1) + low))) (hLit : Fits w (mLit + 7))
    (hQEnd : Fits w (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n))
    (cA : Fin (inp.Kcard * (installed).J) → BitString inp.digits)
    (cB : Fin (installed).guardBits → BitString 1) :
    let memAB := PackedWords.install (PackedWords.install mem inp.cABase cA) (installed).cBBase cB
    let G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd
    let cand (c : BitString G) := ((iterationBits T e T.fieldGrowth r (k + 1)
      (T.inputLanes r (k + 1)) Wd).symm c).val
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let deg := 2 ^ T.degrees.headD T.port
    let c := flatAdmitBits G outB deg r inp.qDir inp.Rc cB
    let dir := flatDirectoryRec G outB deg r inp.qDir inp.Rc cB
    ∀ z : Data (AdmissionAndDirectory.regs T i t extra), z.mem = memAB →
      (∀ j : Fin 13, z.regs (AdmissionAndDirectory.admIn T i t extra j) =
        (packStaticRegion installed).acfg.valAt j) →
      ∃ y, ExecWithin w (AdmissionAndDirectory.code T e prep shrink) z y
          (AdmissionAndDirectory.ticks T i t extra per inp.srcAddr r k Wd (installed).E inp.qDir
            inp.Rc) ∧
        (y.regs (AdmissionAndDirectory.hi T i t extra AdmissionAndDirectory.pOkOut) ≠ 0 ↔
          flatGuard G outB deg r inp.qDir inp.Rc (fun c => (decoder.read (cand c)).isSome) cB) ∧
        (∀ q < (installed).widthBase, y.mem q = memAB q) ∧
        ∀ idx, decoder.read (cand c) = some idx →
          y.regs (AdmissionAndDirectory.hi T i t extra AdmissionAndDirectory.pLamOut) =
            (paths idx).layoutNumber.val ∧
          ((DirectoryTape.layout (DirectoryTape.width dir)).extent ≤ inp.Rc →
            let lam := (paths idx).layoutNumber
            let lane (b : Fin (T.outputBases (k + 1) (T.inputLanes r (k + 1)))) (s : BitString r) :=
              orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
                origStartRow adviceV dst headLen R wc sz low clock mLit ν (paths idx).layouts
                (b, s)
            let wFn (a : ℕ) : ℕ :=
              if h : a < (installed).E then
                DirectoryTape.width dir
                  ((arcNumber (T.outputBases (k + 1) (T.inputLanes r (k + 1))) _ r).symm ⟨a, h⟩)
              else 0
            let seg (i : Fin (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)) :=
              let b := (finProdFinEquiv.symm i).1
              let s := (BitString.equivFin r).symm (finProdFinEquiv.symm i).2
              localJobSegments ⟨baseObjs lam b, lane b s⟩
                (CompressorClaimRow.words (guessedClaims cA i)) (orbitHaloWords e lvl c (b, s))
                (DirectoryTape.recvList (F idx) (b, s) dir)
            (∀ b s win, some win ∈ (lane b s).windowParams →
              (installed).winBuf + 1 + (eFreeWindowParamsBin win).length ≤
                (installed).laneBuf) →
            (∀ b s, (installed).laneBuf + (eLocalJobLane ⟨List.replicate
              (T.inputLanes r (k + 1) - r) false ++ List.ofFn s,
                (lane b s).windowParams⟩).length ≤ (installed).recsBase) →
            Fits w ((installed).arenaBase + ∑ i, LocalDirectoryGather.jobArena (seg i)) →
            ∀ x : Data 48, x.mem = y.mem →
              x.regs LocalDirectoryGather.hdrBase = inp.topPtr + 25 →
              x.regs LocalDirectoryGather.basePtr = lam.val →
              ∃ y', ExecWithin w LocalDirectoryGather.code x y'
                  (LocalDirectoryGather.totalTicks (packStaticRegion installed).gcfg
                    (packStaticRegion installed).wcfg (installed).prefBits.length
                    ((packStaticRegion installed).baseEntries lam) ((installed).halos lam)
                    ((installed).recvs lam) (fun b s => (lane b s).windowParams) wFn) ∧
                (∀ j : Fin (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r),
                  Stored w y'.mem (installed).J ((installed).recsBase + 12 * j.val) (seg j)) ∧
                ∀ q < (installed).widthBase, y'.mem q = memAB q) := by
  intro memAB G cand outB deg c dir z hzMem hzRegs
  obtain ⟨zr, zm⟩ := z
  subst hzMem
  have h1 : 1 ≤ w := seed.lt_of_pow_le (k := 0) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  -- There is an arc, so the directory word fits only if `qDir < w`.
  have hE : 0 < (installed).E := Nat.mul_pos (Nat.mul_pos (two_pos.trans_le
    ((T.inputLanes_two_le v.degrees_ne_nil r (k + 1) k.succ_pos).trans (T.le_outputBases _ _)))
      (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have hQ : inp.qDir ≤ w := (hFitTot.lt_of_pow_le (Nat.le_mul_of_pos_left _ hE)).le
  have hRead : StaticRegionRead installed memAB :=
    packStaticRegion_read _ _ (hRaw.frame fun q _ hq =>
      have h := hq.trans_le hRawEnd
      (PackedWords.install_outside _ _ _ (Or.inl (h.trans_le (Nat.le_add_right _ _)))).trans
        (PackedWords.install_outside _ _ _ (Or.inl h)))
  obtain ⟨hTape, hDirMem, hPayMem⟩ := flatGuard_read (G := G) (outB := outB) (deg := deg)
    (r := r) (qDir := inp.qDir) (Rc := inp.Rc) (mem := memAB) (base := (installed).cBBase) cB
    (PackedWords.install_read _ _ _)
  obtain ⟨y, run, ok, adm, frame⟩ := AdmissionAndDirectory.exec_packStaticRegion T v e generate
    machine power installed (cfg := (installed).tier3Base) N widths decision width seed grid
    writer table c dir ⟨zr, memAB⟩ hzRegs rfl hInit hStages hRead.initTabMem hRead.stageTabMem
    hTape hDirMem hPayMem
    (PackedWords.install_fits h1 _ _ cB (PackedWords.install_fits hDig _ _ cA hMemFit))
    (hRawEnd.trans (installed).cABase_le_tier3Base) le_rfl configuration hFitStages hQ hFitTot
  refine ⟨y, run, ok ▸ Bool.toNat_eq_zero.not.trans (decide_eq_false_iff_not.not.trans not_not),
    frame, fun idx hidx => ?_⟩
  obtain ⟨hLam, hWidth, hStart⟩ := adm idx hidx
  refine ⟨hLam.trans (VertexIteration.val_layoutNumber _).symm, ?_⟩
  intro hExt lam lane wFn seg hWinCap hLaneCap hArena x hx hHdr hBase
  obtain ⟨y', run', stored, frame'⟩ := exec_drawnGather T v e scalar inp Wd fixed baseObjs emit
    addr sel cmp family alu wV n tV p st dst origStartRow headLen R wc sz low clock mLit hRaw
    hRawEnd hMemFit hDig adviceV hfitW ν hLen hAddrs hVals hSpan hQuery hmLit hn hVert hRows hLit
    hQEnd cA cB idx x (fun q hq => (congrFun hx q).trans (frame q hq))
    (fun q => (congrFun hx _).trans (hWidth q)) (fun q => (congrFun hx _).trans (hStart q)) hExt
    hWinCap hLaneCap hArena hHdr hBase
  exact ⟨y', run', stored, fun q hq =>
    (frame' q (hq.trans_le (installed).widthBase_le_tier3Base)).trans
      ((congrFun hx q).trans (frame q hq))⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
