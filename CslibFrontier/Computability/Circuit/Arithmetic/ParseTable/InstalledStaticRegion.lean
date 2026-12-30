/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CartierEntryInstall
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLayoutGather

/-!
# The installed static region of the diagonal verifier and its size

The static region of the diagonal verifier is a static input with three groups of fields filled
in: the orbit tables of the selected summands (`StaticRegionInput.installOrbits`, whose bases are
the bases `orbitLocalJobBase` of the local jobs), the window header and its tables
(`StaticRegionInput.installWindows`) and the pins of the Cartier entry
(`StaticRegionInput.installEntry`). `diagonalStaticRegion` is this input.

`diagonalStaticRegion_fits` bounds the packed region. Given a bound `baseB` on the encoded bases of
the layouts of every summand, the layouts are uniformly bounded: each base has at most
`divisor T.degrees ^ depth` seeds (`length_getD_orbitSeedTable_le`), at most `unionLengthBound`
halo rows (`unionLength_le`) and `2 * 2 ^ T.degrees.headD T.port` received blocks. So if the
header, the tables and these uniform layouts fit in the padding `pad`, then the region has at most
`pad` words, and it ends below the arena. Its words then fit in `w` bits once the arena and the
words that the memory map does not bound fit. The theorem derives the rest: the seeds fit through
their cursors and lane bases, the halo and receive rows through the arena, and the pins of the
entry through the end of its frames.

`diagonalStaticRegion_reserved_le` discharges the padding premise at the base bound
`diagonalBaseLength`. If the layouts, their bases and their halos fit `room` words, the layouts fit
in a quarter of the padding that holds a constant times `room` words, and the header and tables fit
in the rest when each stays within its share, as in `exists_diagonal_padding`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStaticRegion`: the static input with
  the orbit tables, the window header and the Cartier entry installed.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStaticRegion_fits`: the packed
  region has at most `pad` words, and each of them fits in `w` bits.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStaticRegion_reserved_le`: the
  padding holds the header, the tables and the layouts of the region.
-/

public section

universe u₁ u₂

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.ForMathlib.FiniteField.Laurent CartierRow Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i)) [Nonempty I]
  (inp : StaticRegionInput) (Wd : ℕ) (rep : List (List Bool) → I) (checker innerProcessor : Desc)
  (root clockBits padded kBus : ℕ) (startRow : PublicWiring.Row 115 kBus)
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (wV n tV : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
  (origStartRow : List ℕ) (R wc sz low clock mLit : ℕ)
  {ι : Type u₁} {κ : Type u₂} [Fintype ι] [DecidableEq ι] [Field κ] [Finite κ]
  {p₀ a bV c H : ℕ} [Fact p₀.Prime] [CharP κ p₀] [Algebra (ZMod p₀) κ]
  (param : ι ≃ Fin inp.h) (axes : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p₀) κ)
  (u S W Ie Me : ℕ) (V : Module.Basis (Fin bV) (ZMod p₀) (EvaluationField κ p₀ ((p₀ ^ u - 1) * S)))
  (seed : Index ι (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) (sd se U : ℕ → ℕ)

set_option hygiene false in
/-- The bases of the local jobs at a layout number: `orbitLocalJobBase` at the layout bits of the
summand `layoutIndex paths lam`. -/
local notation "bases" => fun lam b => orbitLocalJobBase e scalar fixed rep checker innerProcessor
  Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow
  (VertexIteration.layouts (paths (layoutIndex paths lam))) b

set_option hygiene false in
/-- The static input with the orbit tables and the window header. -/
local notation "installed" =>
  StaticRegionInput.installWindows emit addr sel cmp family alu wV n tV p pc dst
    (StaticRegionInput.installOrbits e scalar fixed inp Wd bases) origStartRow
    (List.length (Cslib.Encoding.delimit (eDesc checker))) R wc sz (T.inputLanes r depth) low
    clock mLit

/-- **The static region of the diagonal verifier.** Install in `inp` the orbit tables of the
selection `fixed` (`StaticRegionInput.installOrbits`), with the base `orbitLocalJobBase` of the
representative `rep` at the layout bits of the summand `layoutIndex paths lam` at layout number
`lam`, then the window header and tables of the program `p` at the program counter `pc`
(`StaticRegionInput.installWindows`, with the header length of `checker` and `T.inputLanes r depth`
lane bits), then the pins of the Cartier entry (`StaticRegionInput.installEntry`). -/
@[expose] noncomputable def diagonalStaticRegion : StaticRegionInput :=
  StaticRegionInput.installEntry installed param axes B u S W Ie Me V seed circuit sd se U

set_option hygiene false in
/-- The static region of the diagonal verifier. -/
local notation "region" => diagonalStaticRegion e scalar fixed inp Wd rep checker innerProcessor
  root clockBits padded kBus startRow emit addr sel cmp family alu wV n tV p pc dst origStartRow R
  wc sz low clock mLit param axes B u S W Ie Me V seed circuit sd se U

set_option hygiene false in
/-- The words that the region reserves when the bases encode in at most `baseB` bits: 95 header
words, the tables, and `2 ^ (depth * T.degrees.length)` layouts of uniformly bounded rows. -/
local notation "reserved" baseB:max => 95 + inp.initTab.length + 2 * inp.stages.length +
  inp.scalars.length + inp.fieldTbl.length + 2 * (region).argTbl.length +
  2 * (region).gateTbl.length + (region).prefBits.length +
  2 * TorusEntryInput.span c Ie Me (Nat.clog 2 a) + 2 * (region).pinsGuess.length +
  2 ^ (depth * T.degrees.length) * (1 + T.outputBases depth k * (4 * baseB +
    2 * divisor T.degrees ^ depth + 3 * unionLengthBound T T.fieldGrowth depth Wd +
    4 * 2 ^ T.degrees.headD T.port + 9))

/-- The packed region has at most `inp.pad` words if the bases of the layouts of every summand
encode in at most `baseB` bits and its header, its tables and its layouts with uniformly bounded
rows fit in `inp.pad`. -/
private theorem length_le {baseB : ℕ}
    (hBase : ∀ idx b, (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor
      Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow (paths idx).layouts
        b)).length ≤ baseB)
    (hPad : reserved baseB ≤ inp.pad) :
    (packStaticRegion (region)).rawWords.length ≤ inp.pad := by
  have sum_bound {n m : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ m) : ∑ i, f i ≤ n * m := by
    simpa using Finset.sum_le_card_nsmul Finset.univ f m fun i _ => h i
  have hBits : (region).pinsBit.length = TorusEntryInput.span c Ie Me (Nat.clog 2 a) :=
    TorusEntryInput.pins_length _
  rw [packStaticRegion_length, hBits]
  refine le_trans (Nat.add_le_add_left (sum_bound (m := T.outputBases depth k *
    (4 * baseB + 2 * divisor T.degrees ^ depth + 3 * unionLengthBound T T.fieldGrowth depth Wd +
      4 * 2 ^ T.degrees.headD T.port + 9)) fun lam => ?_) _) ?_
  · rw [show ∀ m, m + 9 = 7 + (m + 2) from fun _ => by omega,
      Nat.mul_add (T.outputBases depth k), Nat.mul_comm (T.outputBases depth k) 7]
    refine Nat.add_le_add_left (sum_bound fun b => ?_) _
    rw [WordEmitter.length_stream, Bool.toNat_true, Cslib.Encoding.length_delimit]
    have : (eLocalJobBase ((region).baseObjs lam b)).length ≤ baseB :=
      hBase (layoutIndex paths lam) b
    have h1 : ((region).seeds lam b).length ≤ divisor T.degrees ^ depth :=
      (List.length_map ..).trans_le (length_getD_orbitSeedTable_le _ _ fixed b _)
    have h2 : ((region).halos lam b).length ≤ unionLengthBound T T.fieldGrowth depth Wd :=
      List.length_ofFn.trans_le (unionLength_le e L _)
    have h3 : ((region).recvs lam b).length =
        2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port := List.length_ofFn
    omega
  · have e1 : (region).initTab = inp.initTab := rfl
    have e2 : (region).stages = inp.stages := rfl
    have e3 : (region).scalars = inp.scalars := rfl
    have e4 : (region).fieldTbl = inp.fieldTbl := rfl
    have e5 : (region).numLayouts = 2 ^ (depth * T.degrees.length) := rfl
    rw [e1, e2, e3, e4, e5]
    rw [Nat.mul_add, Nat.mul_one] at hPad
    omega

/-- **The size of the static region of the diagonal verifier.** Let the bases `orbitLocalJobBase`
of the layouts of every summand encode in at most `baseB` bits (`hBase`, as in
`exec_admittedColumn`), and let the 95 header words, the tables and the
`2 ^ (depth * T.degrees.length)` layouts fit in the padding `inp.pad` (`hPad`), each layout with
one pointer and, for each of its `T.outputBases depth k` bases, seven words, the tagged base, at
most `divisor T.degrees ^ depth` seeds, at most `unionLengthBound T T.fieldGrowth depth Wd` halo
rows and `2 * 2 ^ T.degrees.headD T.port` received blocks. Let the input level have a position
(`hk`), the lane bases have at most `w` bits (`hLanes`) and the arena of the region fit in `w`
bits, and let these fit as well: the end of the frames of the Cartier entry, the claim width
`digits`, the source address `srcAddr`, the code `oneCode` of the unit, the window words of the
region, the initial registers, the stages and the rows of the two window tables. Let the scalars
and the field table fit once the end of the region does (`hTally`, the form in which
`TallyData.Room.fits` gives them), and let the field table hold at least `2 * (q * q)` words. Then
the packed region has at most `inp.pad` words, and every word of it fits in `w` bits. -/
theorem diagonalStaticRegion_fits {w baseB : ℕ}
    (hBase : ∀ idx b, (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor
      Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow (paths idx).layouts
        b)).length ≤ baseB)
    (hPad : reserved baseB ≤ inp.pad)
    (hk : 0 < k) (hLanes : T.inputLanes r depth ≤ w) (hArena : Fits w (region).arenaBase)
    (hEntry : Fits w ((region).tier3Base + TorusEntryInput.span c Ie Me (Nat.clog 2 a) +
      entryReservation (region).pinsGuess.length (region).sdN (region).uN (region).seU))
    (hTable : 2 * (inp.q * inp.q) ≤ inp.fieldTbl.length)
    (hDigits : Fits w inp.digits) (hSrc : Fits w inp.srcAddr) (hOne : Fits w inp.oneCode)
    (hWin : ∀ x ∈ [(region).winMLit, (region).winPad, (region).winTwoLow, (region).winLitBase,
      (region).winNVal, (region).winHeadLen, (region).winInputs, (region).winGOff,
      (region).winKOff, (region).winZPad, 2 ^ (region).winDSub1, (region).winQBase,
      (region).winQSpan], Fits w x)
    (hInit : ∀ x ∈ inp.initTab, Fits w x) (hStages : ∀ q ∈ inp.stages, Fits w q.1 ∧ Fits w q.2)
    (hTally : Fits w (inp.topPtr + (packStaticRegion (region)).rawWords.length) →
      (∀ x ∈ inp.scalars, Fits w x) ∧ ∀ x ∈ inp.fieldTbl, Fits w x)
    (hArg : ∀ q ∈ (region).argTbl, Fits w q.1 ∧ Fits w q.2)
    (hGate : ∀ q ∈ (region).gateTbl, Fits w q.1 ∧ Fits w q.2) :
    (packStaticRegion (region)).rawWords.length ≤ inp.pad ∧
      ∀ x ∈ (packStaticRegion (region)).rawWords, Fits w x := by
  have hLen := length_le e scalar fixed inp Wd rep checker innerProcessor root clockBits padded
    kBus startRow emit addr sel cmp family alu wV n tV p pc dst origStartRow R wc sz low clock mLit
    param axes B u S W Ie Me V seed circuit sd se U hBase hPad
  set rg := region
  have hBits : rg.pinsBit.length = TorusEntryInput.span c Ie Me (Nat.clog 2 a) :=
    TorusEntryInput.pins_length _
  refine ⟨hLen, ?_⟩
  have hT := hArena.of_le rg.tier3Base_le_arenaBase
  have hB0 : 0 < T.outputBases depth k := hk.trans_le (T.le_outputBases depth k)
  have hOutE : T.outputBases depth k ≤ rg.E :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hE : rg.E ≤ rg.tier3Base := Nat.le_add_left _ _
  have hEnd : Fits w (rg.topPtr + (packStaticRegion rg).rawWords.length) :=
    hT.of_le (((Nat.add_le_add_left hLen _).trans rg.topPtr_add_pad_le_adviceLen).trans
      (rg.adviceLen_le_cABase.trans rg.cABase_le_tier3Base))
  obtain ⟨hScalars, hField⟩ := hTally hEnd
  have hPins := StaticRegionInput.installEntry_pins_fit installed param axes B u S W Ie Me V seed
    circuit sd se U (show Fits w (rg.tier3Base + _) by fits)
  refine packStaticRegion_mem_fits rg hEnd hArena (by rw [hBits]; exact hEntry) (hEnd.of_le ?_)
    hB0 (hT.of_le ?_) hDigits hSrc
    (((Nat.sub_le _ _).trans hLanes).trans_lt Nat.lt_two_pow_self) hOne hWin hInit hStages hScalars
    hField hArg hGate hPins.1 hPins.2 (fun lam b q hq => ?_)
    (StaticRegionInput.installOrbits_halos_fit e scalar fixed (baseObjs := bases) hArena)
    (fun lam b q hq => ?_)
  · have := rg.table_end
    have hq : 2 * (inp.q * inp.q) ≤ rg.fieldTbl.length := hTable
    change rg.scanBase + rg.scalars.length + 2 * (inp.q * inp.q) ≤ _
    omega
  · have := Nat.le_mul_of_pos_left rg.qDir (hB0.trans_le hOutE)
    simp only [DiagonalLayout.tier3Base, DiagonalLayout.startBase, DiagonalLayout.widthBase,
      DiagonalLayout.guardBits, guardBitCount, DiagonalLayout.E] at this ⊢
    omega
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    refine ⟨hT.of_le ((((cursor_lt_of_mem_getD_orbitSeedTable _ _ fixed hs).le.trans
      (T.le_outputBases depth k)).trans hOutE).trans hE), ?_⟩
    have h := BitString.lsbValue_lt s.laneBase
    rw [length_laneBase_of_mem_getD_orbitSeedTable _ _ fixed hs] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) hLanes)
  · obtain ⟨side, rfl⟩ := List.mem_ofFn.mp hq
    have h := levelArcEntry_bounds (F (layoutIndex paths lam)) b side
    exact ⟨hT.of_le (((Nat.le_add_right _ _).trans h.1).trans hE),
      hT.of_le ((h.2.le.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_of_lt b.isLt)
        (Nat.two_pow_pos _)))).trans hE)⟩

/-- **The padding holds the static region.** Let the layouts, output bases, base bounds
`diagonalBaseLength` and halo bounds fit `room` words (`hTables`; `DiagonalRecordBounds.tables`
gives it at `room = (wc + 1) * n`), and let a quarter of the padding hold
`4 * ((2 ^ T.degrees.headD T.port + 20) * room)` words (`hQuarter`; `exists_diagonal_padding` gives
it at `room = (top + 1) ^ 2`). Let the rest of the padding hold the fixed header of `95` words,
`rV` initial registers, `2 * (depth * T.degrees.length)` stage words, the `card` scalars and their
field table, `4 * (wc + 1)` window table words, the window prefix budget `pref` and `6 * budget`
(`hHeader`, the second property of `exists_diagonal_padding`). If each part of the region stays
within its share (the initial registers, the stages, the scalars and the field table, the pin bits
and the guessed pins, the window prefix and, through
`Nat.clog 2 (inp.adviceLen + tV) - 1 ≤ wc + 1`, the two window tables) and `0 < k`, then the
region's reservation, the `hPad` premise of `diagonalStaticRegion_fits` at the base bound
`diagonalBaseLength`, fits in `inp.pad`. -/
theorem diagonalStaticRegion_reserved_le {wb hdrBound room budget pref : ℕ}
    (hTables : 2 ^ (depth * T.degrees.length) * T.outputBases depth k *
      (diagonalBaseLength T depth Wd wb root clockBits padded inp.qDir wc hdrBound +
        unionLengthBound T T.fieldGrowth depth Wd) ≤ room) (hk : 0 < k)
    (hQuarter : 4 * ((2 ^ T.degrees.headD T.port + 20) * room) ≤ inp.pad / 4)
    (hHeader : 95 + rV + 2 * (depth * T.degrees.length) + card + (2 * card * card + card) +
      4 * (wc + 1) + pref + 6 * budget + inp.pad / 4 ≤ inp.pad)
    (hInit : inp.initTab.length ≤ rV) (hStages : inp.stages.length ≤ depth * T.degrees.length)
    (hScalars : inp.scalars.length ≤ card + budget)
    (hField : inp.fieldTbl.length ≤ CompressorFieldTally.tableSize card + budget)
    (hSpan : TorusEntryInput.span c Ie Me (Nat.clog 2 a) ≤ budget)
    (hGuess : (region).pinsGuess.length ≤ budget) (hPref : (region).prefBits.length ≤ pref)
    (hClog : Nat.clog 2 (inp.adviceLen + tV) - 1 ≤ wc + 1) :
    reserved (diagonalBaseLength T depth Wd wb root clockBits padded inp.qDir wc hdrBound) ≤
      inp.pad := by
  have hd : divisor T.degrees ^ depth ≤
      diagonalBaseLength T depth Wd wb root clockBits padded inp.qDir wc hdrBound := by
    have := Nat.le_mul_of_pos_right (divisor T.degrees ^ depth)
      (by omega : 0 < 2 * (2 * (wc + 1) + 1 + (wc + 1)) + 1)
    unfold diagonalBaseLength
    omega
  set lay := 2 ^ (depth * T.degrees.length)
  set outB := T.outputBases depth k
  set base := diagonalBaseLength T depth Wd wb root clockBits padded inp.qDir wc hdrBound
  set halo := unionLengthBound T T.fieldGrowth depth Wd
  set d := divisor T.degrees ^ depth
  set g := 2 ^ T.degrees.headD T.port
  -- The layouts, their bases and their seeds are each at most `room`, through the record tables.
  have hO : 0 < outB := hk.trans_le (T.le_outputBases depth k)
  have hX : lay * outB * base + lay * outB * halo ≤ room :=
    (Nat.mul_add (lay * outB) base halo).symm.trans_le hTables
  have h1 : lay * outB ≤ room :=
    (Nat.le_mul_of_pos_right _ ((Nat.pow_pos (divisor_pos _)).trans_le hd)).trans
      ((Nat.le_add_right ..).trans hX)
  have h2 := Nat.mul_le_mul_left (4 * g + 9) h1
  have h3 := (Nat.mul_le_mul_left (lay * outB) hd).trans ((Nat.le_add_right ..).trans hX)
  have hTab : lay * (1 + outB * (4 * base + 2 * d + 3 * halo + 4 * g + 9)) ≤ inp.pad / 4 := by
    calc _ = lay + 4 * (lay * outB * base) + 2 * (lay * outB * d) + 3 * (lay * outB * halo) +
          (4 * g + 9) * (lay * outB) := by ring
      _ ≤ room + 4 * room + 2 * room + 3 * room + (4 * g + 9) * room := by
        have := (Nat.le_mul_of_pos_right lay hO).trans h1
        omega
      _ ≤ inp.pad / 4 := le_trans (by nlinarith) hQuarter
  -- The two window tables have `Nat.clog 2 (inp.adviceLen + tV) - 1 ≤ wc + 1` rows each.
  obtain ⟨hArg, hGate⟩ := windowTables_length emit addr sel cmp family alu wV n tV p pc dst
    inp.adviceLen
  have hArg' : (region).argTbl.length ≤ wc + 1 := hArg.trans_le hClog
  have hGate' : (region).gateTbl.length ≤ wc + 1 := hGate.trans_le hClog
  rw [CompressorFieldTally.tableSize, ← Nat.mul_assoc] at hField
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
