/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.WordRAM.Trace.ProgramTapeWords
import CslibFrontier.Computability.WordRAM.Realization.Program
import Mathlib.Data.List.GetD

/-!
# The loaded program of a physical clock bucket

The private job of a physical clock bucket at cursor zero is a word list: the input words of
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.inputWords` (the header, the four
port words, the fixed word and the issued values), followed by the public program, four words per
instruction
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch.ProgramTape.words`).
The header is the register image
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketVerifier.initial` of the bucket verifier.

This file runs the bucket verifier on that list. A fixed loader copies the header words into the
verifier's registers, the verifier
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketVerifier.code` runs, and the program halts
with its verdict: the tensor coefficient of the physical clock at the bucket. The loaded memory
holds every port bit, fixed bit, issued bit and program record at the address the verifier
reads. The program halts within the step budget `ticks`, an explicit expression in the bucket's
dimensions. The step budget `ticks` is at most
`3757 + 1375 * ((r + 2) * inputPortSize h low r k w)`: linear in the bits of one port for a fixed
register arity `r`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.instructionArea`: the program
  records, right after the issued values.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.processor`: the loader followed
  by the bucket verifier.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.ticks`: a step budget for
  `processor` on a bucket job.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.processor_exec`: on the input
  words of a bucket job followed by its program, `processor` halts within `ticks` steps with the
  tensor coefficient of the physical clock.
* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.ticks_le`: `ticks` is at most
  `3757 + 1375 * ((r + 2) * inputPortSize h low r k w)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket

open Layers Clock Chronological.Fetch

/-- The program records of a bucket job with `clipped` issued values and `count` instructions:
four words per instruction, right after the issued values. -/
@[expose] def instructionArea (h low r k w clipped count : ℕ) : ProgramTape.Layout :=
  ⟨inputClip h low r k w + clipped * w, count⟩

/-- A step budget for `processor` on a bucket job at lane `l` with `t` clock ticks: loading the
header into the registers, the clock of `BucketVerifier.exec`, and the final halt. -/
@[expose] def ticks {h : ℕ} (l : Lane h) (low t r k w : ℕ) : ℕ :=
  let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let rows := min (2 ^ low) (2 ^ (h + low) - t - l.val * 2 ^ low)
  let column := 88 * k + 11 * (w + 1) + 185 + ((r + 2) * (8 + (22 * k + 78) + 262 + 6) + 2)
  let event := 88 * k + 11 * (w + 1) + 185 + (16 * EventOutput.probeWidth w + 75)
  let chron := (2 ^ low * (28 + (column + 2) + 528 + 6) + 2) +
    (2 ^ low * (28 + (event + 2) + 235 + 6) + 2) + 1
  let cost := 55 * inputPortSize h low r k w + 11 * (h * width) +
    23 * (2 ^ low * ((w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1))) +
    30 * (rows * Clock.tickWidth r k w) +
    ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 124) + 14 + chron + 1
  2 * BucketVerifier.registers + 5 +
    (cost + (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 22 * k + 12) + 1) + 1

/-- For a fixed register arity `r`, the budget `ticks` is linear in the bits of one port: at most
`3757 + 1375 * ((r + 2) * inputPortSize h low r k w)`. -/
theorem ticks_le {h : ℕ} (l : Lane h) (low t r k w : ℕ) :
    ticks l low t r k w ≤ 3757 + 1375 * ((r + 2) * inputPortSize h low r k w) := by
  have hReg : BucketVerifier.registers = 1859 := rfl
  unfold ticks
  dsimp only
  rw [hReg]
  set D := inputPortSize h low r k w
  set W := Clock.tickWidth r k w + Clock.memoryWidth h low w with hW
  set S := 2 ^ low
  set rows := min S (2 ^ (h + low) - t - l.val * S)
  have hRow : S * W ≤ D :=
    Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right ..))
  have hCarry : h * W ≤ D := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have hCount : ComparatorLoop.Count h low * W ≤ D := Nat.mul_le_mul_right W
    ((Nat.mul_le_mul_right S (Nat.le_add_right _ 1)).trans (Nat.le_add_right ..))
  have hW1 : 1 ≤ W := by rw [hW, Clock.tickWidth]; omega
  have hK : k ≤ W := (Nat.le_mul_of_pos_left k (show 0 < r + 2 by omega)).trans (by grind)
  have hTick : Clock.tickWidth r k w ≤ W := Nat.le_add_right ..
  have hDepth : w + 1 + (h + low) ≤ W := by rw [hW, Clock.memoryWidth]; omega
  have hSuffix : (w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1) ≤ W := by
    rw [hW, Clock.memoryWidth, Memory.fields]; omega
  have hProbe : EventOutput.probeWidth w ≤ W := by grind
  have charge {n cost : ℕ} (factor : ℕ) (hn : n * W ≤ D) (hc : cost ≤ factor * W) :
      n * cost ≤ factor * D :=
    (Nat.mul_le_mul_left _ hc).trans ((Nat.mul_left_comm ..).trans_le (Nat.mul_le_mul_left _ hn))
  have hRows : rows * Clock.tickWidth r k w ≤ D :=
    (Nat.mul_le_mul (Nat.min_le_left ..) hTick).trans hRow
  have hCompare := charge (n := ComparatorLoop.Count h low)
    (cost := 14 * (w + 1 + (h + low)) + 11 * W + 124) 149 hCount (by omega)
  have hRegs := Nat.mul_le_mul_left (r + 2)
    (charge (n := S) (cost := 8 + (22 * k + 78) + 262 + 6) 376 hRow (by omega))
  have hColumn := charge (n := S) (cost := 88 * k + 11 * (w + 1) + 751) 850 hRow (by omega)
  have hEvent := charge (n := S)
    (cost := 28 + ((88 * k + 11 * (w + 1) + 185 + (16 * EventOutput.probeWidth w + 75)) + 2) +
      235 + 6) 646 hRow (by omega)
  have hMemory := charge (n := S) (cost := 22 * (w + 1) + 33 * w + 157) 212 hRow (by omega)
  have hSuffixRows := charge (n := S)
    (cost := (w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1)) 1 hRow (by omega)
  have hKD : k ≤ D := hK.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hRow)
  have hRD : 2 * D ≤ (r + 2) * D := Nat.mul_le_mul_right _ (by omega)
  linarith

private abbrev bank : Fin BucketVerifier.registers → Fin (BucketVerifier.registers + 2) :=
  Fin.castAdd 2

/-- The processor of a bucket job: load the first `BucketVerifier.registers` input words into the
registers of the bucket verifier, run it, and halt with its verdict. -/
def processor : WordRAM.Program .exact (BucketVerifier.registers + 2) :=
  (Code.seq (Realization.inputPrefix (Fin.natAdd _ (0 : Fin 2)) (Fin.natAdd _ 1) bank)
    (BucketVerifier.code.rename bank)).program (bank BucketVerifier.verdict)

/-- The header words are the first input words. -/
private theorem inputWords_getD {h low r k w : ℕ} (head : Fin BucketVerifier.registers → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (post : List ℕ) (i : Fin BucketVerifier.registers) :
    (inputWords head v arcs covers start slice bits ++ post).getD i.val 0 = head i := by
  rw [inputWords, rawFrame_words, List.append_nil, List.append_assoc,
    List.getD_append _ _ _ _ (List.length_ofFn ▸ i.isLt),
    List.getD_eq_getElem _ _ (List.length_ofFn ▸ i.isLt), List.getElem_ofFn]

/-- The registers of `BucketVerifier.initial` do not depend on the memory. -/
private theorem initial_regs {h w : ℕ} (program : ProgramTape.Layout) (v : Position h)
    (low t r k base fixedAt tape : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (mem mem' : ℕ → ℕ) (inner : Data 262) (columns : Data 528) (events : Data 235)
    (scratch : Data 79) :
    (BucketVerifier.initial program v low t r k base fixedAt tape advice mem inner columns events
      scratch).regs = (BucketVerifier.initial program v low t r k base fixedAt tape advice mem'
      inner columns events scratch).regs := by
  have sweep (x x' : Data 193) (hx : x.regs = x'.regs) :
      (Chronological.Geometry.successorInput r k w x inner).regs =
        (Chronological.Geometry.successorInput r k w x' inner).regs := by
    obtain ⟨xr, xm⟩ := x
    obtain ⟨xr', xm'⟩ := x'
    cases hx
    unfold Chronological.Geometry.successorInput
    refine Chronological.AllColumns.initial_regs_congr (s := 256) r k ?_ inner
    rfl
  simp only [BucketVerifier.initial, Data.banks, Chronological.OffsetSweep.initial,
    sweep (Chronological.Geometry.initial program _ 0 r k w mem)
      (Chronological.Geometry.initial program _ 0 r k w mem') rfl,
    SortedMemoryBucket.initial_regs _ _ _ _ _ _ mem mem']
  rfl

/-- The loaded memory of a bucket job holds the four ports at the addresses of the relay scan, the
fixed word, the issued values and the program records, as `BucketVerifier.exec` reads them. -/
private theorem loaded_reads {q h low t r k w : ℕ} (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (start : PublicWiring.Row r k) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (head : Fin BucketVerifier.registers → ℕ) (bits : Arc h → Port h low r k w → Bool) :
    let slice := Clock.bucketAdvice h low t advice v.2
    let words := inputWords head v arcs covers start slice bits ++ ProgramTape.words p
    let mem := (Data.init words : Data q).mem
    let P := RelayScan.physical v.1 low (Clock.tickWidth r k w + Clock.memoryWidth h low w)
      inputBase
    ProgramTape.Image (instructionArea h low r k w slice.length p.length) p mem ∧
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (bits (v, b) s).toNat) ∧
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (bits (incoming v b) s).toNat) ∧
    (∀ j : Fin ((r + 2) * k + (w + 1)),
      mem (inputFixed h low r k w + j.val) = (BucketLiterals.fixedWord w start j).toNat) ∧
    ∀ i : Fin slice.length, ∀ j : Fin w, mem (inputClip h low r k w + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat := by
  intro slice words mem P
  have port (i : Fin 4) (s : Port h low r k w) :
      mem (inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal s) =
        (bits (packetArc v i) s).toNat :=
    inputWords_port head v arcs covers start slice bits _ i s
  refine ⟨?_, fun b s => ?_, fun b s => ?_, inputWords_fixed head v arcs covers start slice bits _,
    inputWords_clipped head v arcs covers start slice bits _⟩
  · have image := ProgramTape.image_init (s := q) (inputWords head v arcs covers start slice bits) p
    rwa [inputWords_length head v arcs covers start slice bits] at image
  · cases b
    · exact port 0 s
    · exact port 1 s
  · cases b
    · exact port 2 s
    · exact port 3 s

/-- **The loaded bucket program computes the tensor coefficient.** Let `v` be a bucket at cursor
zero, let the advice rows be numbered in order, and let the advice and the `t` clock ticks
together take at most the `2 ^ (h + low)` rows of the clock (`cover`). The input of the job is
`inputWords` with the registers of `BucketVerifier.initial` as header, followed by the records of
the program `p`. If the address `inputFixed + 2 * (h + low)` (after the header, the four ports
and `2 * (h + low)` scan cells), one past the input length, `r + 2`, `2 ^ k` and the arithmetic
budget fit a word of `m` bits, and `h + low ≤ m`, then `processor` halts within
`ticks v.2 low t r k w` steps with the physical tensor coefficient at `v`. -/
theorem processor_exec {h low t r k w m : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (inner : Data 262) (columns : Data 528)
    (events : Data 235) (scratch : Data 79) (bits : Arc h → Port h low r k w → Bool) :
    let slice := Clock.bucketAdvice h low t advice v.2
    let head := (BucketVerifier.initial (instructionArea h low r k w slice.length p.length) v low
      t r k inputBase (inputFixed h low r k w) (inputClip h low r k w) advice (fun _ => 0) inner
      columns events scratch).regs
    let words := inputWords head v arcs covers start slice bits ++ ProgramTape.words p
    Fits m (inputFixed h low r k w + 2 * (h + low)) → h + low ≤ m → Fits m (words.length + 1) →
    Fits m (r + 2) → Fits m (2 ^ k) → Fits m (Chronological.Arithmetic.budget w) →
    ∃ s ≤ ticks v.2 low t r k w, Executes m processor (.init words)
      ((physicalNetwork (literals h low t advice) (Clock.length_literals advice cover) cmp control
        alu p start BucketTerminal.haltOne).tensor v bits) s := by
  intro slice head words room time size rFit kFit wide
  let payload := inputWords head v arcs covers start slice bits
  have payloadEnd : payload.length + 1 = inputClip h low r k w + slice.length * w :=
    inputWords_length head v arcs covers start slice bits
  have wordsEnd : words.length + 1 = inputClip h low r k w + slice.length * w + 4 * p.length := by
    change (payload ++ ProgramTape.words p).length + 1 = _
    rw [List.length_append, ProgramTape.words_length]
    omega
  obtain ⟨image, ho, hi, fixed, clipped⟩ := loaded_reads (q := BucketVerifier.registers) (t := t)
    v advice p start arcs covers head bits
  have run := BucketVerifier.exec v hv advice cover dense cmp control alu p start
    (instructionArea h low r k w slice.length p.length) (inputFixed h low r k w)
    (inputClip h low r k w) (Data.init words : Data BucketVerifier.registers).mem inner columns
    events scratch bits room time (size.of_le (by dsimp only [inputClip] at wordsEnd; omega))
    (size.of_le (show inputClip h low r k w + slice.length * w ≤ _ by omega)) rFit kFit wide
    (fun pc hpc => size.of_le (by dsimp only [instructionArea] at hpc ⊢; omega)) image ho hi
    fixed clipped
  obtain ⟨y, hy, -, -, value⟩ := run
  have hRegs (i : Fin BucketVerifier.registers) :
      (BucketVerifier.initial (instructionArea h low r k w slice.length p.length) v low t r k
        inputBase (inputFixed h low r k w) (inputClip h low r k w) advice
        (Data.init words : Data BucketVerifier.registers).mem inner columns events
        scratch).regs i = words.getD i.val 0 :=
    (congrFun (initial_regs _ v low t r k _ _ _ advice _ (fun _ => 0) inner columns events scratch)
      i).trans (inputWords_getD head v arcs covers start slice bits _ i).symm
  have hLength : BucketVerifier.registers ≤ words.length := by
    dsimp only [inputClip, inputFixed, inputBase] at wordsEnd
    omega
  obtain ⟨out, ⟨steps, hs, hr⟩, view⟩ := hy.inputPrefix_seq_rename words hLength size hRegs rfl
  have hv' : out.regs (bank BucketVerifier.verdict) = y.regs BucketVerifier.verdict :=
    congrFun (congrArg Data.regs view) BucketVerifier.verdict
  have hpre : (literals h low t advice).length = 2 ^ (h + low) - t := by
    have := Clock.length_literals advice cover
    omega
  refine ⟨steps + 1, ?_, value ▸ hv' ▸ hr.executes (bank BucketVerifier.verdict)⟩
  rw [hpre] at hs
  exact Nat.add_le_add_right hs 1

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket
