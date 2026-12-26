/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgram
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine

/-!
# One fixed machine evaluates the bucket factors of the physical clock

At cursor zero, the tensor of the physical clock
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock.physicalNetwork`) at a position is the
value that the loaded bucket program
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.processor` computes from the
bucket's input words
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.processor_exec`). This file
turns that program into a single multitape machine that evaluates every cursor-zero bucket. The
bucket factors are among the old factors that a local job checks with its owner verdict, hence
the names; `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.VerifiesOldRelay` is the counterpart for
the relay factors away from cursor zero.

A local job does not hold the four port words of a bucket on their own: they are slices of a
longer private tape that the job guesses, its history tape. The machine therefore reads the
raw frame `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.historyRawFrame`,
whose four port references are slices of that tape, together with the tape itself. The frame's
header is the register image of
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketVerifier.initial`, its public tape holds
the fixed word and the issued values, and its claim is the program, four words per instruction.
When the four slices hold the port bits of the arcs at the position, the frame expands to the
bucket's input words followed by its program. The framed private clock
`Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock` then
simulates the loaded program within `n ^ 20` steps, once the words fit the word width, the
expanded frame, the program's step budget and the history tape are at most `n ^ 2`, and the word
width is below `n`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.historyRawFrame`: the raw frame
  of a bucket job whose four port references are slices of a history tape.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.VerifiesOldBucket`: a machine evaluates the
  bucket factors at every cursor-zero position on requests over history tapes.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.historyRawFrame_length`: the
  expanded frame has the length of the bucket's input words followed by its program.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.exists_verifiesOldBucket`: one fixed machine
  evaluates the bucket factors at every cursor-zero position.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket

open Layers Clock Chronological.Fetch
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The raw frame of a bucket job whose four port references are the slices `cut` of a history
tape of `hidden` bits: the header `head`, the fixed word of `start` and the issued values `slice`
on the public tape, and the program `p`, four words per instruction, as the claim. -/
@[expose] def historyRawFrame {r k w hidden : ℕ} (h low : ℕ)
    (head : Fin BucketVerifier.registers → ℕ) (start : PublicWiring.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) : RawFrame :=
  rawFrame (List.ofFn head) (packetRefs fun i => .hidden (cut i))
    (publicTape (BucketLiterals.fixedWord w start) slice) (ProgramTape.words p)

/-- If the four slices of the history tape hold the port bits of the arcs at `v`, the frame
expands to the bucket's input words followed by its program. -/
private theorem historyRawFrame_words {h low r k w hidden : ℕ}
    (head : Fin BucketVerifier.registers → ℕ) (v : Position h) (start : PublicWiring.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden)
    (bits : Arc h → Port h low r k w → Bool)
    (hCut : ∀ i j, BitString.sliceBits tape (cut i).start (inputPortSize h low r k w) j =
      bits (packetArc v i) ((SlotDirection.ordinalEquiv h low _).symm j))
    (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs) :
    frameWords (historyRawFrame h low head start slice p cut, List.ofFn tape) =
      inputWords head v arcs covers start slice bits ++ ProgramTape.words p := by
  rw [historyRawFrame, rawFrame_words, inputWords, rawFrame_words, List.append_nil]
  let pub := publicTape (BucketLiterals.fixedWord w start) slice
  let localRefs := packetRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) fun i => .hidden (cut i)
  let originalRefs := packetRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) (arcRefs (portBits := inputPortSize h low r k w) v arcs covers)
  have hRefs (i : Fin 4) :
      FieldRef.read pub tape (localRefs.port i) =
        FieldRef.read pub (arcTape arcs bits) (originalRefs.port i) := by
    funext j
    exact (hCut i j).trans (read_arcRefs v arcs covers pub bits i j).symm
  change List.ofFn head ++ packetWords localRefs pub tape ++ ProgramTape.words p =
    List.ofFn head ++ packetWords originalRefs pub (arcTape arcs bits) ++ ProgramTape.words p
  simp only [packetWords, hRefs]
  rfl

/-- The expanded frame has the length of the bucket's input words followed by its program,
whatever the history tape holds: one past its length is the address after the last program
word. -/
theorem historyRawFrame_length {r k w hidden : ℕ} (h low : ℕ)
    (head : Fin BucketVerifier.registers → ℕ) (start : PublicWiring.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (tape : BitString hidden) :
    (frameWords (historyRawFrame h low head start slice p cut, List.ofFn tape)).length + 1 =
      inputClip h low r k w + slice.length * w + 4 * p.length := by
  rw [historyRawFrame, rawFrame_words]
  simp only [packetWords, List.length_append, List.length_ofFn, ProgramTape.words_length]
  dsimp only [inputClip, inputFixed, inputBase]
  omega

/-- A word width that holds the input length, the header and the program fields holds every
input word of the bucket job. -/
private theorem inputWords_program_fits {h low r k w m : ℕ}
    (head : Fin BucketVerifier.registers → ℕ) (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (start : PublicWiring.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bits : Arc h → Port h low r k w → Bool)
    (p : List (Jobs.Instruction .exact r))
    (hEnd : Fits m ((inputWords head v arcs covers start slice bits ++
      ProgramTape.words p).length + 1))
    (hHead : ∀ i, Fits m (head i)) (hFields : ∀ ins ∈ p, FitsFields m (fields (some ins))) :
    InputFits m (inputWords head v arcs covers start slice bits ++ ProgramTape.words p) := by
  rw [List.length_append, ProgramTape.words_length] at hEnd
  have hPayload := inputWords_fits head v arcs covers start slice bits (hEnd.of_le (by omega))
    hHead
  have hProgram := ProgramTape.words_fit p (hEnd.of_le (by omega)) hFields
  refine ⟨hEnd.of_le ?_, fun n hn => (List.mem_append.mp hn).elim (hPayload.2 n) (hProgram.2 n)⟩
  rw [List.length_append, ProgramTape.words_length]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.Chronological.Fetch
open Butterfly.PhysicalBucket
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Turing Turing.MultiTapeTM

/-- `tm` evaluates the bucket factors of the physical clock from `threshold` on. These are the
bucket factors among the old factors that a local job checks with its owner verdict. Let `v` be
a position at cursor zero, let the advice rows be numbered in order and, with the `t` clock
ticks, take at most the `2 ^ (h + low)` rows of the clock, and let the four slices `cut` of the
history tape `history` hold the port bits `bits` of the arcs at `v`. The request is the word
width `m`, the step budget `ticks v.2 low t r k w` and the history frame whose header is the
register image of `BucketVerifier.initial`. Let the address `inputFixed + 2 * (h + low)`, one
past the expanded frame's length, every header word, `r + 2`, `2 ^ k`, the arithmetic budget and
every program field fit in `m` bits, and let `h + low ≤ m`. Let the expanded frame's length, the
step budget and the history tape's length be at most `n ^ 2`, and let `m < n`. Then `tm`, run for
`n ^ 20` steps on the request, halts and outputs the encoding of the clock's tensor at `v`. -/
@[expose] def VerifiesOldBucket {tapes : ℕ} {Q : Type} (threshold : ℕ)
    (tm : MultiTapeTM tapes Bool Q) : Prop :=
  ∀ {h low t r k w m hidden : ℕ} (n : ℕ) (v : Position h) (_ : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cover : advice.length + t ≤ 2 ^ (h + low))
    (_ : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k)
    (inner : Data 262) (columns : Data 528) (events : Data 235) (scratch : Data 79)
    (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (history : BitString hidden)
    (_ : ∀ i j, BitString.sliceBits history (cut i).start (inputPortSize h low r k w) j =
      bits (packetArc v i) ((SlotDirection.ordinalEquiv h low _).symm j)),
    let slice := Clock.bucketAdvice h low t advice v.2
    let head := (BucketVerifier.initial (instructionArea h low r k w slice.length p.length) v
      low t r k inputBase (inputFixed h low r k w) (inputClip h low r k w) advice (fun _ => 0)
      inner columns events scratch).regs
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
    let T := ticks v.2 low t r k w
    threshold ≤ n → Fits m (inputFixed h low r k w + 2 * (h + low)) → h + low ≤ m →
    Fits m ((frameWords frame).length + 1) →
    (∀ i, Fits m (head i)) → Fits m (r + 2) → Fits m (2 ^ k) →
    Fits m (Chronological.Arithmetic.budget w) →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    (frameWords frame).length ≤ n ^ 2 → T ≤ n ^ 2 → m + 1 ≤ n → hidden ≤ n ^ 2 →
    let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
    last.Halted ∧ last.output = encNat
      ((physicalNetwork (literals h low t advice) (Clock.length_literals advice cover) cmp
        control alu p start BucketTerminal.haltOne).tensor v bits)

/-- **One fixed machine evaluates the bucket factors at every cursor-zero position of the
physical clock.** It expands the history frame, runs the loaded bucket program
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PhysicalBucket.processor` and is simulated by
the framed private clock. -/
theorem exists_verifiesOldBucket :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM tapes Bool Q),
      VerifiesOldBucket threshold tm := by
  obtain ⟨n₀, tapes, Q, finite, tm, machine⟩ :=
    Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock
      processor framedInput frameWords frameCost
      (frameWords_inO.mono_le (fun _ => Nat.le_add_left _ _) fun _ => le_rfl)
  refine ⟨n₀, tapes, Q, finite, tm, ?_⟩
  intro h low t r k w m hidden n v hv cmp control alu p advice cover dense start
    inner columns events scratch bits cut history hCut slice head frame T
    hThreshold hRoom hTime hEnd hHead hRows hTwo hArith hFields hCells hTicks hWidth hHistory
  let arcs := List.ofFn (packetArc v)
  have covers (i : Fin 4) : packetArc v i ∈ arcs := List.mem_ofFn.mpr ⟨i, rfl⟩
  let words := inputWords head v arcs covers start slice bits ++ ProgramTape.words p
  have heq : frameWords frame = words :=
    historyRawFrame_words head v start slice p cut history bits hCut arcs covers
  have hEnd' : Fits m (words.length + 1) := heq ▸ hEnd
  have hFits : InputFits m words :=
    inputWords_program_fits head v arcs covers start slice bits p hEnd' hHead hFields
  obtain ⟨s, hs, execution⟩ := processor_exec v hv advice cover dense cmp control alu p start
    arcs covers inner columns events scratch bits hRoom hTime hEnd' hRows hTwo hArith
  have three : 3 ≤ n := by
    by_contra small
    have : m ≤ 1 := by omega
    unfold Fits at hRows
    interval_cases m <;> omega
  have hLength : (frameWords frame).length + 1 =
      inputClip h low r k w + slice.length * w + 4 * p.length :=
    historyRawFrame_length h low head start slice p cut history
  have hProgram := ProgramTape.words_fit p (hEnd.of_le (by omega)) hFields
  have hSetup : (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 :=
    rawFrame_preparation_le (List.ofFn head) (ProgramTape.words p) _ _ history three
      (by omega) hTicks hHistory hCells (List.forall_mem_ofFn_iff.mpr hHead) hProgram.2
  exact machine n m T frame _ hThreshold (heq.symm ▸ hFits) ⟨s, hs, heq.symm ▸ execution⟩
    hCells hTicks hWidth hSetup

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
