/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Loop
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowBounds

/-!
# Word sizes of the window header and the entry pins

`packStaticRegion_mem_fits` shows that every word of the static region of the diagonal verifier
fits in `w` bits, given bounds on the words it packs. This file proves the bounds on the window
header, its two tables and the two pin tables from the sizes of the objects they describe.

* The window header `freeWindowConfig` and its two tables `windowArgTable` and `windowGateTable`
  describe the augmented DAG of the empty advice slice. Their words are at most the vertex count
  of the checker graph of `augmentedGraphCircuit`, the number of rows `2 ^ (hLanes + low)` of the
  local verifier, the end of the query literals, the literal count and the header length. The
  vertex count also bounds the advice sorter, which sorts `2 ^ Nat.clog 2 (L + t)` records.
* The table words of each pin of `TorusEntryInput.pins` are at most the ends of the source row,
  the target row and the exponent words they read, and the widths `I`, `M` and `A` of the shared
  words.
* The table words of each pin of the packed Cartier entry are at most `3` and the end of the
  caller prefix.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowTables_fit`: the number of records of
  the advice sorter and the row sums of both window tables fit.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.freeWindowConfig_words_fit`: the words of
  `freeWindowConfig` other than the five passed-through words, the advice length and `dSub1`, and
  the row sums of both window tables, fit.
* `Cslib.Circuits.Arithmetic.ParseTable.TorusEntryInput.pins_fit`: both table words of every bit
  pin of the caller prefix fit.
* `Cslib.Circuits.Arithmetic.ParseTable.TorusEntryAddresses.nativePins_fit`: both table words of
  every pin of the packed native entry fit.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM

namespace NativeLocalJob

open Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (dst : Fin 23)

/-- The advice sorter of `augmentedGraphCircuit` sorts `2 ^ d` records for
`d = Nat.clog 2 (L + t)`, so the circuit has at least `2 ^ d - 1` gates. -/
private theorem pow_clog_le_size (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits r (w + 1) n t) :
    2 ^ Nat.clog 2 (advice.length + t) ≤
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit).size + 1 := by
  rw [size_augmentedGraphCircuit]
  simp only [graphCircuit, EventOutput.checkMemory, Circuit.size_comp, Circuit.size_append,
    Probe.size_adviceTraceCheck, Probe.traceCheck]
  set d := Nat.clog 2 (advice.length + t)
  have h4 := Circuits.Boolean.four_mul_size_bitonicSortCircuit
    (Fin.castAdd ((w + 1 + 1 + ((w + 1) + (w + 1))) + 1) : Fin (w + 1 + 1 + d) → _) d true
  rw [ite_eq_right (by omega)] at h4
  generalize (Circuits.Boolean.bitonicSortCircuit
    (Fin.castAdd ((w + 1 + 1 + ((w + 1) + (w + 1))) + 1) : Fin (w + 1 + 1 + d) → _) d true).size
    = B at h4 ⊢
  have hB : 2 ^ d ≤ B + 1 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp only [h0, pow_zero]
      omega
    · have h1 : 1 ≤ d * (d + 1) := Nat.mul_pos h0 (Nat.succ_pos d)
      have h2 := Nat.mul_le_mul_right (2 ^ d * (6 * (w + 1 + 1 + d) +
        6 * (w + 1 + 1 + d + (w + 1 + 1 + (w + 1 + (w + 1)) + 1)) + 2)) h1
      rw [one_mul, ← Nat.mul_assoc] at h2
      have h3 := Nat.mul_le_mul_left (2 ^ d) (show 4 ≤ 6 * (w + 1 + 1 + d) +
        6 * (w + 1 + 1 + d + (w + 1 + 1 + (w + 1 + (w + 1)) + 1)) + 2 by omega)
      omega
  omega

/-- The checker graph of `augmentedGraphCircuit` has as vertices its inputs, its gates, at least
one output and the consumers of its wires. -/
private theorem checkerVertexCount_eq (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits r (w + 1) n t) :
    ∃ o, PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) =
      augmentedInputWidth r (w + 1) n t s.pc +
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit).size +
        (o + 1) + (PairSweep.orderedConsumers
          (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length :=
  ⟨_, rfl⟩

/-- **Rows of the window tables.** Take registers `s`, advice of length `L` and the circuit
`C := augmentedGraphCircuit … s advice …`. If the vertex count of the checker graph of `C` fits `wc`
bits, then so do the number `2 ^ Nat.clog 2 (L + t)` of records that the advice sorter of `C` sorts
and the sum of the two entries of every row of `windowArgTable` and `windowGateTable`. -/
theorem windowTables_fit (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits r (w + 1) n t) {wc : ℕ}
    (hVert : Fits wc (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit))) :
    Fits wc (2 ^ Nat.clog 2 (advice.length + t)) ∧
    (∀ q ∈ windowArgTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
      Fits wc (q.1 + q.2)) ∧
    (∀ q ∈ windowGateTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
      Fits wc (q.1 + q.2)) := by
  obtain ⟨-, -, hGate, hArg⟩ :=
    windowTables_bounds emit addr sel cmp family alu w n t p dst s advice hfit
  obtain ⟨o, hV⟩ := checkerVertexCount_eq emit addr sel cmp family alu w n t p dst s advice hfit
  have := pow_clog_le_size emit addr sel cmp family alu w n t p dst s advice hfit
  exact ⟨hVert.of_le (by omega), fun q hq => by fits [hArg q hq], fun q hq => by fits [hGate q hq]⟩

/-- **Words of the window header.** Take registers `s`, advice of length `L` and the circuit
`C := augmentedGraphCircuit … s advice …`. Suppose these fit `wc` bits: the vertex count of the
checker graph of `C`, the row count `2 ^ (hLanes + low)`, the literal count `mLit`, the header
length `headLen` and the end `R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n` of the
query literals. Then the thirteen words
of `freeWindowConfig` other than the five passed-through words, the advice length and `dSub1`
fit, and so does the sum of the two entries of every row of `windowArgTable` and
`windowGateTable`. -/
theorem freeWindowConfig_words_fit (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits r (w + 1) n t)
    (headLen R sz hLanes low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase
      wc : ℕ)
    (hVert : Fits wc (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)))
    (hRows : Fits wc (2 ^ (hLanes + low))) (hLit : Fits wc mLit) (hHead : Fits wc headLen)
    (hQuery : Fits wc (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)) :
    let cfg := freeWindowConfig emit addr sel cmp family alu w n t p s.pc dst headLen
      advice.length R sz hLanes low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase
    (∀ x ∈ [cfg.mLit, cfg.pad, cfg.twoLow, cfg.litBase, cfg.nVal, cfg.headLen, cfg.inputs,
      cfg.gOff, cfg.kOff, cfg.zPad, cfg.twoPowDSub1, cfg.qBase, cfg.qSpan], Fits wc x) ∧
    (∀ q ∈ windowArgTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
      Fits wc (q.1 + q.2)) ∧
    (∀ q ∈ windowGateTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
      Fits wc (q.1 + q.2)) := by
  intro cfg
  obtain ⟨hSize, hArity, -, -⟩ :=
    windowTables_bounds emit addr sel cmp family alu w n t p dst s advice hfit
  obtain ⟨o, hV⟩ := checkerVertexCount_eq emit addr sel cmp family alu w n t p dst s advice hfit
  obtain ⟨hSort, hArgs, hGates⟩ :=
    windowTables_fit emit addr sel cmp family alu w n t p dst s advice hfit hVert
  have hn := (counterSpan_fits_dimensions
    (hQuery.of_le (Nat.le_add_left (counterSpan (n * 2) sz n) _))).2.2.2
  have hLow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left low hLanes)
  have hd := Nat.pow_le_pow_right (n := 2) (by decide)
    (Nat.sub_le (Nat.clog 2 (advice.length + t)) 1)
  have hIn : 2 ≤ augmentedInputWidth r (w + 1) n t s.pc := by
    have hk : 1 ≤ RowAdjacency.busWidth r (w + 1) s.pc t := by
      unfold RowAdjacency.busWidth
      omega
    have := Nat.mul_le_mul (show 2 ≤ r + 2 by omega) hk
    simp only [augmentedInputWidth, OutputBuses.rowWidth, PublicClock.clockWidth]
    omega
  refine ⟨?_, hArgs, hGates⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  dsimp only [cfg, freeWindowConfig]
  and_intros <;> fits

end NativeLocalJob

/-- **Word sizes of the bit pins.** If the source row, the target row and the exponent words of
`src` end at addresses that fit `w` bits, and the widths `I`, `M` and `A` of the shared words are at
most `2 ^ w`, then both table words of every bit pin of the caller prefix fit. -/
theorem TorusEntryInput.pins_fit {ι : Type*} {h c I M A w : ℕ} (param : ι ≃ Fin h)
    (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout) (hs : Fits w (src.source + (h + 2)))
    (ht : Fits w (src.target + (h + 2))) (he : Fits w (src.exponent + h))
    (hWidth : max A (max I M) ≤ 2 ^ w) :
    ∀ x ∈ TorusEntryInput.pins I M A (TorusEntryInput.addresses param axes src),
      Fits w (BitFrame.Loop.entryTag x) ∧ Fits w (BitFrame.Loop.entryArg x) := by
  let top := max (max (src.source + (h + 2)) (src.target + (h + 2))) (src.exponent + h)
  have hTop : Fits w top := max_lt (max_lt hs ht) he
  intro x hx
  cases x with
  | literal b =>
    simp only [BitFrame.Loop.entryTag, BitFrame.Loop.entryArg]
    exact ⟨Nat.two_pow_pos w, hs.of_le ((Bool.toNat_le b).trans (by omega))⟩
  | bit a i =>
    obtain ⟨ha, hi⟩ := TorusEntryInput.bit_mem_pins (TorusEntryInput.addresses_below param axes
      src top (by omega) (by omega) (by omega)) hx
    simp only [BitFrame.Loop.entryTag, BitFrame.Loop.entryArg]
    exact ⟨hTop.of_le ha, hi.trans_le hWidth⟩

/-- **Word sizes of the entry pins.** If `w` is at least `2` and the caller prefix
`[base, base + TorusEntryInput.span c I M A)` of the packed entry ends at most at `2 ^ w`, then
both table words of every pin of the packed native entry fit. -/
theorem TorusEntryAddresses.nativePins_fit {c I M A b k w : ℕ} (base : ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (hw : 2 ≤ w)
    (hEnd : base + TorusEntryInput.span c I M A ≤ 2 ^ w) :
    ∀ x ∈ ((TorusEntryAddresses.packed c I M A base).layout axis b k).nativePins
        fixed torusReadOrDraw,
      Fits w (GuessFrame.Loop.pinTag x) ∧ Fits w (GuessFrame.Loop.pinArg x) := by
  have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) hw
  intro x hx
  cases x with
  | literal b' =>
    cases b' <;> simp only [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg] <;>
      exact ⟨by fits, by fits⟩
  | choose =>
    simp only [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg]
    exact ⟨by fits, by fits⟩
  | read z =>
    have hz := TorusEntryAddresses.packed_read_bounds base z axis fixed hx
    simp only [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg, TorusEntryInput.span] at hEnd ⊢
    exact ⟨show 3 < 2 ^ w by omega, show z < 2 ^ w by omega⟩

end Cslib.Circuits.Arithmetic.ParseTable
