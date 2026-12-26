/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketVerifier

/-!
# The bucket verifier's registers fit the private word

The private job of a physical clock bucket loads the initial registers of the bucket verifier
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketVerifier.code` from its header. On the
border grid `BorderBucketBounds`, every one of those registers fits a word of `2 * w + 16` bits.

The registers are the banks of the launch prefix, the comparator loop, the two chronological
sweeps, the sorted-memory sweep and the terminal check. Each bank is a vector of widths, counts
and addresses of the bucket job. The largest are the base of the program records, after the
issued values, and the addresses of the port image, below `inputBase + 4 * inputPortSize`. The
program layout is a premise: its base and record count fit the private word.

## Main results

* `BorderBucketBounds.bucketHead_fits`: every initial register of the bucket verifier at a
  bucket of the border grid fits a word of `2 * w + 16` bits.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (pp. 62–63)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Layers Butterfly.Clock Butterfly.PhysicalBucket

private theorem banks_fits {m r s : ℕ} {x : Data r} {regs : Fin s → ℕ}
    (hx : ∀ i, Fits m (x.regs i)) (hr : ∀ i, Fits m (regs i)) (i : Fin (r + s)) :
    Fits m ((x.banks regs).regs i) :=
  (Data.banks_fits_iff x regs).2 ⟨hx, hr⟩ i

private theorem vecCons_fits {m s a : ℕ} {f : Fin s → ℕ} (ha : Fits m a)
    (hf : ∀ i, Fits m (f i)) (i : Fin (s + 1)) : Fits m (Matrix.vecCons a f i) :=
  Fin.cases (motive := fun i => Fits m (Matrix.vecCons a f i)) ha
    (by simpa only [Matrix.cons_val_succ] using hf) i

private theorem set_fits {m s a : ℕ} {x : Data s} {j : Fin s} (ha : Fits m a)
    (hx : ∀ i, Fits m (x.regs i)) (i : Fin s) : Fits m ((x.set j a).regs i) := by
  by_cases hij : i = j
  · subst i
    simpa only [Data.set_regs_self] using ha
  · simpa only [Data.set_regs, Function.update_of_ne hij] using hx i

private theorem snoc_fits {m s a : ℕ} {f : Fin s → ℕ} (ha : Fits m a)
    (hf : ∀ i, Fits m (f i)) (i : Fin (s + 1)) : Fits m (Fin.snoc (α := fun _ => ℕ) f a i) :=
  Fin.lastCases (motive := fun i => Fits m (Fin.snoc (α := fun _ => ℕ) f a i))
    (by simpa only [Fin.snoc_last] using ha) (by simpa only [Fin.snoc_castSucc] using hf) i

private theorem addCases_fits {m r s : ℕ} {f : Fin r → ℕ} {g : Fin s → ℕ}
    (hf : ∀ i, Fits m (f i)) (hg : ∀ i, Fits m (g i)) (i : Fin (r + s)) :
    Fits m (Fin.addCases (motive := fun _ => ℕ) f g i) :=
  Fin.addCases (motive := fun i => Fits m (Fin.addCases (motive := fun _ => ℕ) f g i))
    (by simpa only [Fin.addCases_left] using hf) (by simpa only [Fin.addCases_right] using hg) i

private theorem toNat_fits {m : ℕ} (one : Fits m 1) (b : Bool) : Fits m b.toNat :=
  one.of_le (Bool.toNat_le b)

/-- Split a register image into its words. -/
local macro "split_fits" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | (intro)
  | exact Fin.elim0 ‹Fin 0›
  | with_reducible apply banks_fits
  | with_reducible apply set_fits
  | with_reducible apply vecCons_fits
  | with_reducible apply snoc_fits
  | with_reducible apply addCases_fits
  | with_reducible apply toNat_fits))

/-- The linear facts about the widths, rows and addresses of a bucket job on the border grid,
in the forms in which they occur in the register image, with `U = 2 ^ w`, `S = 2 ^ low`,
`K = 2 ^ k` and `N = 2 ^ (h + low)`. -/
private structure Room (h low t k w U S K N : ℕ) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (program : Chronological.Fetch.ProgramTape.Layout) : Prop where
  eU : 2 ^ w = U
  eS : 2 ^ low = S
  eK : 2 ^ k = K
  eN : 2 ^ (h + low) = N
  top : 2 ^ (2 * w + 16) = 65536 * (U * U)
  square : U ≤ U * U
  wide : w < U
  base : inputBase ≤ U
  geometry : 8 * ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)) +
    2 * (h + low) < U
  stride : tickWidth 115 k w + memoryWidth h low w ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  carry : h * (tickWidth 115 k w + memoryWidth h low w) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  copies : SlotDirection.cells h low * (tickWidth 115 k w + memoryWidth h low w) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  last : (SlotDirection.cells h low - 1) * (tickWidth 115 k w + memoryWidth h low w) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  layers : (h + low) * (h + low) * S * (tickWidth 115 k w + memoryWidth h low w) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  suffix : S * (w + 1 + (h + low) + (w + 1 + (w + w) + 1)) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  cells : SlotDirection.cells h low ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  count : (h + low) * (h + low) * S ≤ SlotDirection.cells h low
  rows : S ≤ SlotDirection.cells h low
  lane : v.2.val * S + S ≤ N
  lane' : S * v.2.val + S ≤ N
  span : N ≤ 2 * U
  bus : k ≤ w + 5
  kpow : K ≤ 32 * U
  clock : h + low ≤ w + 1
  cursor : v.1.val < h
  previous : ((finRotate h).symm v.1).val < h
  pre : (literals h low t advice).length + t = N
  cover : advice.length + t ≤ N
  cut : LiteralSlices.cut (N - (advice.length + t)) advice.length (v.2.val * S) ≤ advice.length
  litRows : min S ((literals h low t advice).length - v.2.val * S) * tickWidth 115 k w ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  source : (decide (low = 0)).toNat *
    ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)) ≤
    (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)
  programBase : program.base < 65536 * (U * U)
  programCount : program.count < 65536 * (U * U)
  chronEdge : (Chronological.physical v low 115 k w inputBase (inputFixed h low 115 k w)
    (literals h low t advice).length t).edge ≤
    inputBase + 4 * ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w))
  sortedEdge : (SortedMemoryGeometry.layout v low 115 k w inputBase).edge ≤
    inputBase + 4 * ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w))

set_option hygiene false in
/-- Bound one word of a register image by the facts of `Room`, after naming the powers of two. -/
local macro "fits_leaf" : tactic => `(tactic| first
  | (unfold Fits; simp only [top, eU, eS, eK, eN]; omega)
  | (dsimp only [inputFixed, inputClip, inputPortSize, Chronological.physical,
      SortedMemoryGeometry.layout, SortedMemoryGeometry.skip, RowAdjacency.Column.index,
      Chronological.ColumnInput.FromRow.registerIndex, Fin.val_zero, RelayScan.physical,
      BucketEvents.physical, BucketEvents.Layout.suffix, BucketEvents.Layout.key,
      BucketEvents.Layout.blank, BucketEvents.Layout.width, BucketLiterals.Layout.commandStart,
      Bool.toNat_true, Bool.toNat_false, EventOutput.probeWidth]
     unfold Fits; simp only [top, eU, eS, eK, eN]; omega))

section Room

variable {h low t k w : ℕ}

/-- The incoming carry edge of a chronological layout is the fixed word at lane zero, and a row of
an incoming port buffer otherwise. -/
private theorem physical_edge_le (v : Position h) (fixedAt pre ticks : ℕ) :
    (Chronological.physical v low 115 k w inputBase fixedAt pre ticks).edge ≤
      max fixedAt (inputBase + 4 * ((SlotDirection.cells h low + h) *
        (tickWidth 115 k w + memoryWidth h low w))) := by
  unfold Chronological.physical
  dsimp only
  split
  · rename_i hl
    have row : (SlotDirection.cells h low + (Neighbors.carry v.2 hl).val) *
        (tickWidth 115 k w + memoryWidth h low w) ≤
        (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Neighbors.carry v.2 hl).isLt.le _)
    have bit (b : Bool) : (2 + b.toNat) *
        ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)) ≤
        3 * ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)) :=
      Nat.mul_le_mul_right _ (by have := Bool.toNat_le b; omega)
    dsimp only [RelayScan.physical]
    have := bit (decide (((finRotate h).symm v.1).val ≤ (Neighbors.carry v.2 hl).val))
    omega
  · exact le_max_left ..

/-- The terminal check reads the fixed word without ticks, and else a row of the outgoing buffer
of the lane-zero layer. -/
private theorem atWord_le (v : Position h) :
    (if t = 0 then inputFixed h low 115 k w else
      BucketCompare.wordBase (physicalSchedule h low 115 k w) v.1
        (RelayScan.physical v.1 low (tickWidth 115 k w + memoryWidth h low w) inputBase).outBase 0
        (Batcher.coordinates h low (finalPos h low)).2) ≤
      inputBase + 4 * ((SlotDirection.cells h low + h) *
        (tickWidth 115 k w + memoryWidth h low w)) := by
  split
  · exact le_rfl
  · have o := (Batcher.coordinates h low (finalPos h low)).2.isLt
    have row : (0 * 2 ^ low + (Batcher.coordinates h low (finalPos h low)).2.val) *
        (tickWidth 115 k w + memoryWidth h low w) ≤
        (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w) :=
      Nat.mul_le_mul_right _ (by unfold SlotDirection.cells; nlinarith)
    have bit (b : Bool) : b.toNat *
        ((SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w)) ≤
        (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w) :=
      (Nat.mul_le_mul_right _ (Bool.toNat_le b)).trans_eq (Nat.one_mul _)
    dsimp only [BucketCompare.wordBase, RelayScan.physical, Fin.val_zero]
    have := bit (((physicalSchedule h low 115 k w).mask 0).val.testBit v.1.val)
    omega

/-- The facts of `Room` on the border grid. -/
private theorem room {n : ℕ} (profile : BorderBucketBounds n h low k w) (v : Position h)
    {advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))} (cover : advice.length + t ≤ 2 ^ (h + low))
    {program : Chronological.Fetch.ProgramTape.Layout}
    (hBase : Fits (2 * w + 16) program.base) (hCount : Fits (2 * w + 16) program.count) :
    Room h low t k w (2 ^ w) (2 ^ low) (2 ^ k) (2 ^ (h + low)) v advice program := by
  have rows : 2 ^ low ≤ SlotDirection.cells h low := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have count : (h + low) * (h + low) * 2 ^ low ≤ SlotDirection.cells h low :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have stride : tickWidth 115 k w + memoryWidth h low w ≤
      (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w) :=
    Nat.le_mul_of_pos_left _ (((Nat.two_pow_pos low).trans_le rows).trans_le (Nat.le_add_right _ _))
  have cells : SlotDirection.cells h low ≤
      (SlotDirection.cells h low + h) * (tickWidth 115 k w + memoryWidth h low w) :=
    (Nat.le_mul_of_pos_right _ (by unfold tickWidth; omega)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have span : 2 ^ (h + low) ≤ 2 * 2 ^ w := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) profile.clockWidth
  have lane : (v.2.val + 1) * 2 ^ low ≤ 2 ^ (h + low) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ v.2.isLt
  have wide : w < 2 ^ w := Nat.lt_two_pow_self
  have top : 2 ^ (2 * w + 16) = 65536 * (2 ^ w * 2 ^ w) := by
    rw [show 2 * w + 16 = w + w + 16 by ring, pow_add, pow_add]; ring
  refine ⟨rfl, rfl, rfl, rfl, top, Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w), wide,
    profile.inputBase_le, profile.geometry, stride, Nat.mul_le_mul_right _ (Nat.le_add_left _ _),
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _), Nat.mul_le_mul_right _ (by omega),
    Nat.mul_le_mul_right _ (count.trans (Nat.le_add_right _ _)),
    Nat.mul_le_mul (rows.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _), cells, count, rows,
    by rw [← Nat.succ_mul]; exact lane, by rw [Nat.mul_comm, ← Nat.succ_mul]; exact lane, span,
    profile.busWidth, ?_, profile.clockWidth, v.1.isLt, ((finRotate h).symm v.1).isLt,
    length_literals advice cover, cover, min_le_left _ _,
    Nat.mul_le_mul ((min_le_left _ _).trans (rows.trans (Nat.le_add_right _ _)))
      (Nat.le_add_right _ _),
    (Nat.mul_le_mul_right _ (Bool.toNat_le _)).trans_eq (Nat.one_mul _),
    hBase.trans_eq top, hCount.trans_eq top,
    (physical_edge_le v _ _ _).trans_eq (max_self _),
    (physical_edge_le v 0 0 0).trans (max_le (Nat.zero_le _) le_rfl)⟩
  calc 2 ^ k ≤ 2 ^ (w + 5) := Nat.pow_le_pow_right (by decide) profile.busWidth
    _ = 32 * 2 ^ w := by rw [pow_add]; ring

end Room

section Banks

variable {h low t k w U S K N : ℕ} {v : Position h}
  {advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))}
  {program : Chronological.Fetch.ProgramTape.Layout}

private theorem launch_fits (R : Room h low t k w U S K N v advice program) (mem : ℕ → ℕ) :
    let pre := (literals h low t advice).length
    let width := tickWidth 115 k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low width inputBase
    let E := BucketEvents.physical v.1 v.2 low 115 k w inputBase
    let G : BucketLiterals.Scan.Geometry :=
      ⟨min E.rows (pre - E.time), tickWidth 115 k w, width, E.source, E.time⟩
    let pad := 2 ^ (h + low) - (advice.length + t)
    let plen := (115 + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨inputFixed h low 115 k w, plen, pad,
      plen + 1 + (w + 1), w, pad + LiteralSlices.cut pad advice.length E.time,
      inputClip h low 115 k w⟩
    ∀ i, Fits (2 * w + 16) ((BucketLaunch.initial P (h * width)
      (P.outBase true + SlotDirection.cells h low * width)
      (P.outBase false + (SlotDirection.cells h low - 1) * width) E G L mem).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  dsimp only [BucketLaunch.initial, BucketCopies.launchInput, RelayScan.initial,
    RepeatedWordCheck.initial, BucketEvents.initial, BucketLiterals.Scan.initial,
    BucketLiterals.initial]
  split_fits
  all_goals fits_leaf

private theorem comparator_fits (R : Room h low t k w U S K N v advice program)
    (mem : ℕ → ℕ) :
    ∀ i, Fits (2 * w + 16) ((ComparatorLoop.initial v low 115 k w inputBase mem).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  dsimp only [ComparatorLoop.initial, ComparatorPlan.initial]
  split_fits
  all_goals fits_leaf

private theorem geometry_fits (R : Room h low t k w U S K N v advice program) (mem : ℕ → ℕ) :
    ∀ i, Fits (2 * w + 16) ((Chronological.Geometry.initial program
      (Chronological.physical v low 115 k w inputBase (inputFixed h low 115 k w)
        (literals h low t advice).length t) 0 115 k w mem).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  dsimp only [Chronological.Geometry.initial, Chronological.initial, Chronological.Geometry.args,
    Chronological.Prepare.initial, Chronological.Header.initial, PackedFieldScan.initial,
    Chronological.Operand.Fetched.initial, Chronological.Operand.initial,
    Chronological.Fetch.FromRow.initial, Chronological.Operand.Slot.initial,
    Chronological.Datapath.Install.template, Chronological.Datapath.initial,
    Chronological.Action.Clocked.initial, Chronological.Action.initial,
    Chronological.Arithmetic.Clocked.initial, Chronological.Arithmetic.initial]
  split_fits
  all_goals fits_leaf

private theorem successor_fits (R : Room h low t k w U S K N v advice program) {x : Data 193}
    (hx : ∀ i, Fits (2 * w + 16) (x.regs i)) {inner : Data 262}
    (hInner : ∀ i, Fits (2 * w + 16) (inner.regs i)) {columns : Data 528}
    (hColumns : ∀ i, Fits (2 * w + 16) (columns.regs i)) :
    ∀ i, Fits (2 * w + 16) ((Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.Geometry.successorInput 115 k w x inner) columns).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  rw [Chronological.Geometry.successorInput, Chronological.AllColumns.initial_eq]
  dsimp only [Chronological.OffsetSweep.initial, Chronological.ColumnReplay.template,
    Chronological.ColumnReplay.initial, Chronological.ColumnReplay.columnFields,
    Chronological.ColumnInput.FromRow.initial, Chronological.ColumnInput.initial,
    Chronological.Normalize.initial, Chronological.Successor.FromRow.initial,
    Chronological.Successor.initial, Chronological.Operand.initial, PackedFieldScan.initial]
  split_fits
  all_goals fits_leaf

private theorem eventSweep_fits (R : Room h low t k w U S K N v advice program) {x : Data 193}
    (hx : ∀ i, Fits (2 * w + 16) (x.regs i)) {events : Data 235}
    (hEvents : ∀ i, Fits (2 * w + 16) (events.regs i)) :
    ∀ i, Fits (2 * w + 16) ((Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.EventReplay.Caller.liveInput 115 k w x) events).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  dsimp only [Chronological.OffsetSweep.initial, Chronological.EventReplay.Caller.liveInput,
    Chronological.EventReplay.Caller.template, Chronological.EventReplay.initial,
    Chronological.Probe.initial, Chronological.Command.initial, PackedFieldScan.initial]
  split_fits
  all_goals fits_leaf

private theorem sorted_fits (R : Room h low t k w U S K N v advice program) (mem : ℕ → ℕ)
    {scratch : Data 79} (hScratch : ∀ i, Fits (2 * w + 16) (scratch.regs i)) :
    ∀ i, Fits (2 * w + 16) ((SortedMemoryBucket.initial
      (SortedMemoryGeometry.layout v low 115 k w inputBase) h low 115 k w mem scratch).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  rw [SortedMemoryBucket.initial_eq]
  dsimp only [Chronological.OffsetSweep.initial,
    SortedMemoryLocate.initial, Chronological.initial, SortedMemoryRead.initial,
    SortedMemoryRead.scanInput, SortedMemoryCheck.initial, PackedFieldScan.initial]
  split_fits
  all_goals fits_leaf

private theorem terminal_fits (R : Room h low t k w U S K N v advice program) {atWord : ℕ}
    (hAt : atWord ≤ inputBase + 4 * ((SlotDirection.cells h low + h) *
      (tickWidth 115 k w + memoryWidth h low w)))
    (isFinal : Bool) (mem : ℕ → ℕ) :
    ∀ i, Fits (2 * w + 16) ((BucketTerminal.initial atWord k isFinal mem).regs i) := by
  obtain ⟨eU, eS, eK, eN, top, square, wide, base, geometry, stride, carry, copies, last, layers,
    suffix, cells, count, rows, lane, lane', span, bus, kpow, clock, cursor, previous, pre, cover,
    cut, litRows, source, programBase, programCount, chronEdge, sortedEdge⟩ := R
  dsimp only [BucketTerminal.initial, Chronological.Header.initial, PackedFieldScan.initial]
  split_fits
  all_goals fits_leaf

end Banks

/-- **The bucket verifier's registers fit the private word.** On the border grid, let the advice
and the `t` clock ticks together take at most the `2 ^ (h + low)` rows of the clock, let the base
and the record count of the program tape fit the private word, and let the scratch banks fit.
Then every initial register of the bucket verifier at `v`, with its ports, fixed word and issued
values at the addresses of the bucket job, fits a word of `2 * w + 16` bits. -/
theorem BorderBucketBounds.bucketHead_fits {n h low t k w : ℕ}
    (profile : BorderBucketBounds n h low k w) (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (program : Chronological.Fetch.ProgramTape.Layout)
    (hBase : Fits (2 * w + 16) program.base) (hCount : Fits (2 * w + 16) program.count)
    (mem : ℕ → ℕ) {inner : Data 262}
    {columns : Data 528} {events : Data 235} {scratch : Data 79}
    (hInner : ∀ i, Fits (2 * w + 16) (inner.regs i))
    (hColumns : ∀ i, Fits (2 * w + 16) (columns.regs i))
    (hEvents : ∀ i, Fits (2 * w + 16) (events.regs i))
    (hScratch : ∀ i, Fits (2 * w + 16) (scratch.regs i)) :
    ∀ i, Fits (2 * w + 16) ((BucketVerifier.initial program v low t 115 k inputBase
      (inputFixed h low 115 k w) (inputClip h low 115 k w) advice mem inner columns events
      scratch).regs i) := by
  have R := room profile v cover hBase hCount
  have x := geometry_fits R mem
  dsimp only [BucketVerifier.initial]
  exact banks_fits (banks_fits (banks_fits (launch_fits R mem) (comparator_fits R mem))
    (banks_fits (successor_fits R x hInner hColumns) (eventSweep_fits R x hEvents)))
    (banks_fits (sorted_fits R mem hScratch) (terminal_fits R (atWord_le v) _ mem))

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
