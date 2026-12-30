/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DecisionAdmissionDirectory
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DecisionRootClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalLayout
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalSegmentBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalTallyPayload
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardTailColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalClockBounds

/-!
# The clock of the diagonal verifier

The diagonal verifier guesses and copies a description (`NativeColumnGuessCopy`) and then runs the
seven stages of the local guard tail, whose fuel is `LocalGuardTail.tailClock`: the draws of the
claims and of the guard bits, the admission of the guessed iteration with the directory check,
the gather of the jobs, the issuer, the tally and the entry test.
`LocalGuardTail.completed_local_guard_job_column` asks for a clock that covers all of them (its
premise `hClock`). This file proves that premise at the addresses of a `DiagonalLayout`
(`diagonal_verifier_clock`): given a bound on the steps of the admission, it holds for any clock of
which a quarter covers the entry test plus `1000 * (wc + 1) ^ 4` times the work `diagonalWork` of
the layout, and a sixteenth covers `100000 * (wc + 1) ^ 4` times the advice term
`(6 * n + 144) * adviceLen`.

* The admission and the directory check take at most a fixed number of steps per input position
  of the decision, per register, per selection bit and per arc (`diagonal_admission_ticks`).
* The gather and the issuer are charged by `diagonalGatherBudget` and `diagonalIssueBudget`, with
  the window records charged by the common window bound `diagonalWindowBudget`.
* Apart from the windows and the entry test, the tail takes at most `1000` times the work. The
  scaled work also covers the volume part `8 * (lanes * 2 ^ lanes)` of the window bound when
  `wc ≥ 6`; below that there are at most `6` lanes, and the scaled advice term covers it, as it
  covers the advice part of the window bound and the copy.

The same two clock premises place the memory map of `L` below the clock: tier 3 starts below
`clock`, and the arena, charged with the window bound, ends below `2 * clock` past the sizes of
the window and lane buffers (`diagonal_layout_bounds`). The window bound covers the actual
windows: the charges of the window records of a vertex iteration, which
`diagonal_orbit_windows_le` bounds, are at most `diagonalWindowBudget`
(`diagonal_orbit_windows_le_budget`).

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalWindowBudget`: the common bound
  on the window work of the gather and of the issuer.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_admission_ticks`: the steps of
  the admission and the directory check.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_verifier_clock`: the clock bound
  in the shape of the premise `hClock` of `LocalGuardTail.completed_local_guard_job_column`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_layout_bounds`: tier 3 and the
  arena of the layout lie below the clock and the buffer sizes.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_orbit_windows_le_budget`: the
  window charge of a vertex iteration is at most `diagonalWindowBudget`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.GuessFrame
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
  (length_iterationLayoutStages iterationLayoutStages_motifs_sum_le)
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open NativeFixedTallyCartier

/-- The common bound on the window work of the gather and of the issuer, for word width `wc`,
`lanes` input lanes, input length `n`, advice of length `adviceLen` and a query span `qSpan`:
`5000 * (wc + 1) ^ 2` times the volume term `8 * (lanes * 2 ^ lanes)`, the advice term
`2 * ((6 * n + 144) * adviceLen)` and `qSpan`. -/
@[expose] def diagonalWindowBudget (wc lanes n adviceLen qSpan : ℕ) : ℕ :=
  5000 * (wc + 1) ^ 2 * (8 * (lanes * 2 ^ lanes) + 2 * ((6 * n + 144) * adviceLen) + qSpan)

private theorem layoutScan_ticks (l : List ℕ) :
    LayoutScan.ticks l = 51 * l.sum + 19 * l.length + 6 := by
  unfold LayoutScan.ticks
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

/-- **The steps of the admission and the directory check.** If the block tables `T` have a degree
divisor of at least `2`, then `AdmissionAndDirectory.ticks`, at any source address `src`, is at
most `7` steps per guessed selection bit, `2` per register of the decision,
`2 * positionTicks + 51 * guessRows T.port 0 T.degrees 1` steps for each of the
`V = lanes * 2 ^ lanes` input positions, `11 * qDir + 24` steps per arc, `7` per payload bit and
`59` more. -/
theorem diagonal_admission_ticks {K D : Type} [Fintype D] (T : BlockTables K D)
    (factor : 2 ≤ divisor T.degrees) (i t : Params) (extra per src r k W E qDir Rc : ℕ) :
    let lanes := T.inputLanes r (k + 1)
    let V := lanes * 2 ^ lanes
    AdmissionAndDirectory.ticks T i t extra per src r k W E qDir Rc ≤
      7 * guessBitCharge T T.fieldGrowth r (k + 1) lanes W +
        2 * DecisionRoot.regCount T i t extra +
        2 * (V * DecisionRoot.positionTicks T i t (T.degrees.map (2 ^ ·)).sum per W) +
        51 * (V * guessRows T.port 0 T.degrees 1) + E * (11 * qDir + 24) + 7 * Rc + 59 := by
  intro lanes V
  let d := (T.degrees.map (2 ^ ·)).sum
  have hclock := DecisionRoot.programTime_le T (d := d)
    (fun _ hj => List.le_sum_of_mem (List.mem_map_of_mem hj)) factor i t per src r k W
  have hsum := iterationLayoutStages_motifs_sum_le T r (k + 1) lanes
    (DecisionRoot.stateAt T i t src r (k + 1) W).cursor
  -- Each of the `(k + 1) * T.degrees.length` stages costs `19` scan steps, which the at least
  -- `k + 1` positions pay for out of the `16 * (16 * d)` unpacking steps of `positionTicks`.
  have hstages : (k + 1) * (19 * T.degrees.length) ≤
      V * DecisionRoot.positionTicks T i t d per W := by
    have hlen : T.degrees.length ≤ d := (List.length_map _).symm.trans_le
      (List.length_le_sum_of_one_le _ fun _ hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact Nat.one_le_two_pow)
    refine Nat.mul_le_mul ((T.depth_le_inputLanes r (k + 1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) ?_
    dsimp only [DecisionRoot.positionTicks]
    omega
  rw [Nat.mul_left_comm] at hstages
  simp only [AdmissionAndDirectory.ticks, layoutScan_ticks, DirectoryPrefix.ticks,
    List.length_map, length_iterationLayoutStages]
  dsimp only [lanes, V, d] at hsum hclock hstages ⊢
  omega

private theorem gather_numeric {baseMax haloMax wc deg qDir card digits lanes r : ℕ}
    (hr : r ≤ lanes) (hh : lanes ≤ wc + 1) :
    25 * (lanes - r) + 27 * r + 28 * baseMax + 16 * haloMax + 2 * deg * (7 * qDir + 36) + 183 ≤
    300 * (baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
  rw [show 2 * deg * 7 * qDir = 14 * (deg * qDir) by ring, Nat.mul_assoc 300 deg]
  omega

private theorem issue_numeric (baseMax haloMax wc deg qDir card digits : ℕ) :
    diagonalSegmentOverhead baseMax wc card digits haloMax ≤
    12 * (baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1) := by
  unfold diagonalSegmentOverhead orbitJobOverhead
  rw [show card * (8 * digits + 4) = 8 * (card * digits) + 4 * card by ring,
    Nat.mul_succ card]
  omega

/-- The arena takes at most `16` times the work, plus the window charge. -/
private theorem arena_le_work (J E G Rc deg qDir baseMax haloMax wc card digits V step C
    windows : ℕ) :
    diagonalArenaBudget J E qDir Rc (diagonalSegmentOverhead baseMax wc card digits haloMax)
        windows ≤
      16 * diagonalWork J E G Rc deg qDir baseMax haloMax wc card digits V step C + windows := by
  have := Nat.mul_left_comm J 12 _ ▸
    Nat.mul_le_mul_left J (issue_numeric baseMax haloMax wc deg qDir card digits)
  unfold diagonalArenaBudget diagonalWork
  rw [Nat.mul_assoc 2 E]
  omega

/-- The tail, apart from `6` times its window charge and its entry test, takes at most `1000`
times the work. -/
private theorem diagonal_tail_clock_le
    (outB deg r lanes G Rc qDir baseMax haloMax wc card digits step C admT windows entryT : ℕ)
    (ho : 0 < outB) (hr : r ≤ lanes) (hh : lanes ≤ wc + 1) :
    let J := outB * 2 ^ r
    let E := outB * deg * 2 ^ r
    let V := lanes * 2 ^ lanes
    let overhead := diagonalSegmentOverhead baseMax wc card digits haloMax
    let arena := diagonalArenaBudget J E qDir Rc overhead windows
    let gather := diagonalGatherBudget outB r (lanes - r) deg qDir Rc baseMax haloMax windows
    let W := diagonalWork J E G Rc deg qDir baseMax haloMax wc card digits V step C
    admT ≤ 7 * G + 2 * wc + 2 * (V * step) + 51 * (V * C) + E * (11 * qDir + 24) + 7 * Rc + 59 →
    LocalGuardTail.tailClock digits card J (guardBitCount G outB deg r qDir Rc)
        admT gather (diagonalIssueBudget J arena) (LocalGuardTail.tallyClock card J) entryT ≤
      1000 * W + 6 * windows + entryT := by
  intro J E V overhead arena gather W hadm
  let B := baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1
  have hB : J * B ≤ W := by
    dsimp only [W, diagonalWork, B]
    omega
  have hV : V * (step + C + wc + 1) ≤ W := by
    dsimp only [W, diagonalWork]
    omega
  have hAll : G + Rc + E * qDir + 1 ≤ W := by
    dsimp only [W, diagonalWork]
    omega
  have hout : outB ≤ J := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hBJ : B ≤ J * B := Nat.le_mul_of_pos_left B (ho.trans_le hout)
  have hJ : J ≤ W := (Nat.le_mul_of_pos_right J (by omega)).trans hB
  have hEW : E ≤ W := by grind
  have hK : card * J * (digits + 1) ≤ W := Nat.mul_comm card J ▸ Nat.mul_assoc J card _ ▸
    (Nat.mul_le_mul_left J (by
      omega)).trans hB
  have hK' : card ≤ card * J := Nat.le_mul_of_pos_right _ (ho.trans_le hout)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hV
  rw [Nat.mul_add E, Nat.mul_left_comm E 11, Nat.mul_comm E 24] at hadm
  have hg : gather ≤ 344 * W + windows := by
    have := Nat.mul_left_comm J 300 B ▸ Nat.mul_le_mul_left J
      (gather_numeric (baseMax := baseMax) (haloMax := haloMax) (deg := deg) (qDir := qDir)
        (card := card) (digits := digits) hr hh)
    dsimp only [gather, diagonalGatherBudget]
    dsimp only [J, E] at hB hJ hout hEW hAll this ⊢
    omega
  have hi : arena ≤ 16 * W + windows := arena_le_work ..
  rw [Nat.mul_succ] at hK
  have hk₁ : (7 * digits + 9) * (card * J) ≤ 9 * W := by grind
  have hk₂ : card * (5 * J + 23) ≤ 28 * W := by grind
  simp only [LocalGuardTail.tailClock, PackedWords.ticks,
    LocalGuardTail.tallyClock, FixedClaimFieldTally.ticks, diagonalIssueBudget, guardBitCount]
  dsimp only [E] at hadm hAll hEW ⊢
  omega

/-- The volume part `240000 * (wc + 1) ^ 2 * V` of the window charge, plus `1000 * W`, fits the
scaled work for `wc ≥ 6`, where the work covers `V * (wc + 1)`; below that the lanes number at
most `6`, so `V ≤ 384`, and it fits the scaled advice term. -/
private theorem volume_charge_le {wc lanes W A : ℕ} (hh : lanes ≤ wc + 1) (hA : 288 ≤ A)
    (hv : lanes * 2 ^ lanes * (wc + 1) ≤ W) :
    240000 * ((wc + 1) ^ 2 * (lanes * 2 ^ lanes)) + 1000 * W ≤
      1000 * ((wc + 1) ^ 4 * W) + 320000 * ((wc + 1) ^ 4 * A) := by
  have hW : W ≤ (wc + 1) ^ 4 * W := Nat.le_mul_of_pos_left W (by positivity)
  rcases Nat.lt_or_ge wc 6 with hs | hs
  · have hV : lanes * 2 ^ lanes ≤ 384 := (Nat.mul_le_mul (by omega : lanes ≤ 6)
      (Nat.pow_le_pow_right Nat.two_pos (by omega : lanes ≤ 6))).trans (by norm_num)
    have h1 := Nat.mul_le_mul_left ((wc + 1) ^ 2) hV
    have h2 := Nat.mul_le_mul_left ((wc + 1) ^ 2) hA
    have h3 : (wc + 1) ^ 2 * A ≤ (wc + 1) ^ 4 * A :=
      Nat.mul_le_mul_right A (Nat.pow_le_pow_right (Nat.succ_pos wc) (by norm_num))
    omega
  · have h1 : (wc + 1) ^ 2 * (lanes * 2 ^ lanes) ≤ (wc + 1) * W :=
      (Nat.mul_le_mul_left (wc + 1) hv).trans_eq' (by ring)
    have h2 : 240000 * (wc + 1) + 1000 ≤ 1000 * (wc + 1) ^ 4 := by
      have h7 : 343 ≤ (wc + 1) ^ 3 := by simpa using Nat.pow_le_pow_left (by omega : 7 ≤ wc + 1) 3
      have := (Nat.mul_le_mul_right (wc + 1) h7).trans_eq (by ring : _ = (wc + 1) ^ 4)
      omega
    have h3 := Nat.mul_le_mul_right W h2
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h3
    omega

private theorem clock_arithmetic (wc lanes n a q W entryT tail front clock : ℕ)
    (hh : lanes ≤ wc + 1) (ha : q + 2 ≤ a) (hv : lanes * 2 ^ lanes * (wc + 1) ≤ W)
    (hfront : front ≤ 200 * (wc + 1) * a)
    (htail : tail ≤ 1000 * W + 6 * diagonalWindowBudget wc lanes n a q + entryT)
    (hwork : entryT + 1000 * (wc + 1) ^ 4 * W ≤ clock / 4)
    (hadvice : 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * a) ≤ clock / 16) :
    max (10 * (q + 2) + 3) (front + tail + 2) + 2 ≤ clock := by
  let A := (6 * n + 144) * a
  have hA : a ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hA' : 288 ≤ A := Nat.mul_le_mul (by omega : 144 ≤ 6 * n + 144) (by omega : 2 ≤ a)
  have hvol := volume_charge_le hh hA' hv
  have hwin : diagonalWindowBudget wc lanes n a q ≤
      40000 * ((wc + 1) ^ 2 * (lanes * 2 ^ lanes)) + 15000 * ((wc + 1) ^ 2 * A) :=
    (Nat.mul_le_mul_left _ (by omega : 8 * (lanes * 2 ^ lanes) + 2 * A + q ≤
      8 * (lanes * 2 ^ lanes) + 3 * A)).trans_eq (by ring)
  have hpow (j : ℕ) (hj : j ≤ 4) : (wc + 1) ^ j * A ≤ (wc + 1) ^ 4 * A :=
    Nat.mul_le_mul_right A (Nat.pow_le_pow_right (Nat.succ_pos wc) hj)
  have h2 := hpow 2 (by norm_num)
  have h1 := hpow 1 (by norm_num)
  have h0 := hpow 0 (by norm_num)
  rw [pow_one] at h1
  rw [pow_zero, Nat.one_mul] at h0
  have hfa := hfront.trans (Nat.mul_le_mul_left _ hA)
  change 100000 * (wc + 1) ^ 4 * A ≤ clock / 16 at hadvice
  rw [Nat.mul_assoc] at hfa hwork hadvice
  omega

private theorem copy_clock_le (L : DiagonalLayout) (wc : ℕ) :
    PackedWords.ticks wc (NativeColumnGuess.words L.h) +
      NativeColumnGuessCopy.ticks L.h L.copyLayout ≤ 200 * (wc + 1) * L.adviceLen := by
  simp only [PackedWords.ticks, NativeColumnGuess.words, NativeColumnGuessCopy.ticks,
    NativeColumnGuess.ticks, DescriptionCopy.Append.ticks,
    DescriptionCopy.Append.Layout.activeWords,
    DescriptionCopy.Append.Layout.descriptionWords, DiagonalLayout.copyLayout,
    DiagonalLayout.adviceLen]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- The work of a layout covers the volume `V * (wc + 1)`, the rows of column A, the arcs, the
columns and the guard bits. -/
private theorem layout_le_work (L : DiagonalLayout) (wc lanes baseMax haloMax digits step C : ℕ) :
    L.Kcard * L.J + L.E + L.J + L.guardBits + lanes * 2 ^ lanes * (wc + 1) ≤
      diagonalWork L.J L.E L.G L.Rc L.deg L.qDir baseMax haloMax wc L.Kcard digits
        (lanes * 2 ^ lanes) step C := by
  have hV := Nat.mul_le_mul_left (lanes * 2 ^ lanes) (by omega : wc + 1 ≤ step + C + wc + 1)
  have hJ := Nat.mul_le_mul_left L.J (Nat.add_le_add
    (Nat.le_mul_of_pos_right L.Kcard (Nat.succ_pos digits))
    (Nat.le_mul_of_pos_right (L.deg + 1) (Nat.succ_pos L.qDir)))
  rw [show L.guardBits = L.G + L.E * L.qDir + L.Rc from rfl,
    show L.E = L.J * L.deg from Nat.mul_right_comm L.outB L.deg _, Nat.mul_comm L.Kcard]
  simp only [diagonalWork, Nat.mul_add, Nat.mul_one] at hJ hV ⊢
  omega

/-- **The clock of the diagonal verifier.** Let a `DiagonalLayout` `L` have at least one output
base and `2 ^ r` columns per base, with `r ≤ lanes ≤ wc + 1` for a number `lanes` of input lanes,
and let `V = lanes * 2 ^ lanes`. Assume that the admission and the directory check take at most
`admT` steps, with `admT` at most `7 * G + 2 * wc + 2 * (V * step) + 51 * (V * C)`, plus
`11 * qDir + 24` per arc, `7` per payload bit and `59` (the bound of `diagonal_admission_ticks`
with at most `wc` registers, `step` steps and at most `C` guess rows per input position). Assume
also that the entry test's `entryT` steps plus `1000 * (wc + 1) ^ 4` times the work
`W = diagonalWork` of the layout are at most `clock / 4`, and that `100000 * (wc + 1) ^ 4` times
the advice term `(6 * n + 144) * adviceLen` is at most `clock / 16`. Then the guess, the copy and
the seven stages of the tail fit the clock, with the gather charged by `diagonalGatherBudget`, the
issuer by `diagonalIssueBudget` and the window records of both by `diagonalWindowBudget`. This is
the premise `hClock` of `LocalGuardTail.completed_local_guard_job_column` at the addresses of
`L`. -/
theorem diagonal_verifier_clock (L : DiagonalLayout)
    (wc lanes baseMax haloMax digits step C admT entryT clock n : ℕ)
    (ho : 0 < L.outB) (hr : L.r ≤ lanes) (hh : lanes ≤ wc + 1) :
    let V := lanes * 2 ^ lanes
    let windows := diagonalWindowBudget wc lanes n L.adviceLen L.h
    let overhead := diagonalSegmentOverhead baseMax wc L.Kcard digits haloMax
    let arena := diagonalArenaBudget L.J L.E L.qDir L.Rc overhead windows
    let gather := diagonalGatherBudget L.outB L.r (lanes - L.r) L.deg L.qDir L.Rc
      baseMax haloMax windows
    let W := diagonalWork L.J L.E L.G L.Rc L.deg L.qDir baseMax haloMax wc L.Kcard digits V step C
    admT ≤ 7 * L.G + 2 * wc + 2 * (V * step) + 51 * (V * C) + L.E * (11 * L.qDir + 24) +
      7 * L.Rc + 59 →
    entryT + 1000 * (wc + 1) ^ 4 * W ≤ clock / 4 →
    100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) ≤ clock / 16 →
    max (10 * (L.h + 2) + 3)
      (PackedWords.ticks wc (NativeColumnGuess.words L.h) +
        NativeColumnGuessCopy.ticks L.h L.copyLayout +
        LocalGuardTail.tailClock digits L.Kcard L.J L.guardBits admT gather
          (diagonalIssueBudget L.J arena) (LocalGuardTail.tallyClock L.Kcard L.J) entryT + 2) +
      2 ≤ clock := by
  intro V windows overhead arena gather W hadm hwork hadvice
  have hv : V * (wc + 1) ≤ W := (Nat.le_add_left _ _).trans (layout_le_work ..)
  exact clock_arithmetic wc lanes n L.adviceLen L.h W entryT _ _ clock hh (Nat.le_add_left ..)
    hv (copy_clock_le L wc) (diagonal_tail_clock_le L.outB L.deg L.r lanes L.G L.Rc L.qDir baseMax
      haloMax wc L.Kcard digits step C admT windows entryT ho hr hh hadm) hwork hadvice

/-- **The memory map of the diagonal verifier fits the clock.** Let a `DiagonalLayout` `L` have
`lanes ≤ wc + 1` for a number `lanes` of input lanes, and let `V = lanes * 2 ^ lanes`. Assume that
`1000 * (wc + 1) ^ 4` times the work `W = diagonalWork` of the layout is at most `clock / 4` and
that `100000 * (wc + 1) ^ 4` times the advice term `(6 * n + 144) * adviceLen` is at most
`clock / 16`, as in `diagonal_verifier_clock`. Then tier 3 starts at least `V * (wc + 1)` words
below `clock`, and the arena, charged by `diagonalArenaBudget` with the window records charged by
`diagonalWindowBudget`, ends at most at `L.winCap + L.laneCap + 2 * clock`, for the sizes
`L.winCap` and `L.laneCap` of its window buffer and its lane buffer. -/
theorem diagonal_layout_bounds (L : DiagonalLayout)
    (wc lanes baseMax haloMax digits step C clock n : ℕ)
    (hh : lanes ≤ wc + 1) :
    let V := lanes * 2 ^ lanes
    let windows := diagonalWindowBudget wc lanes n L.adviceLen L.h
    let arena := diagonalArenaBudget L.J L.E L.qDir L.Rc
      (diagonalSegmentOverhead baseMax wc L.Kcard digits haloMax) windows
    let W := diagonalWork L.J L.E L.G L.Rc L.deg L.qDir baseMax haloMax wc L.Kcard digits V step C
    1000 * (wc + 1) ^ 4 * W ≤ clock / 4 →
    100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) ≤ clock / 16 →
    L.tier3Base + V * (wc + 1) ≤ clock ∧
      L.arenaBase + arena ≤ L.winCap + L.laneCap + 2 * clock := by
  intro V windows arena W hwork hadvice
  have hW : L.Kcard * L.J + L.E + L.J + L.guardBits + V * (wc + 1) ≤ W := layout_le_work ..
  have hA : arena ≤ 16 * W + windows := arena_le_work ..
  have hc := clock_arithmetic wc lanes n L.adviceLen L.h W 0 arena 0 clock hh
    (Nat.le_add_left ..) ((Nat.le_add_left _ _).trans hW) (Nat.zero_le _) (by omega)
    ((Nat.zero_add _).trans_le hwork) hadvice
  clear_value V windows arena W
  have hw : 1000 * W ≤ 1000 * (wc + 1) ^ 4 * W :=
    Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right 1000 (by positivity))
  have ha : L.adviceLen ≤ 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hq : L.h + 2 ≤ L.adviceLen := Nat.le_add_left ..
  simp only [DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
    DiagonalLayout.winBuf, DiagonalLayout.tier3Base, DiagonalLayout.startBase,
    DiagonalLayout.widthBase, DiagonalLayout.cBBase, DiagonalLayout.cABase, DiagonalLayout.mBase,
    DiagonalLayout.dest, NativeColumnGuess.words] at hc ⊢
  omega

/-- The window charge of `diagonal_orbit_windows_le`, for `0 < k ≤ 1000 * (wc + 1) ^ 2 * h`, is
within the window budget: the `(k - 1) * 2 ^ h` entries without a window go into the volume
term. -/
private theorem window_charge_le_budget {wc h k n a q : ℕ} (hk0 : 0 < k)
    (hk : k ≤ 1000 * (wc + 1) ^ 2 * h) :
    (wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * a + 149 * q) +
      (k - 1) * 2 ^ h * 28 ≤ diagonalWindowBudget wc h n a q := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk; omega
  have hu : wc + 1 ≤ (wc + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hP : 2 ^ h ≤ h * 2 ^ h := Nat.le_mul_of_pos_left _ hh
  have hk' : (k - 1) * 2 ^ h ≤ 1000 * ((wc + 1) ^ 2 * (h * 2 ^ h)) :=
    (Nat.mul_le_mul_right (2 ^ h) (by omega : k - 1 ≤ 1000 * (wc + 1) ^ 2 * h)).trans_eq
      (by ring)
  have hA : 562 * (n + 1) * a ≤ 10000 * ((6 * n + 144) * a) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold diagonalWindowBudget
  linarith [Nat.mul_le_mul hu hP, Nat.mul_le_mul_left ((wc + 1) ^ 2) hP, Nat.mul_le_mul hu hA,
    Nat.mul_le_mul_right q hu, Nat.zero_le ((wc + 1) ^ 2 * (h * 2 ^ h)),
    Nat.zero_le ((wc + 1) ^ 2 * q)]

section Windows

open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Frontier.ShrinkPacking BlockTables

/-- **The windows of a vertex iteration fit the window budget.** Under the premises of
`diagonal_orbit_windows_le`, for a level with at most `1000 * (wc + 1) ^ 2 * h` cursors, where
`h = T.inputLanes r depth`, the charges `diagonalWindowCost d pref` of the entries of
`orbitLocalJobLane` at all terminal positions sum to at most the window bound
`diagonalWindowBudget wc h n adviceV.length qSpan` that `diagonal_verifier_clock` charges, for
`qSpan = counterSpan (n * 2) sz n` query literals. -/
theorem diagonal_orbit_windows_le_budget {K D : Type} [CommSemiring K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} {card : ℕ} (scalar : Fin card → K)
    {r depth k : ℕ} {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
    {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth k) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (j : I)
    {d pref : ℕ} (hk : k ≤ 1000 * (wc + 1) ^ 2 * T.inputLanes r depth) (hlow : 2 ^ low ≤ t + 2)
    (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length)
    (hwin : ∀ ℓ : Fin (2 ^ T.inputLanes r depth), DiagonalWindowSizes rV wc
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz (T.inputLanes r depth) low clock mLit ν ℓ)) :
    (∑ x : NumberedPosition (T.outputBases depth k) r,
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          (diagonalWindowCost d pref)).sum) ≤
      diagonalWindowBudget wc (T.inputLanes r depth) n adviceV.length
        (counterSpan (n * 2) sz n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : IsEmpty (Fin (T.outputBases depth 0)) := by
      rw [T.outputBases_eq_mul_pow, Nat.zero_mul]
      infer_instance
    simp
  exact (diagonal_orbit_windows_le scalar fixed emit addr sel cmp family alu w n t p pc
    origStartRow adviceV dst headLen R wc sz low clock mLit ν j hlow hr hd hf hwin).trans
    (window_charge_le_budget hk0 hk)

end Windows

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
