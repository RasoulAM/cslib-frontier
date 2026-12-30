/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DecisionRootClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalClockBounds
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitDimensions
import Mathlib.Data.Nat.Size

/-!
# The work of the diagonal schedule fits its clock

`diagonal_verifier_clock` asks that a quarter of the clock cover an extra term plus
`1000 * (wc + 1) ^ 4` times the work `diagonalWork` of the diagonal verifier (its premise `hwork`).
`diagonal_issue_bound` bounds that scaled work by the reservation budget times the issue cost
`diagonalIssueCost`, given bounds on the number `J` of jobs, the number `E` of arcs, the guess bits
`G` and the steps `tpp` per input position. This file proves those four bounds for block tables `T`
at a suffix `r` and a depth `depth`, with `h = T.inputLanes r depth` lanes:

* the `J = T.outputBases depth h * 2 ^ r` jobs number at most the `h * 2 ^ h` input positions
  (`volume_split`), so the `E = T.outputBases depth h * deg * 2 ^ r` arcs number at most
  `h * 2 ^ h * deg`;
* the guess bits `G = guessBitCharge T T.fieldGrowth r depth h W0` are bounded by
  `guessBitCharge_le`, once the initial width `W0` has at most `m.log2 + 1` bits;
* `DecisionRoot.positionTicks` grows by a fixed number of steps per stage bit
  `stageBits T.fieldGrowth W0` of the width, so it is at most a coefficient `C_tpp`, fixed by the
  tables and the decision parameters, times `m.log2 + T.fieldGrowth + 12`.

The coefficient `C_tpp` enters the issue cost, so it is chosen before every other quantity. A
clock of which an eighth covers every step count up to the issue bound, and another eighth covers
the extra term, then satisfies `hwork`.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exists_diagonalWork_le_clock`: the premise
  `hwork` of `diagonal_verifier_clock` at the jobs, arcs, guess bits and position steps of the
  tables.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

/-- `positionTicks` grows by `5 + 22 * words` steps per stage bit of the width, where `words`
counts the packed words per position, so it is at most its value at width `0` plus that slope,
times one more than the stage bits. -/
private theorem positionTicks_le {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (d per W : ℕ) :
    DecisionRoot.positionTicks T i t d per W ≤
      (DecisionRoot.positionTicks T i t d per 0 + 5 +
          22 * (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D)) *
        (stageBits T.fieldGrowth W + 1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  dsimp only [DecisionRoot.positionTicks]
  ring_nf
  omega

/-- **The work of the diagonal schedule fits its clock.** Fix block tables `T` with degree divisor
at least `2` and the decision parameters `i`, `t`, `d` and `per`. There is a coefficient `C_tpp`
with the following property. At a suffix `r` and a depth `depth`, with `h = T.inputLanes r depth`
lanes and `outB = T.outputBases depth h` output bases, take the `outB * 2 ^ r` jobs, the
`outB * deg * 2 ^ r` arcs, the guess bits `guessBitCharge T T.fieldGrowth r depth h W0` of an
initial width `W0` of at most `m.log2 + 1` bits, and `DecisionRoot.positionTicks T i t d per W0`
steps per position. Assume the premises of `diagonal_issue_bound` on `n`, `h`, `wc`, `m`, `qDir`,
`U`, the halo, the base and the payload bits `Rc`. If eight times every step count up to
`U * (n ^ (-δ) + n ^ (-(7 * ε / 400)))` times `diagonalIssueCost` (at `C_tpp`) is at most `clock`,
and `extra ≤ clock / 8`, then `extra` plus `1000 * (wc + 1) ^ 4` times the work `diagonalWork` is
at most `clock / 4`. This is the premise `hwork` of `diagonal_verifier_clock` with `h` lanes. -/
theorem exists_diagonalWork_le_clock {K D : Type} [Fintype D] (T : BlockTables K D)
    (factor : 2 ≤ divisor T.degrees) (i t : Params) (d per : ℕ) :
    ∃ C_tpp : ℕ, ∀ {n U m wc r depth W0 Rc qDir base halo adm deg Kcard C_T hdrBound energy
      extra clock : ℕ} {ε δ : ℝ},
      let h := T.inputLanes r depth
      let outB := T.outputBases depth h
      let G := guessBitCharge T T.fieldGrowth r depth h W0
      let tpp := DecisionRoot.positionTicks T i t d per W0
      (0 : ℝ) < n → h ≤ wc + 6 → m.log2 ≤ wc → qDir ≤ 2 * (m.log2 + 1) →
      ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) →
      (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ) →
      (halo : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) →
      (base : ℝ) ≤ (600 * (C_T : ℝ) + 4 * (hdrBound : ℝ) + 2000) *
        ((wc + 6 : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) →
      W0.size ≤ m.log2 + 1 →
      (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
        ((8 * (wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ) →
      (∀ ticks : ℕ, (ticks : ℝ) ≤ (U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400))) *
          diagonalIssueCost deg Kcard adm C_T C_tpp hdrBound (guessRows T.port 0 T.degrees 1 * 8)
            (T.nextBases 1 * Fintype.card D) (Nat.clog 2 (T.fieldGrowth + 1)) T.fieldGrowth
            energy wc →
        8 * ticks ≤ clock) →
      extra ≤ clock / 8 →
      extra + 1000 * (wc + 1) ^ 4 *
          diagonalWork (outB * 2 ^ r) (outB * deg * 2 ^ r) G Rc deg qDir base halo wc Kcard m.log2
            (h * 2 ^ h) tpp adm ≤
        clock / 4 := by
  refine ⟨DecisionRoot.positionTicks T i t d per 0 + 5 +
    22 * (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D), ?_⟩
  intro n U m wc r depth W0 Rc qDir base halo adm deg Kcard C_T hdrBound energy extra clock ε δ
    h outB G tpp hn hw hd hq hpos hsave hhalo hbase hW0 hRc hissue hextra
  have hJ : outB * 2 ^ r ≤ h * 2 ^ h := by
    have hv := volume_split T r depth 0 h
    rw [Nat.zero_add] at hv
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (divisor_pos T.degrees))).trans_eq hv.symm
  have hbits : stageBits T.fieldGrowth W0 ≤ m.log2 + 1 + T.fieldGrowth := by
    have hW : Nat.clog 2 (W0 + 1) ≤ m.log2 + 1 := Nat.clog_le_of_le_pow (Nat.size_le.mp hW0)
    have hg : Nat.clog 2 (T.fieldGrowth + 1) ≤ T.fieldGrowth :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    unfold stageBits
    omega
  have hG : G ≤ h * 2 ^ h * (2 * (guessRows T.port 0 T.degrees 1 * 8 +
      T.nextBases 1 * Fintype.card D) * (m.log2 + 1 + T.fieldGrowth +
        Nat.clog 2 (T.fieldGrowth + 1) + 10)) := by
    have hg := guessBitCharge_le T T.fieldGrowth r factor depth h W0
    rw [Nat.mul_assoc] at hg
    exact hg.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have htpp := (positionTicks_le T i t d per W0).trans
    (Nat.mul_le_mul_left _ (by omega : stageBits T.fieldGrowth W0 + 1 ≤
      m.log2 + 1 + T.fieldGrowth + 11))
  have hwork : 8 * (1000 * (wc + 1) ^ 4 * diagonalWork (outB * 2 ^ r) (outB * deg * 2 ^ r) G Rc
      deg qDir base halo wc Kcard m.log2 (h * 2 ^ h) tpp adm) ≤ clock :=
    hissue _ (diagonal_issue_bound hn hw hd hq hpos hsave hhalo hbase hJ
      ((Nat.mul_right_comm ..).trans_le (Nat.mul_le_mul_right deg hJ)) hG htpp hRc)
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
