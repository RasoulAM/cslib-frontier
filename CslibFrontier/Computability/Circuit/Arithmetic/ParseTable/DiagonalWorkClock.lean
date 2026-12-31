/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DecisionRootClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalLocalRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalClockBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorIssueClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScaleMargins
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitDimensions
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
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
  `guessBitCharge_le_mul_depth`: each of the at most `h ≤ wc + 6` stages packs at most `h * 2 ^ h`
  positions, once the initial width `W0` has at most `m.log2 + 1` bits;
* `DecisionRoot.positionTicks` grows by a fixed number of steps per stage bit
  `stageBits T.fieldGrowth W0` of the width, so it is at most a coefficient `C_tpp`, fixed by the
  tables and the decision parameters, times `m.log2 + T.fieldGrowth + 12`.

The coefficient `C_tpp` enters the issue cost, so it is chosen before every other quantity.

At the border clocks the issue cost is a polynomial in the word width `wc`, and
`exists_issue_cost_threshold` fits every constant multiple of the issue bound plus `R` times the
cost under the shorter clock, for every small reservation exponent. The lanes and the digits of
the local clock are at most linear in `wc`, because `2 ^ h * m ^ (1 / 20) ≤ 16 * U < 2 ^ (wc + 4)`
for the larger clock `U` (`fits_border_clock`), so the issue bound applies at the width
`20 * (wc + 4)`. Every constant multiple of the sum of the reservation `R` and the scaled work then
eventually fits the shorter clock, which covers the premise `hwork`.

`exists_localRoom_work_schedule` combines this threshold with the schedule of the local jobs,
`exists_localRoom_schedule`, and discharges every premise of the threshold at the scales of the
schedule. Its short-clock exponent `b = ε / (4 * divisor + 200)` leaves the margins of
`diagonal_exponent_margins`. The lane capacity of `Butterfly.laneBits` and
`m ^ (1 / 20) ≤ 4 * 2 ^ (m.log2 / 20)` give the lane bound, `n ^ ε ≤ 2 * m` gives the savings,
`DiagonalRecordBounds` bounds the halo, the base and the bits of the input width and of the
directory words, and `diagonal_record_charge` bounds the payload bits, since the depth saves
`m ^ (1 / divisor)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalScheduleWork`: the work of the
  schedule at one suffix, depth, lane count and input width.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exists_diagonalWork_threshold`: at the
  border clocks, every constant multiple of the sum of the reservation and the scaled work
  eventually fits the shorter clock, for every small reservation exponent.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exists_localRoom_work_schedule`: the
  local-room schedule at a fixed short-clock exponent, with every constant multiple of the sum of
  the reservation and the scaled work at most the shorter clock.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe RecordWords.NativeLinked
open Cslib.ForMathlib.Real (half_mul_rpow_mul_le_rpow)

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

/-- At one input length, the scaled work of the diagonal schedule is at most the issue bound of
`diagonal_issue_bound`. The coefficient `C_tpp` of the position steps is fixed by the tables and
the decision parameters, and the words per position and the growth bits of one stage are scaled by
the bound `wc + 6` on the number of stages. -/
private theorem exists_diagonalWork_le_issue {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (d per : ℕ) :
    ∃ C_tpp : ℕ, ∀ {n U m wc r depth W0 Rc qDir base halo adm deg Kcard C_T energy : ℕ}
      {ε δ : ℝ},
      let h := T.inputLanes r depth
      let outB := T.outputBases depth h
      let G := guessBitCharge T T.fieldGrowth r depth h W0
      let tpp := DecisionRoot.positionTicks T i t d per W0
      (0 : ℝ) < n → h ≤ wc + 6 → m.log2 ≤ wc → qDir ≤ 2 * (m.log2 + 1) →
      ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) →
      (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ) →
      (halo : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) →
      (base : ℝ) ≤ (600 * (C_T : ℝ) + 2000) * ((wc + 6 : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) →
      W0.size ≤ m.log2 + 1 →
      (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
        ((8 * (wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ) →
      ((1000 * (wc + 1) ^ 4 * diagonalWork (outB * 2 ^ r) (outB * deg * 2 ^ r) G Rc deg qDir
          base halo wc Kcard m.log2 (h * 2 ^ h) tpp adm : ℕ) : ℝ) ≤
        (U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400))) *
          diagonalIssueCost deg Kcard adm C_T C_tpp 0
            ((wc + 6) * (guessRows T.port 0 T.degrees 1 * 8))
            ((wc + 6) * (T.nextBases 1 * Fintype.card D))
            ((wc + 6) * Nat.clog 2 (T.fieldGrowth + 1)) T.fieldGrowth energy wc := by
  refine ⟨DecisionRoot.positionTicks T i t d per 0 + 5 +
    22 * (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D), ?_⟩
  intro n U m wc r depth W0 Rc qDir base halo adm deg Kcard C_T energy ε δ
    h outB G tpp hn hw hd hq hpos hsave hhalo hbase hW0 hRc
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
  -- Each of the at most `wc + 6` stages packs at most the volume times the words of one base.
  have hG : G ≤ h * 2 ^ h * (2 * ((wc + 6) * (guessRows T.port 0 T.degrees 1 * 8) +
      (wc + 6) * (T.nextBases 1 * Fintype.card D)) * (m.log2 + 1 + T.fieldGrowth +
        (wc + 6) * Nat.clog 2 (T.fieldGrowth + 1) + 10)) := by
    have hdepth : depth ≤ wc + 6 := (T.depth_le_inputLanes r depth).trans hw
    have hgrow := Nat.mul_le_mul_right (Nat.clog 2 (T.fieldGrowth + 1)) hdepth
    calc G ≤ (wc + 6) * (h * 2 ^ h) *
          (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D) *
          (m.log2 + 1 + T.fieldGrowth + (wc + 6) * Nat.clog 2 (T.fieldGrowth + 1) + 10) :=
          (guessBitCharge_le_mul_depth T T.fieldGrowth r depth h W0).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdepth)) (by omega))
      _ ≤ 2 * _ := Nat.le_mul_of_pos_left _ Nat.two_pos
      _ = _ := by ring
  have htpp := (positionTicks_le T i t d per W0).trans
    (Nat.mul_le_mul_left _ (by omega : stageBits T.fieldGrowth W0 + 1 ≤
      m.log2 + 1 + T.fieldGrowth + 11))
  exact diagonal_issue_bound hn hw hd hq hpos hsave hhalo (hbase.trans_eq (by norm_num)) hJ
    ((Nat.mul_right_comm ..).trans_le (Nat.mul_le_mul_right deg hJ)) hG htpp hRc

/-- The lane premise of `diagonal_issue_bound` caps the lanes and the digits of the local clock by
the word width: if `2 ^ h ≤ 16 * U / m ^ (1 / 20)` and `U < 2 ^ wc`, then `2 ^ h` and
`m ^ (1 / 20)` are both at most `16 * U < 2 ^ (wc + 4)`. -/
private theorem lanes_lt_of_lt_two_pow {h m U wc : ℕ} (hU : U < 2 ^ wc)
    (hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ)) :
    h < wc + 4 ∧ m.log2 < 20 * (wc + 4) := by
  have hU' : 16 * U < 2 ^ (wc + 4) := by
    rw [pow_add]
    omega
  have hm : m ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num), div_zero] at hpos
    exact absurd hpos (not_le.mpr (by positivity))
  have hprod : ((2 ^ h : ℕ) : ℝ) * (m : ℝ) ^ (1 / 20 : ℝ) ≤ ((16 * U : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (le_div_iff₀ (by positivity)).mp hpos
  refine ⟨(Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_le_of_lt ?_ hU'),
    (Nat.log2_lt hm).mpr ?_⟩
  · exact_mod_cast (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (by norm_num))).trans hprod
  · rw [pow_mul']
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hU' (Nat.zero_le _) (by norm_num))
    have hm16 := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_two_pow)).trans hprod
    rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num), show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hm16
    exact_mod_cast hm16

/-- **The work of the diagonal schedule eventually fits the shorter clock.** Fix block tables `T`,
the decision parameters `i`, `t`, `d` and `per`, the coefficients `deg`, `Kcard`, `adm`, `C_T` and
`energy`, and exponents with `b < 1`, `2 * b < δ` and `2 * b < 7 * ε / 400`. There is `η > 0` such
that for every reservation exponent `0 < ρ < η` and every constant `C`, every large `n` satisfies
the following, at `R = 2 ^ ⌈n ^ ρ⌉₊`, the word width `wc = ⌈20 * logb 2 (n * R)⌉₊`, the larger
clock `U = ⌈R * n ^ (1 + b)⌉₊` and the shorter clock `clock = ⌊R * n ^ (1 - b)⌋₊`. Take a local
clock `m`, a suffix `r` and a depth `depth`, with `h = T.inputLanes r depth` lanes and
`outB = T.outputBases depth h` output bases, and take the `outB * 2 ^ r` jobs, the
`outB * deg * 2 ^ r` arcs, the guess bits `guessBitCharge T T.fieldGrowth r depth h W0` and the
steps `DecisionRoot.positionTicks T i t d per W0` per position. If `2 ^ h` is at most
`16 * U / m ^ (1 / 20)`, `m ^ (7 / 400)` is at least half of `n ^ (7 * ε / 400)`, the halo and
the base are at most `3 * C_T` and `600 * C_T + 1800` times `m ^ (13 / 400)`, the directory
words have at most `2 * (m.log2 + 1)` bits, the initial width `W0` has at most `m.log2 + 1` bits
and the payload bits `Rc` have the bound of `diagonal_record_charge`, then `C` times the sum
of `R` and `1000 * (wc + 1) ^ 4` times the work `diagonalWork` is at most `clock`. -/
theorem exists_diagonalWork_threshold {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (d per deg Kcard adm C_T energy : ℕ) {b ε δ : ℝ} (hb : b < 1)
    (hδ : 2 * b < δ) (hε : 2 * b < 7 * ε / 400) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let wc := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
      let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      ∀ {m r depth W0 Rc qDir base halo : ℕ},
        let h := T.inputLanes r depth
        let outB := T.outputBases depth h
        qDir ≤ 2 * (m.log2 + 1) →
        ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) →
        (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ) →
        (halo : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) →
        (base : ℝ) ≤ (600 * (C_T : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ) →
        W0.size ≤ m.log2 + 1 →
        (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
          ((8 * (wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ) →
        C * (R + 1000 * (wc + 1) ^ 4 *
          diagonalWork (outB * 2 ^ r) (outB * deg * 2 ^ r)
            (guessBitCharge T T.fieldGrowth r depth h W0) Rc deg qDir base halo wc Kcard m.log2
            (h * 2 ^ h) (DecisionRoot.positionTicks T i t d per W0) adm) ≤ clock := by
  obtain ⟨C_tpp, hWork⟩ := exists_diagonalWork_le_issue T i t d per
  -- The issue bound applies at the width `v wc`, which covers `m.log2` and `h`.
  let v (w : ℕ) := 20 * (w + 4)
  let cost (w : ℕ) := diagonalIssueCost deg Kcard adm C_T C_tpp 0
    ((v w + 6) * (guessRows T.port 0 T.degrees 1 * 8))
    ((v w + 6) * (T.nextBases 1 * Fintype.card D))
    ((v w + 6) * Nat.clog 2 (T.fieldGrowth + 1)) T.fieldGrowth energy (v w)
  have hcost : PolynomiallyBounded cost := by
    dsimp only [cost, v, diagonalIssueCost, diagonalPositionCost]
    fun_prop
  obtain ⟨η, hη, hFits⟩ := exists_issue_cost_threshold (a := 4 * δ / 3) (z := 7 * ε / 400) hb
    (by linarith only [hδ]) hε hcost
  refine ⟨η, hη, fun ρ hρ hρη C => ?_⟩
  filter_upwards [hFits ρ hρ hρη C, eventually_ge_atTop 2] with n hfit hn
  intro R wc U clock m r depth W0 Rc qDir base halo h outB hq hpos hsave hhalo hbase hW0 hRc
  rw [show 3 * (4 * δ / 3) / 4 = δ by ring] at hfit
  have hc : 0 < cost wc := by
    dsimp only [cost, diagonalIssueCost]
    positivity
  obtain ⟨hw, hd⟩ := lanes_lt_of_lt_two_pow (fits_border_clock hn hb.le) hpos
  have hbase' : (base : ℝ) ≤ (600 * (C_T : ℝ) + 2000) * ((v wc + 6 : ℕ) : ℝ) *
      (m : ℝ) ^ (13 / 400 : ℝ) :=
    hbase.trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num)
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega)))) (by positivity))
  have hRc' : (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
      ((8 * (v wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ) := by
    refine hRc.trans ?_
    dsimp only [v]
    gcongr
    omega
  have key := hWork (n := n) (U := U) (wc := v wc) (r := r) (depth := depth) (adm := adm)
    (Kcard := Kcard) (by exact_mod_cast (show 0 < n by omega))
    (show h ≤ 20 * (wc + 4) + 6 by omega) (show m.log2 ≤ 20 * (wc + 4) by omega) hq hpos hsave
    hhalo hbase' hW0 hRc'
  -- `R` is at most `R` times the cost, and the work at `wc` is at most the work at `v wc`.
  apply hfit
  rw [Nat.cast_add, add_mul, add_comm (R : ℝ)]
  refine add_le_add ((Nat.cast_le.mpr ?_).trans key)
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hc))
  dsimp only [diagonalWork, v]
  gcongr <;> omega

/-- The low lane bits of `m` cover its twentieth root up to a factor `4`:
`m < 2 ^ (m.log2 + 1) ≤ (4 * 2 ^ (m.log2 / 20)) ^ 20`. -/
private theorem rpow_le_four_mul_two_pow (m : ℕ) :
    (m : ℝ) ^ (1 / 20 : ℝ) ≤ 4 * ((2 ^ (m.log2 / 20) : ℕ) : ℝ) := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg m) (by positivity) (by norm_num),
    show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow : m ≤ (4 * 2 ^ (m.log2 / 20)) ^ 20 := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add, ← pow_mul]
    exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast hpow

/-- The work of the diagonal schedule at suffix `r`, depth `depth`, `h` lanes, input width `W`,
payload bits `Rc`, word width `wc` and local clock `m`: `diagonalWork` with the jobs
`T.outputBases depth h * 2 ^ r`, the directory words of
`Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)` bits, and the base and halo bounds of the
records. -/
@[expose] noncomputable def diagonalScheduleWork {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (d per deg adm card hdrBound r depth h W Rc wc m : ℕ) : ℕ :=
  let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
  let outB := T.outputBases depth h
  diagonalWork (outB * 2 ^ r) (outB * deg * 2 ^ r) (guessBitCharge T T.fieldGrowth r depth h W)
    Rc deg q (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W) q wc
      hdrBound) (unionLengthBound T T.fieldGrowth depth W) wc card m.log2 (h * 2 ^ h)
    (DecisionRoot.positionTicks T i t d per W) adm

/-- **The local-room schedule, with its work on the shorter clock.** Fix the tables `T`, the claim
length `card`, a `threshold`, the processor constants `c_loc` and `d_loc`, the register count `rV`
and the header bound `hdrBound` of `exists_localRoom_schedule`, the decision parameters `i`, `t`,
`d` and `per` and the coefficients `deg` and `adm` of `exists_diagonalWork_threshold`, and a real
constant `C_en`, and let `ε = 1 / (d_loc + 1)`. There are a constant `C`, a depth divisor, a
short-clock exponent `0 < b < 1` and `η > 0` such that for every reservation exponent `0 < ρ < η`
and every constant `k`, every large `n` satisfies the following at the scales of
`exists_localRoom_schedule` with this `b` and at the shorter clock `clock = ⌊R * n ^ (1 - b)⌋₊`:
`threshold ≤ m`, the depth is positive, the private bucket has `BorderBucketBounds`, the local
jobs have room (`DiagonalJobRoom`), the records have the bounds `DiagonalRecordBounds` with the
constant `C`, and some suffix `r` has `h` input lanes and the work fits the clock there. The work
is that of `exists_diagonalWork_threshold` with `card` claim words, the directory words `q` of
`DiagonalRecordBounds.directory`, the base and the halo that `DiagonalRecordBounds` bounds, the
port width `W` as the initial width, and the payload bits
`Rc = diagonalRecordCharge h W deg depth C_en` of `diagonal_record_charge`: `k` times the sum
of `R` and `1000 * (wc + 1) ^ 4` times `diagonalScheduleWork` is at most `clock`. So the
conclusion is that of `exists_localRoom_schedule` at this `b`, without its saving conjunct, which
pays for the payload bits, and with its suffix moved into the work clause. -/
theorem exists_localRoom_work_schedule {K D : Type} [Fintype D] (T : BlockTables K D)
    (card threshold c_loc d_loc rV hdrBound : ℕ) (i t : Params) (d per deg adm : ℕ) (C_en : ℝ) :
    let ε : ℝ := 1 / ((d_loc + 1 : ℕ) : ℝ)
    ∃ C divisor : ℕ, ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let m := ⌊(n : ℝ) ^ ε⌋₊
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
        let h := Butterfly.laneBits (2 * U) low
        let kBus := RowAdjacency.busWidth 115 wc 0 U
        let W := PhysicalBucket.inputPortSize h low 115 kBus wc
        let Rc := diagonalRecordCharge h W deg depth C_en
        threshold ≤ m ∧ 0 < depth ∧ BorderBucketBounds m h low kBus wc ∧
          DiagonalJobRoom T card depth W rV wc m hdrBound c_loc d_loc n ∧
          DiagonalRecordBounds T C n wc m depth h W hdrBound ∧
          ∃ r, T.inputLanes r depth = h ∧
            k * (R + 1000 * (wc + 1) ^ 4 *
              diagonalScheduleWork T i t d per deg adm card hdrBound r depth h W Rc wc m) ≤
                clock := by
  intro ε
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d_loc) (by positivity)
  obtain ⟨C, divisor, hDiv, η₀, hη₀, hRoom⟩ :=
    exists_localRoom_schedule T card (max threshold 1) c_loc d_loc rV hdrBound
  have hDivR : (0 : ℝ) < divisor := Nat.cast_pos.mpr hDiv
  -- The short-clock exponent leaves the margins that the work threshold asks for.
  let b : ℝ := ε / (4 * divisor + 200)
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hε1, hDivR])
  obtain ⟨hδ, h80⟩ := diagonal_exponent_margins hε hDivR le_rfl
  obtain ⟨η₁, hη₁, hWork⟩ := exists_diagonalWork_threshold T i t d per deg card adm C
    ⌈C_en⌉₊ (ε := ε) (δ := ε / divisor) hb1 (by linarith only [hδ, hb0])
    (by linarith only [h80, hb0, hε])
  refine ⟨C, divisor, b, hb0, hb1, min η₀ η₁, lt_min hη₀ hη₁, fun ρ hρ hη k => ?_⟩
  filter_upwards [hRoom ρ hρ (hη.trans_le (min_le_left ..)),
    hWork ρ hρ (hη.trans_le (min_le_right ..)) k, eventually_ge_atTop 1] with n hRoom hWork hn
  intro R wc m low depth U clock h kBus W Rc
  obtain ⟨hTh, hDepth, ⟨r, hr⟩, hSav, hProf, jobs, records⟩ := hRoom b hb0.le hb1.le
  refine ⟨(le_max_left ..).trans hTh, hDepth, hProf, jobs, records, r, hr, ?_⟩
  have hm1 : 1 ≤ m := (le_max_right ..).trans hTh
  have hmn : m ≤ n := (floor_rpow_localClock hε.ne' hε1 n).2
  have hfloor : (n : ℝ) ^ ε ≤ 2 * m := by
    linarith only [(floor_rpow_localClock hε.ne' hε1 n).1, (Nat.one_le_cast (α := ℝ)).mpr hm1]
  -- The lanes and one bucket fit in `4 * U`, which bounds `2 ^ h` against `2 ^ low` and `m`.
  have hnU : n ≤ U := Nat.cast_le.mp <| (Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hn)
    (le_add_of_nonneg_right hb0.le)).trans ((le_mul_of_one_le_left (by positivity)
      (Nat.one_le_cast.mpr Nat.one_le_two_pow)).trans (Nat.le_ceil _))
  have hlow : 2 ^ low ≤ m :=
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self m.log2 20)).trans (Nat.log2_self_le (by omega))
  have hc := (Butterfly.capacity_laneBits (2 * U) low).2
  rw [max_eq_left ((hlow.trans (hmn.trans hnU)).trans (Nat.le_mul_of_pos_left _ two_pos)),
    pow_add, ← Nat.mul_assoc] at hc
  have hLane : ((2 ^ h : ℕ) : ℝ) ≤ 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hc)
  have hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) := hLane.trans <| by
    rw [show 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ) = 16 * U / (4 * ((2 ^ low : ℕ) : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (rpow_le_four_mul_two_pow m)
  -- The depth saves `n ^ (ε / divisor)`, which pays for the payload bits.
  have hSave : (1 / 2 : ℝ) * (n : ℝ) ^ (ε / divisor) ≤ (m : ℝ) ^ (divisor : ℝ)⁻¹ := by
    simpa only [div_eq_mul_inv] using half_mul_rpow_mul_le_rpow (Nat.cast_nonneg n) hfloor
      (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hDiv))
  have hRc := diagonal_record_charge (Rc := Rc) (deg := deg) (C_en := C_en)
    (by exact_mod_cast hn) (((Nat.le_add_right h low).trans hProf.clockWidth).trans
      (by omega : wc + 1 ≤ wc + 6))
    ((PhysicalBucket.inputPortSize_le hProf.clockWidth hProf.busWidth).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))) hLane (hSave.trans hSav)
    le_rfl
  have h400 : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ) := by
    simpa only [show 7 * ε / 400 = ε * (7 / 400) by ring] using
      half_mul_rpow_mul_le_rpow (Nat.cast_nonneg n) hfloor (by norm_num) (by norm_num)
  have key := hWork (r := r) (depth := depth)
    (records.directory.trans (Nat.le_mul_of_pos_left _ (by decide))) (hr ▸ hpos) h400
    records.halo records.base records.size hRc
  rw [hr] at key
  exact key

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
