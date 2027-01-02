/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactHeadGrowth
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerVerdict
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The local-room schedule of the diagonal verifier

The diagonal verifier runs its local jobs at a local clock `m = ⌊n ^ ε⌋₊`, for
`ε = 1 / (d_loc + 1)`, at the depth `⌈log₂ m / divisor⌉₊` of a fixed divisor, and with the input
width `W` of a port of the private bucket. Three theorems take the room of these jobs as premises:
`NativeLocalJob.freeDiagramCoefficient_eq_localGuardFlatSum` takes the witness cap
`localPadded T depth W ≤ clockRoot m ^ 10`, the copy bound `T.localCopyBound depth W < 2 ^ m.log2`
and the job budget `c_loc * (J + 1) ^ d_loc ≤ n ^ 20` of the job length `J`,
`NativeLocalJob.diagonal_segment_bounds` asks that the job length is at most
`n.sqrt`, and `NativeLocalJob.exists_localProcessor` asks that
`c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20`. This file chooses the divisor and the
scales once, before the border exponents, so that all of them hold together with the bounds that
the static tables of the verifier need.

The witness cap is `NativeLocalJob.localPadded`: the operation count of the compact head times
`1024 * (compileCeiling T depth W W + 1)`. The tenth root `q` of the compile ceiling satisfies
`(q + 1) ^ 10 ≤ 1024 * (compileCeiling T depth W W + 1)`, so every recipe has at most
`localPadded T depth W` hidden bits (`NativeLocalJob.hidden_le_localPadded`).

Every structural count of the tables at depth `depth` (the union halo, the compact head, the
compile ceiling, the witness cap, the claim copies, the field growth, the divisor power, the
layouts and the output bases) is at most a constant `C` of the tables times a small power of
`A = b ^ depth`, for one base `b` of the tables, and a factor of `W`. The depth is chosen so that
`A ^ 40` fits in one bucket of `2 ^ (m.log2 / 20)` rows, so `A ≤ m ^ (1 / 800)`, and a port has
`W + 1 ≤ m ^ (1 / 8)`. Then the job length plus one is at most `m ^ (1 / 4)`, which is at most
`n.sqrt`, and `c_loc * (m ^ (1 / 4)) ^ d_loc ≤ n ^ 20` once `m` covers `c_loc`. The proofs write
every scale as a power of `z = m ^ (1 / 800)`.

## Main definitions

* `NativeLocalJob.localPadded`: the witness cap of the local jobs.
* `NativeLocalJob.DiagonalJobRoom`: the room of the local jobs at one depth, width and clock.
* `NativeLocalJob.DiagonalRecordBounds`: the bounds on the base records, the halos and the copies
  that the static tables use.
* `NativeLocalJob.DiagonalDirectoryFits`: the word bounds for decoding a layout of record-bounded
  tables and checking its directory.

## Main results

* `NativeLocalJob.hidden_le_localPadded`: every recipe of a summand has at most
  `localPadded T depth W` hidden bits.
* `NativeLocalJob.exists_localPadded_le`: the witness cap is at most a constant of the tables
  times `(T.growthBase ^ depth) ^ 4 * (W + 1)`.
* `NativeLocalJob.DiagonalRecordBounds.diagonalDirectoryFits`: the directory of record-bounded
  tables fits one word.
* `NativeLocalJob.exists_localRoom_schedule`: the choice of the constant, the depth divisor and the
  scales, with room for the local jobs, the records and the private bucket.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.ForMathlib.Real (half_mul_rpow_mul_le_rpow)
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-! ### The witness cap -/

/-- **The witness cap of the local jobs** at depth `depth` and input width `W`: the operation
count `iterOpsCountBound T.degrees depth` of a compact head times
`1024 * (compileCeiling T depth W W + 1)`. -/
@[expose] def localPadded {K D : Type} [Fintype D] (T : BlockTables K D) (depth W : ℕ) : ℕ :=
  iterOpsCountBound T.degrees depth * (1024 * (compileCeiling T depth W W + 1))

/-- The compile ceiling is at most the witness cap, since a compact head has at least one
operation. -/
theorem compileCeiling_le_localPadded {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth W : ℕ) : compileCeiling T depth W W ≤ localPadded T depth W := by
  have h1 : 1 ≤ iterOpsCountBound T.degrees depth := by
    cases depth <;> simp only [iterOpsCountBound] <;> omega
  unfold localPadded
  nlinarith

section Hidden

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  {scalar : Fin card → K} {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The hidden width of a recipe is at most the witness cap.** Let `hd` be the decision tree of
an iteration whose summands follow the fixed grid (`fixed`), with input widths at most `W`,
invariant under translation by the input lane of a terminal position `x` (`hN`), and whose guess
tapes fit the public widths from `W` (`fits`), and let `scalar` be injective. Then the recipe of
the local data of a summand `j` at `x`, in any bank `bank`, has at most `localPadded T depth W`
hidden bits. -/
theorem hidden_le_localPadded (hinj : Function.Injective scalar) {W : ℕ}
    (fits : ∀ i, TapeFits T e T.fieldGrowth r depth k W (dec.write i))
    (hd : T.IterationDecision v r depth L N I F M paths dec)
    (x : NumberedPosition (T.outputBases depth k) r)
    (hN : ∀ a, N.width (shiftNum (T.iterationLaneEmbed r depth x.2) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W) (j : I)
    (bank : ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).prepared
      (RecordFamily.original _)).ScalarBank x scalar) :
    ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed j)).extract
      (laneOrders canonicalOrders) x bank).recipe.hidden ≤ localPadded T depth W := by
  let c := compileCeiling T depth W W
  obtain ⟨q, hq, hc_lt⟩ : ∃ q, q ^ 10 ≤ c ∧ c < (q + 1) ^ 10 :=
    ⟨_, Nat.pow_nthRoot_le (.inl (by decide)), Nat.lt_pow_nthRoot_add_one (by decide) c⟩
  have hroot : (q + 1) ^ 10 ≤ 1024 * (c + 1) := by
    have := add_pow_le (Nat.zero_le q) (Nat.zero_le 1) 10
    norm_num at this
    omega
  exact (hidden_extract_le e scalar fixed hinj fits hd x hN hW hc_lt.le j bank).trans
    (Nat.mul_le_mul_left _ hroot)

end Hidden

/-! ### The room of the jobs and the records -/

/-- **The room of the local jobs** at depth `depth`, input width `W` and local clock `m`: the
witness cap `localPadded T depth W` is at most `clockRoot m ^ 10`, and the job length `J` at the
base bound `diagonalBaseLength`, the lane bits `m.log2 / 20`, claim words of `m.log2` bits and
directory words of `q = ⌈log₂ (T.fieldGrowth ^ depth * (W + 1) + 1)⌉` bits satisfies
`J ≤ n.sqrt` and `c_loc * (J + 1) ^ d_loc ≤ n ^ 20`. These are premises of
`freeDiagramCoefficient_eq_localGuardFlatSum`, `diagonal_segment_bounds` and
`exists_localProcessor`, at the choices of the schedule. -/
structure DiagonalJobRoom {K D : Type} [Fintype D] (T : BlockTables K D)
    (card depth W rV wc m hdrBound c_loc d_loc n : ℕ) : Prop where
  /-- The witness cap is at most `clockRoot m ^ 10`. -/
  padded : localPadded T depth W ≤ clockRoot m ^ 10
  /-- The job length `J` is at most `n.sqrt`, and `c_loc * (J + 1) ^ d_loc ≤ n ^ 20`. -/
  budget :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let J := diagonalJobLength T depth W (diagonalBaseLength T depth W W.size (clockRoot m) m
      (localPadded T depth W) q wc hdrBound) rV wc (m.log2 / 20) card m.log2 q
    J ≤ n.sqrt ∧ c_loc * (J + 1) ^ d_loc ≤ n ^ 20

/-- **The bounds on the records** at depth `depth`, input width `W`, local clock `m` and `h` lane
bits, with a constant `C`: the propagated width `(T.fieldGrowth + 1) ^ depth * (W + 1)` is at most
`m`, the copy bound is below `2 ^ m.log2`, the halo and the base are at most `3 * C` and
`600 * C + 1800` times `m ^ (13 / 400)`, and the layouts times the output bases times the base and
the halo are at most `(wc + 1) * n`. In the schedule, `C` is the largest growth coefficient of
the tables, the structural counts are at most `C` times powers of `A = b ^ depth`, and with
`z = m ^ (1 / 800)` we have `A ≤ z`, `m.size ≤ z ^ 2` and `m ^ (13 / 400) = z ^ 26`; `3 * C`
rounds up the halo bound `C * z ^ 3 * (2 * z ^ 2)` of `BlockTables.unionLengthBound_le` with
`W.size + depth + 1 ≤ 2 * m.size`; and `600 * C + 1800` rounds up the terms of
`diagonalBaseLength`, which sum to at most `(64 * C + 1514) * z ^ 26`. -/
structure DiagonalRecordBounds {K D : Type} [Fintype D] (T : BlockTables K D)
    (C n wc m depth h W hdrBound : ℕ) : Prop where
  /-- The propagated width is at most `m`. -/
  width : (T.fieldGrowth + 1) ^ depth * (W + 1) ≤ m
  /-- Every claim coordinate is below `2 ^ m.log2`. -/
  copies : T.localCopyBound depth W < 2 ^ m.log2
  /-- The halo bound is at most `3 * C * m ^ (13 / 400)`. -/
  halo : (unionLengthBound T T.fieldGrowth depth W : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ)
  /-- The base bound is at most `(600 * C + 1800) * m ^ (13 / 400)`. -/
  base :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W) q wc hdrBound :
        ℝ) ≤ (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ)
  /-- The base records and halos of all layouts and outputs fit `(wc + 1) * n`. -/
  tables :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    2 ^ (depth * T.degrees.length) * T.outputBases depth h *
        (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W) q wc
          hdrBound + unionLengthBound T T.fieldGrowth depth W) ≤ (wc + 1) * n

namespace DiagonalRecordBounds

variable {K D : Type} [Fintype D] {T : BlockTables K D} {C n wc m depth h W hdrBound : ℕ}

/-- The input width has at most `m.log2 + 1` bits, since `W < (T.fieldGrowth + 1) ^ depth * (W + 1)
≤ m`. -/
theorem size (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) :
    W.size ≤ m.log2 + 1 :=
  Nat.size_le.mpr (((Nat.lt_succ_self W).trans_le ((Nat.le_mul_of_pos_left _
    (Nat.pow_pos (Nat.succ_pos _))).trans records.width)).trans Nat.lt_log2_self)

/-- The directory words have at most `m.log2 + 1` bits: their width
`Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)` is at most the bits of the propagated width. -/
theorem directory (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) :
    Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ m.log2 + 1 :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.succ_le_of_lt (((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_succ _) depth)).trans records.width).trans_lt Nat.lt_log2_self))

/-- The depth is at most `m.log2`, since `2 ^ depth ≤ (T.fieldGrowth + 1) ^ depth * (W + 1) ≤ m`. -/
theorem depth_le (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) :
    depth ≤ m.log2 := by
  have hfg : 0 < T.fieldGrowth := by
    unfold fieldGrowth
    positivity
  have hm : 2 ^ depth ≤ m := ((Nat.pow_le_pow_left (by omega) depth).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos W))).trans records.width
  exact (Nat.le_log2 ((Nat.two_pow_pos depth).trans_le hm).ne').mpr hm

/-- The output bases number at most `n`: every output base holds a base record of more than `wc`
words, and the records of all outputs fit `(wc + 1) * n`. -/
theorem outputBases_le (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) :
    T.outputBases depth h ≤ n := by
  have hBase : wc + 1 ≤ diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W)
      (Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)) wc hdrBound := by
    unfold diagonalBaseLength
    omega
  refine (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (depth * T.degrees.length))).trans
    (Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_left _ (hBase.trans (Nat.le_add_right ..))).trans
      records.tables).trans_eq (Nat.mul_comm _ _)) (Nat.succ_pos wc))

end DiagonalRecordBounds

/-! ### The directory words -/

section DirectoryFits

open Cslib.WordRAM (Fits)

variable {K D : Type} [Fintype D] {T : BlockTables K D}

/-- The word bounds for decoding a layout of the tables `T` and checking its directory, at depth
`depth`, `h` lanes, input width `W`, suffix `r` and degree `deg`, with word width `wc`, local
clock `m`, input length `n`, `R` active words and an admission work of constant `adm` and
exponent `e`. -/
structure DiagonalDirectoryFits (T : BlockTables K D) (adm e n R wc m depth h W r deg : ℕ) :
    Prop where
  /-- The packing stage fits the word. -/
  stage : stageBits T.fieldGrowth W + depth * Nat.clog 2 (T.fieldGrowth + 1) + 2 ≤ wc
  /-- The admission work of the decision tree fits the word. -/
  decision : Fits wc (adm * (n * R * (wc + 1) ^ 2 + 1) *
    (h + depth + (T.fieldGrowth + 1) ^ depth * (W + 1) + T.outputBases depth h + 10) ^ e)
  /-- The scan over the `T.outputBases depth h * deg * 2 ^ r` arcs fits the word. -/
  arcs : Fits wc (T.outputBases depth h * deg * 2 ^ r *
    2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1))
  /-- The scan over the `T.outputBases depth h * 2 ^ r` numbered positions fits the word. -/
  totals : Fits wc (T.outputBases depth h * 2 ^ r * 2 ^ m.log2)

/-- The packing stage of record-bounded tables takes `O(log m)` bits, so it fits a word that
holds `4 * (2 * (m + 1)) ^ (g + 1)` for the growth bits `g = Nat.clog 2 (T.fieldGrowth + 1)`. -/
private theorem DiagonalRecordBounds.stage_le {C n wc m depth h W hdrBound : ℕ}
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) (hm0 : m ≠ 0)
    (hroom : Fits wc (4 * (2 * (m + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1))) :
    stageBits T.fieldGrowth W + depth * Nat.clog 2 (T.fieldGrowth + 1) + 2 ≤ wc := by
  have hW : Nat.clog 2 (W + 1) ≤ m.log2 + 1 :=
    (Nat.clog_le_of_le_pow (Nat.lt_size_self W)).trans records.size
  have hd : depth * Nat.clog 2 (T.fieldGrowth + 1) ≤ m.log2 * Nat.clog 2 (T.fieldGrowth + 1) :=
    Nat.mul_le_mul_right _ records.depth_le
  have hexp : (m.log2 + 1) * (Nat.clog 2 (T.fieldGrowth + 1) + 1) =
      m.log2 * Nat.clog 2 (T.fieldGrowth + 1) + m.log2 + Nat.clog 2 (T.fieldGrowth + 1) + 1 := by
    ring
  have hL : 2 ^ (m.log2 + 1) ≤ 2 * (m + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 ((Nat.log2_self_le hm0).trans (Nat.le_succ m))
  refine (hroom.lt_of_pow_le ?_).le
  calc
    _ ≤ 2 ^ (2 + (m.log2 + 1) * (Nat.clog 2 (T.fieldGrowth + 1) + 1)) :=
      Nat.pow_le_pow_right (by decide) (by unfold stageBits; omega)
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hL _)

/-- The admission work of record-bounded tables is at most `(n * R) ^ 2`: its size factor is at
most `5 * n`, and `R` pays for the constant, the size polynomial and the word factor. -/
private theorem DiagonalRecordBounds.admission_le {C n wc m depth h W hdrBound adm e R : ℕ}
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) (hn : 10 ≤ n) (hm : m ≤ n)
    (hR : adm * (5 * n) ^ e * ((wc + 1) ^ 2 + 1) ≤ R) :
    adm * (n * R * (wc + 1) ^ 2 + 1) *
      (h + depth + (T.fieldGrowth + 1) ^ depth * (W + 1) + T.outputBases depth h + 10) ^ e ≤
        (n * R) ^ 2 := by
  rcases Nat.eq_zero_or_pos adm with rfl | hadm
  · simp
  have hR1 : 1 ≤ R := le_trans (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.mul_ne_zero hadm.ne' (pow_ne_zero _ (by omega))) (by positivity))) hR
  have hS : h + depth + (T.fieldGrowth + 1) ^ depth * (W + 1) + T.outputBases depth h + 10 ≤
      5 * n := by
    have := records.depth_le
    have := records.width
    have := records.outputBases_le
    have := T.le_outputBases depth h
    have := Nat.log2_le_self m
    omega
  have hnR : 1 ≤ n * R := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  calc
    _ ≤ adm * (n * R * ((wc + 1) ^ 2 + 1)) * (5 * n) ^ e := by
      gcongr
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ = (n * R) * (adm * (5 * n) ^ e * ((wc + 1) ^ 2 + 1)) := by ring
    _ ≤ (n * R) * (n * R) := Nat.mul_le_mul_left _ (hR.trans (Nat.le_mul_of_pos_left R (by omega)))
    _ = (n * R) ^ 2 := (sq _).symm

/-- **The directory of record-bounded tables fits one word.** Let `wc ≤ n` and `m ≤ n`, and let
`R` pay for the stage polynomial `4 * (2 * (n + 1)) ^ (g + 1)` of the growth bits
`g = Nat.clog 2 (T.fieldGrowth + 1)`, the degree `deg` and the admission polynomial
`adm * (5 * n) ^ e * ((n + 1) ^ 2 + 1)`. If the jobs `T.outputBases depth h * 2 ^ r` number at
most `n * R` and `2 * (n * R) ^ 2` fits `wc`, then the packing stage, the admission work and both
directory scans fit `wc`. The stage has `O(log m)` bits, the size factor of the admission work is
at most `5 * n`, and every directory word is at most `2 * (n * R) ^ 2`. -/
theorem DiagonalRecordBounds.diagonalDirectoryFits
    {C n wc m depth h W hdrBound adm e R r deg : ℕ}
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound) (hwc : wc ≤ n) (hm : m ≤ n)
    (hpay : 4 * (2 * (n + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) + deg +
      adm * (5 * n) ^ e * ((n + 1) ^ 2 + 1) ≤ R)
    (hjobs : T.outputBases depth h * 2 ^ r ≤ n * R) (hfit : Fits wc (2 * (n * R) ^ 2)) :
    DiagonalDirectoryFits T adm e n R wc m depth h W r deg := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp
    ((Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos W)).trans_le records.width)
  have h4 : 2 * (n + 1) ≤ (2 * (n + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) :=
    Nat.le_self_pow (by omega) _
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  have hRnR : R ≤ n * R := Nat.le_mul_of_pos_left R (by omega)
  -- `R ≥ 16` and `hfit` give `9 < wc`, so `10 ≤ n`.
  have hn : 10 ≤ n := by
    have h16 : 16 ≤ n * R := (by omega : 16 ≤ R).trans hRnR
    have h256 := Nat.pow_le_pow_left h16 2
    have := hfit.lt_of_pow_le (k := 9) (by omega)
    omega
  have hstage : 4 * (2 * (m + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) ≤
      4 * (2 * (n + 1)) ^ (Nat.clog 2 (T.fieldGrowth + 1) + 1) := by
    gcongr
  have hR : adm * (5 * n) ^ e * ((wc + 1) ^ 2 + 1) ≤ adm * (5 * n) ^ e * ((n + 1) ^ 2 + 1) := by
    gcongr
  have hdig : 2 ^ m.log2 ≤ n := (Nat.log2_self_le hm0).trans hm
  have hq : 2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ n * 2 := by
    refine (Nat.pow_le_pow_right (by decide) records.directory).trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ hdig
  have harcs : T.outputBases depth h * deg * 2 ^ r *
      2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ 2 * (n * R) ^ 2 := by
    rw [Nat.mul_right_comm (T.outputBases depth h)]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hjobs (by omega : deg ≤ R)) hq).trans_eq (by ring)
  have htotals : T.outputBases depth h * 2 ^ r * 2 ^ m.log2 ≤ (n * R) ^ 2 :=
    sq (n * R) ▸ Nat.mul_le_mul hjobs (hdig.trans (Nat.le_mul_of_pos_right n (by omega)))
  exact ⟨records.stage_le hm0 (hfit.of_le (hstage.trans (by omega))),
    hfit.of_le ((records.admission_le hn hm (hR.trans (by omega))).trans (by omega)),
    hfit.of_le harcs, hfit.of_le (htotals.trans (by omega))⟩

end DirectoryFits

/-! ### Structural growth -/

/-- The base of the structural bounds: the largest of `BlockTables.growthBase`, the field growth
plus one, the layout factor `2 ^ T.degrees.length` and the next bases of one block. -/
private def localGrowthBase {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max T.growthBase (max (T.fieldGrowth + 1) (max (2 ^ T.degrees.length) (T.nextBases 1)))

/-- `compileCeiling` is at most a constant of the tables times the width bound plus the word
bound plus one: each of its three terms is affine in these two bounds. -/
private theorem compileCeiling_le_mul {K D : Type} [Fintype D] (T : BlockTables K D)
    (k W Wd : ℕ) :
    compileCeiling T k W Wd ≤ (qtyValFactor T +
      (2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) * (2 ^ T.port + T.power + 1) +
      2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum * (T.grid.power + 1)) *
        (T.fieldGrowth ^ k * (W + 1) +
          2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1)) + 1) := by
  dsimp only [compileCeiling, qtyCeiling]
  generalize T.fieldGrowth ^ k * (W + 1) = Wm
  generalize 2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1)) = Wo
  -- Each cap is at most its coefficient times `X = Wm + Wo + 1`.
  have cap (c : ℕ) : (Wm + 1) * c + Wo ≤ (c + 1) * (Wm + Wo + 1) := by
    have := Nat.mul_le_mul_left c (show Wm + 1 ≤ Wm + Wo + 1 by omega)
    rw [Nat.mul_comm (Wm + 1), Nat.add_mul, Nat.one_mul]
    omega
  have refresh : max (2 ^ T.port * Wm) ((Wm + 1) * T.power + Wo) ≤
      (2 ^ T.port + T.power + 1) * (Wm + Wo + 1) :=
    max_le ((Nat.mul_le_mul_left _ (show Wm ≤ Wm + Wo + 1 by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))) ((cap T.power).trans (Nat.mul_le_mul_right _
        ((Nat.le_add_left _ _).trans_eq (Nat.add_assoc ..).symm)))
  refine max_le (Nat.mul_le_mul_right _ (by omega))
    (max_le ?_ (Turing.MultiTapeTM.listMax_le fun i hi => ?_))
  · refine (Nat.mul_le_mul_left _ refresh).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : 2 ^ i ≤ ((T.degrees ++ [T.port]).map (2 ^ ·)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_mem_tail hi))
    refine (Nat.mul_le_mul (show 2 ^ i + 2 ^ i ≤ 2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum
      by omega) (cap T.grid.power)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)


/-- **Growth of the witness cap.** The witness cap `localPadded T t W` is at most a constant of the
tables times `(T.growthBase ^ t) ^ 4 * (W + 1)`: the operation count is at most a constant times
`T.growthBase ^ t`, and the compile ceiling at most a constant times
`(T.growthBase ^ t) ^ 3 * (W + 1)`. -/
theorem exists_localPadded_le {K D : Type} [Fintype D] (T : BlockTables K D) :
    ∃ C : ℕ, ∀ t W : ℕ, localPadded T t W ≤ C * (T.growthBase ^ t) ^ 4 * (W + 1) := by
  set b := T.growthBase
  have hb2 : 2 ≤ b := T.two_le_iterationFactor.trans ((le_max_left ..).trans (le_max_right ..))
  have hfgb : T.fieldGrowth ≤ b := le_max_left ..
  have h4 : 2 * 2 * b ≤ b ^ 3 := (Nat.mul_le_mul (Nat.mul_le_mul hb2 hb2) le_rfl).trans_eq (by ring)
  have hg : 2 ^ Nat.clog 2 (T.fieldGrowth + 1) ≤ b ^ 3 :=
    (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans (by omega)
  let K_c := qtyValFactor T +
    (2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) * (2 ^ T.port + T.power + 1) +
    2 * ((T.degrees ++ [T.port]).map (2 ^ ·)).sum * (T.grid.power + 1)
  refine ⟨(blockOpsCountBound T.degrees + 1) * (1024 * (K_c * (2 * b ^ 3 + 2) + 1)),
    fun t W => ?_⟩
  have hP : 1 ≤ (b ^ t) ^ 3 * (W + 1) :=
    Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.succ_pos W)
  have hX : T.fieldGrowth ^ t * (W + 1) +
      2 ^ (stageBits T.fieldGrowth W + t * Nat.clog 2 (T.fieldGrowth + 1)) + 1 ≤
      (2 * b ^ 3 + 2) * ((b ^ t) ^ 3 * (W + 1)) := by
    have hWo : 2 ^ (stageBits T.fieldGrowth W + t * Nat.clog 2 (T.fieldGrowth + 1)) ≤
        b ^ 3 * (2 * (W + 1)) * (b ^ t) ^ 3 := by
      rw [stageBits, pow_add, pow_add, Nat.mul_comm t, pow_mul, pow_right_comm b t 3]
      exact Nat.mul_le_mul (Nat.mul_le_mul hg
        (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _))) (Nat.pow_le_pow_left hg t)
    have h1 := Nat.mul_le_mul_right (W + 1) ((Nat.pow_le_pow_left hfgb t).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) (b ^ t)))
    nlinarith
  have hOps := iterOpsCountBound_le_mul_pow hb2 (T.divisor_le_iterationFactor.trans
    ((le_max_left ..).trans (le_max_right ..))) t
  have hCeil := (compileCeiling_le_mul T t W W).trans (Nat.mul_le_mul_left K_c hX)
  calc localPadded T t W
      ≤ (blockOpsCountBound T.degrees + 1) * b ^ t *
        (1024 * ((K_c * (2 * b ^ 3 + 2) + 1) * ((b ^ t) ^ 3 * (W + 1)))) := by
        unfold localPadded
        refine Nat.mul_le_mul hOps (Nat.mul_le_mul_left 1024 ?_)
        nlinarith [hP]
    _ = _ := by ring

/-- The structural bounds at depth `depth` and input width `W`, for a factor `A` that may grow
with the depth and a coefficient `C` fixed by the tables. -/
private structure LocalStructureBounds {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth W A C : ℕ) : Prop where
  halo : unionLengthBound T T.fieldGrowth depth W ≤ C * A ^ 3 * (W.size + depth + 1)
  head : compactHeadSizeBound T depth W ≤ C * A ^ 7 * (W.size + depth + 1) ^ 4
  padded : localPadded T depth W ≤ C * A ^ 4 * (W + 1)
  copies : T.localCopyBound depth W ≤ C * A ^ 2 * (W + 1)
  width : (T.fieldGrowth + 1) ^ depth ≤ A
  divisor_le : divisor T.degrees ^ depth ≤ A
  layouts : 2 ^ (depth * T.degrees.length) ≤ A
  outputs : ∀ n, T.outputBases depth n ≤ n * A

/-- Every structural count is at most a constant of the tables times a small power of
`localGrowthBase T ^ depth` and a factor of the width. -/
private theorem exists_local_structural_bounds {K D : Type} [Fintype D] (T : BlockTables K D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ depth W : ℕ,
      LocalStructureBounds T depth W (localGrowthBase T ^ depth) C := by
  set B := localGrowthBase T
  have hB : localGrowthBase T ≤ B := le_rfl
  simp only [localGrowthBase, max_le_iff] at hB
  obtain ⟨hG, hfgB, hlayB, hnbB⟩ := hB
  obtain ⟨C_pad, hPad⟩ := exists_localPadded_le T
  set C := max 1 (max (blockRowFactor T.port T.degrees * (8 + 2 ^ T.port * Fintype.card D) *
    (Nat.clog 2 (T.fieldGrowth + 1) + 1)) (max (65000 * T.compactHeadGrowthCoeff ^ 5)
    (max C_pad (2 * (1 + shrinksMapCountBound T.degrees))))) with hC
  have hmax := hC.ge
  simp only [max_le_iff] at hmax
  obtain ⟨h1, hUnion, hHead, hPadC, hCopy⟩ := hmax
  refine ⟨C, h1, fun depth W => ⟨(T.unionLengthBound_le T.fieldGrowth depth W).trans ?_,
    (T.compactHeadSizeBound_le depth W).trans ?_, (hPad depth W).trans ?_,
    (T.localCopyBound_le depth W).trans ?_, Nat.pow_le_pow_left hfgB depth,
    Nat.pow_le_pow_left (T.divisor_le_iterationFactor.trans
      ((le_max_left ..).trans ((le_max_right ..).trans hG))) depth, ?_,
    fun n => T.outputBases_eq_mul_pow .. ▸ Nat.mul_le_mul_left n (Nat.pow_le_pow_left hnbB depth)⟩⟩
  rotate_left 4
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlayB depth
  all_goals have := Nat.pow_le_pow_left hG depth
  all_goals gcongr

/-! ### The bounds at one scale -/

/-- The halo and the base at one scale `z` with `m ^ e = z ^ k` whenever `800 * e = k`: given
the structural bounds at `A = localGrowthBase T ^ depth ≤ z`, the propagated width at most `m`,
`m.size ≤ z ^ 2`, `wc + 1 ≤ 2 * z ^ 10` and the constants below `z`, the halo is at most
`3 * C * z ^ 26` and the base at most `(600 * C + 1800) * z ^ 26`. -/
private theorem lengths_of_scale {K D : Type} [Fintype D] (T : BlockTables K D)
    {C wc m depth W hdrBound : ℕ} {z : ℝ}
    (growth : LocalStructureBounds T depth W (localGrowthBase T ^ depth) C)
    (hz : 603 * (C : ℝ) + 1800 + 4 * hdrBound + 8 ≤ z)
    (hzk : ∀ (k : ℕ) {e : ℝ}, 800 * e = k → (m : ℝ) ^ e = z ^ k)
    (hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ z) (hLog : (m.size : ℝ) ≤ z ^ 2)
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * z ^ 10)
    (hwidth : (T.fieldGrowth + 1) ^ depth * (W + 1) ≤ m) (hpad : localPadded T depth W ≤ m) :
    (unionLengthBound T T.fieldGrowth depth W : ℝ) ≤ 3 * C * z ^ 26 ∧
      (diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W)
        (Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)) wc hdrBound : ℝ) ≤
        (600 * C + 1800) * z ^ 26 := by
  have hz1 : (1 : ℝ) ≤ z := by cast_linarith [hz]
  have hp {i j : ℕ} (hij : i ≤ j) : z ^ i ≤ z ^ j := pow_le_pow_right₀ hz1 hij
  -- Every size is at most `m.size ≤ z ^ 2`.
  have hsz {x : ℕ} (hx : x ≤ (T.fieldGrowth + 1) ^ depth * (W + 1)) : x.size ≤ m.size :=
    Nat.size_le_size (hx.trans hwidth)
  have hfg : 0 < T.fieldGrowth := by
    unfold fieldGrowth
    positivity
  have hW := hsz ((Nat.le_succ W).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hd := Nat.size_pow ▸ hsz ((Nat.pow_le_pow_left (by omega : 2 ≤ T.fieldGrowth + 1)
    depth).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos W)))
  have hq : Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ m.size := by
    rw [Nat.clog_two_eq_size_pred, Nat.add_sub_cancel]
    exact hsz (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) depth))
  have hS : ((W.size + depth + 1 : ℕ) : ℝ) ≤ 2 * z ^ 2 := by cast_linarith [hW, hd, hLog]
  have hhead : ((compactHeadSizeBound T depth W * (W.size + 1) : ℕ) : ℝ) ≤ 32 * C * z ^ 17 := by
    rw [Nat.cast_mul]
    calc _ ≤ (C : ℝ) * ((localGrowthBase T ^ depth : ℕ) : ℝ) ^ 7 *
          ((W.size + depth + 1 : ℕ) : ℝ) ^ 4 * ((W.size + depth + 1 : ℕ) : ℝ) := by
          gcongr
          · exact_mod_cast growth.head
          · exact_mod_cast Nat.le_add_right W.size depth
      _ ≤ C * z ^ 7 * (2 * z ^ 2) ^ 4 * (2 * z ^ 2) := by gcongr
      _ = _ := by ring
  have hroot : (clockRoot m : ℝ) ≤ z ^ 20 + 1 :=
    (clockRoot_le m).trans_eq (by rw [hzk 20 (e := 1 / 40) (by norm_num)])
  have hseed : ((divisor T.degrees ^ depth : ℕ) : ℝ) *
      (2 * (2 * ((wc : ℝ) + 1) + 1 + ((wc : ℝ) + 1)) + 1) ≤ 15 * z ^ 11 := by
    have hdv : ((divisor T.degrees ^ depth : ℕ) : ℝ) ≤ z :=
      le_trans (by exact_mod_cast growth.divisor_le) hA
    push_cast at hWc
    calc _ ≤ z * (12 * z ^ 10 + 3) := mul_le_mul hdv (by linarith) (by positivity) (by positivity)
      _ = 12 * z ^ 11 + 3 * z ^ 1 := by ring
      _ ≤ 15 * z ^ 11 := by linarith [hp (show 1 ≤ 11 by norm_num)]
  have hC := Nat.cast_nonneg (α := ℝ) C
  constructor
  · calc _ ≤ (C : ℝ) * ((localGrowthBase T ^ depth : ℕ) : ℝ) ^ 3 *
          ((W.size + depth + 1 : ℕ) : ℝ) := by exact_mod_cast growth.halo
      _ ≤ C * z ^ 3 * (2 * z ^ 2) := by gcongr
      _ = 2 * C * z ^ 5 := by ring
      _ ≤ 3 * C * z ^ 26 :=
          mul_le_mul (by linarith) (hp (by norm_num)) (by positivity) (by positivity)
  unfold diagonalBaseLength
  cast_linarith [mul_nonneg hC (pow_nonneg (by positivity : 0 ≤ z) 26), hroot, hLog, hWc, hhead,
    hseed, hz, hp (show 2 ≤ 26 by norm_num), hp (show 20 ≤ 26 by norm_num),
    hp (show 10 ≤ 26 by norm_num), hp (show 11 ≤ 26 by norm_num), hp (show 1 ≤ 26 by norm_num),
    hp (show 0 ≤ 26 by norm_num), mul_le_mul_of_nonneg_left (hp (show 17 ≤ 26 by norm_num)) hC,
    Nat.size_le_size hpad, hq]

/-- The records at one scale `z` with `m ^ e = z ^ k` whenever `800 * e = k`: given the structural
bounds at `A = localGrowthBase T ^ depth ≤ z`, a port `W + 1 ≤ z ^ 100`, `m.size ≤ z ^ 2`,
`wc + 1 ≤ 2 * z ^ 10` and the constants below `z`, the record bounds hold at the clock `m`, and
the witness cap is at most `z ^ 200`. -/
private theorem records_of_scale {K D : Type} [Fintype D] (T : BlockTables K D)
    {C n wc m depth h W hdrBound : ℕ} {z : ℝ}
    (growth : LocalStructureBounds T depth W (localGrowthBase T ^ depth) C)
    (hz : 603 * (C : ℝ) + 1800 + 4 * hdrBound + 8 ≤ z)
    (hzk : ∀ (k : ℕ) {e : ℝ}, 800 * e = k → (m : ℝ) ^ e = z ^ k) (hmn : m ≤ n)
    (hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ z) (hPort : ((W + 1 : ℕ) : ℝ) ≤ z ^ 100)
    (hLog : (m.size : ℝ) ≤ z ^ 2) (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * z ^ 10)
    (hh : h ≤ wc + 1) :
    DiagonalRecordBounds T C n wc m depth h W hdrBound ∧ (localPadded T depth W : ℝ) ≤ z ^ 200 := by
  set A := localGrowthBase T ^ depth
  have hz1 : (1 : ℝ) ≤ z := by cast_linarith [hz]
  have hp {i j : ℕ} (hij : i ≤ j) : z ^ i ≤ z ^ j := pow_le_pow_right₀ hz1 hij
  have hzm : (m : ℝ) = z ^ 800 := by rw [← hzk 800 (e := 1) (by norm_num), Real.rpow_one]
  -- A count `x ≤ C * A ^ k * (W + 1)` with `k ≤ 4` has `2 * x ≤ z ^ 105 ≤ m`.
  have hsmall {x k : ℕ} (hk : k ≤ 4) (hx : x ≤ C * A ^ k * (W + 1)) : 2 * (x : ℝ) ≤ z ^ 105 := by
    calc 2 * (x : ℝ) ≤ 2 * C * (A : ℝ) ^ k * ((W + 1 : ℕ) : ℝ) := by cast_linarith [hx]
      _ ≤ z * z ^ 4 * z ^ 100 := by
          gcongr
          · cast_linarith [hz]
          · exact (pow_le_pow_left₀ (by positivity) hA k).trans (hp hk)
      _ = z ^ 105 := by ring
  have h105 : z ^ 105 ≤ m := by
    rw [hzm]
    exact hp (by norm_num)
  have hwidth : (T.fieldGrowth + 1) ^ depth * (W + 1) ≤ m := by
    refine (Nat.mul_le_mul_right _ growth.width).trans ((Nat.cast_le (α := ℝ)).mp ?_)
    rw [Nat.cast_mul, hzm]
    calc _ ≤ z * z ^ 100 := mul_le_mul hA hPort (by positivity) (by positivity)
      _ = z ^ 101 := by ring
      _ ≤ z ^ 800 := hp (by norm_num)
  have hpad2 := hsmall le_rfl growth.padded
  have hpad : localPadded T depth W ≤ m := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) (localPadded T depth W)] :
      (localPadded T depth W : ℝ) ≤ m)
  have hcop : 2 * T.localCopyBound depth W ≤ m := by
    exact_mod_cast (hsmall (by norm_num) growth.copies).trans h105
  obtain ⟨hhalo, hbase⟩ := lengths_of_scale T growth hz hzk hA hLog hWc hwidth hpad
  have h26 := hzk 26 (e := 13 / 400) (by norm_num)
  set base := diagonalBaseLength T depth W W.size (clockRoot m) m (localPadded T depth W)
    (Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)) wc hdrBound
  set halo := unionLengthBound T T.fieldGrowth depth W
  -- The tables: `A ^ 2 * (base + halo) ≤ z ^ 29 ≤ m`.
  have hVol : A ^ 2 * (base + halo) ≤ m := (Nat.cast_le (α := ℝ)).mp <| by
    push_cast
    calc (A : ℝ) ^ 2 * ((base : ℝ) + halo) ≤ z ^ 2 * (z * z ^ 26) := by
          gcongr
          cast_linarith [hbase, hhalo, mul_le_mul_of_nonneg_right
            (show 603 * (C : ℝ) + 1800 ≤ z by cast_linarith [hz]) (pow_nonneg (by positivity) 26)]
      _ = z ^ 29 := by ring
      _ ≤ z ^ 800 := hp (by norm_num)
      _ = m := hzm.symm
  rw [← h26] at hhalo hbase
  refine ⟨⟨hwidth, Nat.lt_of_mul_lt_mul_left
    (hcop.trans_lt (pow_succ' 2 m.log2 ▸ Nat.lt_log2_self)), hhalo, hbase, ?_⟩, by
      linarith [hp (show 105 ≤ 200 by norm_num), Nat.cast_nonneg (α := ℝ) (localPadded T depth W)]⟩
  dsimp only
  calc _ ≤ A * ((wc + 1) * A) * (base + halo) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        growth.layouts ((growth.outputs h).trans (Nat.mul_le_mul_right A hh)))
    _ = (wc + 1) * (A ^ 2 * (base + halo)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hVol.trans hmn)

/-- The room of the jobs at one scale `z` with `m ^ e = z ^ k` whenever `800 * e = k`: with the
record bounds, the structural bounds at `A = localGrowthBase T ^ depth ≤ z`, a port
`W + 1 ≤ z ^ 100`, `wc + 1 ≤ 2 * z ^ 10`, `2 ^ (m.log2 / 20) ≤ z ^ 40`, the witness cap at most
`z ^ 200`, `m ^ (d_loc + 1) ≤ n` and the job constant and `c_loc` below `z`, the jobs have room at
the clock `m`. -/
private theorem jobRoom_of_scale {K D : Type} [Fintype D] (T : BlockTables K D)
    {C card n wc m depth h W rV hdrBound c_loc d_loc : ℕ} {z : ℝ}
    (growth : LocalStructureBounds T depth W (localGrowthBase T ^ depth) C)
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound)
    (hz : 4 * (600 * (C : ℝ) + 1800) + 12 * (3 * C) + (3 * C + 1) * (40 * rV + 1510) +
      8 * card + 32 * 2 ^ T.degrees.headD T.port + 20 + c_loc ≤ z)
    (hzk : ∀ (k : ℕ) {e : ℝ}, 800 * e = k → (m : ℝ) ^ e = z ^ k) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmd : (m : ℝ) ^ (d_loc + 1) ≤ n) (h2low : ((2 ^ (m.log2 / 20) : ℕ) : ℝ) ≤ z ^ 40)
    (hPad : (localPadded T depth W : ℝ) ≤ z ^ 200)
    (hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ z) (hPort : ((W + 1 : ℕ) : ℝ) ≤ z ^ 100)
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * z ^ 10) :
    DiagonalJobRoom T card depth W rV wc m hdrBound c_loc d_loc n := by
  have hc0 : 0 ≤ (3 * C + 1 : ℝ) * (40 * rV + 1510) + 32 * 2 ^ T.degrees.headD T.port := by
    positivity
  have hz1 : (1 : ℝ) ≤ z := by cast_linarith [hz, hc0]
  have hp {i j : ℕ} (hij : i ≤ j) : z ^ i ≤ z ^ j := pow_le_pow_right₀ hz1 hij
  have hzm : (m : ℝ) = z ^ 800 := by rw [← hzk 800 (e := 1) (by norm_num), Real.rpow_one]
  have h2q : ((2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) : ℕ) : ℝ) ≤ 4 * z ^ 160 := by
    have hcast : ((2 ^ Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) : ℕ) : ℝ) ≤
        2 * (((localGrowthBase T ^ depth : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left (Nat.le_succ _) depth).trans growth.width))))
    have hAW := (mul_le_mul hA hPort (by positivity) (by positivity)).trans_eq
      (by ring : z * z ^ 100 = z ^ 101)
    linarith [hp (show 0 ≤ 160 by norm_num), hp (show 101 ≤ 160 by norm_num)]
  have h5 {x c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c * (m : ℝ) ^ (13 / 400 : ℝ)) :
      x ≤ c * (m : ℝ) ^ (1 / 5 : ℝ) := by
    rw [hzk 26 (e := 13 / 400) (by norm_num)] at hx
    rw [hzk 160 (e := 1 / 5) (by norm_num)]
    exact hx.trans (mul_le_mul_of_nonneg_left (hp (by norm_num)) hc)
  have hJob := diagonalJobLength_add_one_le T (rV := rV) (card := card)
    (hzk 40 (e := 1 / 20) (by norm_num) ▸ h2low)
    (by
      rw [hzk 40 (e := 1 / 20) (by norm_num)]
      linarith [hp (show 10 ≤ 40 by norm_num)])
    (h5 (by positivity) records.base) (h5 (by positivity) records.halo)
    (hzk 160 (e := 1 / 5) (by norm_num) ▸ h2q)
    (by
      rw [hzk 160 (e := 1 / 5) (by norm_num), hzk 200 (e := 1 / 4) (by norm_num)]
      calc _ ≤ z * z ^ 160 := by
            gcongr
            cast_linarith [hz]
        _ = z ^ 161 := by ring
        _ ≤ z ^ 200 := hp (by norm_num))
  rw [hzk 200 (e := 1 / 4) (by norm_num)] at hJob
  push_cast at hJob
  have hzn : z ^ 800 ≤ n := hzm ▸ (Nat.cast_le (α := ℝ)).mpr hmn
  refine ⟨le_clockRoot_pow_ten (hzk 200 (e := 1 / 4) (by norm_num) ▸ hPad), ?_⟩
  dsimp only
  constructor
  · -- `J * J ≤ z ^ 400 ≤ z ^ 800 ≤ n`.
    refine Nat.le_sqrt.mpr ((Nat.cast_le (α := ℝ)).mp ?_)
    rw [Nat.cast_mul]
    calc _ ≤ z ^ 200 * z ^ 200 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = z ^ 400 := by ring
      _ ≤ z ^ 800 := hp (by norm_num)
      _ ≤ n := hzn
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc _ ≤ z * (z ^ 200) ^ d_loc := by
          gcongr
          cast_linarith [hz, hc0]
      _ ≤ (z ^ 800) ^ (d_loc + 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_succ']
          exact hp (by omega)
      _ ≤ n := hzm ▸ hmd
      _ ≤ (n : ℝ) ^ 20 := le_self_pow₀ (by exact_mod_cast hm.trans hmn) (by norm_num)

/-! ### The schedule -/

/-- **The local-room schedule of the diagonal verifier.** Fix the tables `T`, the claim length
`card`, a `threshold`, the processor constants `c_loc` and `d_loc`, the register count `rV` and the
header bound `hdrBound`, and let `ε = 1 / (d_loc + 1)`. There are a constant `C`, a depth divisor
and `η > 0` such that for every reservation exponent `0 < ρ < η` and every large `n`, at the local
clock `m = ⌊n ^ ε⌋₊`, the lane bits `low = m.log2 / 20` and the depth
`depth = ⌈log₂ m / divisor⌉₊`, and for every `0 ≤ b ≤ 1`, with the bucket clock
`U = ⌈R * n ^ (1 + b)⌉₊`, its `h` lane bits, the bus width `kBus` of the clock `U` and the port
width `W`: `threshold ≤ m`, the depth is positive, some suffix has `h` input lanes, the depth
saves `m ^ (1 / divisor)`, the private bucket has `BorderBucketBounds`, the local jobs have room
(`DiagonalJobRoom`) and the records have the bounds `DiagonalRecordBounds` with the constant
`C`. -/
theorem exists_localRoom_schedule {K D : Type} [Fintype D] (T : BlockTables K D)
    (card threshold c_loc d_loc rV hdrBound : ℕ) :
    let ε : ℝ := 1 / ((d_loc + 1 : ℕ) : ℝ)
    ∃ C divisor : ℕ, 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let m := ⌊(n : ℝ) ^ ε⌋₊
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := Butterfly.laneBits (2 * U) low
          let kBus := RowAdjacency.busWidth 115 wc 0 U
          let W := PhysicalBucket.inputPortSize h low 115 kBus wc
          threshold ≤ m ∧ 0 < depth ∧ (∃ suffix, T.inputLanes suffix depth = h) ∧
          (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧ BorderBucketBounds m h low kBus wc ∧
          DiagonalJobRoom T card depth W rV wc m hdrBound c_loc d_loc n ∧
          DiagonalRecordBounds T C n wc m depth h W hdrBound := by
  intro ε
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d_loc) (by positivity)
  obtain ⟨divisor, hDiv, η₀, hη₀, hSched⟩ := exists_borderBucketBounds (localGrowthBase T)
    (BinaryLane.laneBits T.port 0 T.degrees) threshold 40 hε
  obtain ⟨C, hC1, hStruct⟩ := exists_local_structural_bounds T
  obtain ⟨η₁, hη₁, hWordCost⟩ := exists_word_cost_threshold (b := ε / 80) (by positivity)
    (cost := fun w => w + 1) (by fun_prop)
  have hGrowM : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ ε⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  refine ⟨C, divisor, hDiv, min η₀ η₁, lt_min hη₀ hη₁, fun ρ hρ hη => ?_⟩
  filter_upwards [hSched ρ hρ (hη.trans_le (min_le_left ..)),
    hWordCost ρ hρ (hη.trans_le (min_le_right ..)),
    hGrowM.eventually (Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 0 1 1
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 400)),
    -- One constant below `z = m ^ (1 / 800)` covers the job room, the processor and the headers.
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 800)).comp
      (tendsto_natCast_atTop_atTop.comp hGrowM)).eventually_ge_atTop
      (4 * (600 * (C : ℝ) + 1800) + 12 * (3 * C) + (3 * C + 1) * (40 * rV + 1510) + 8 * card +
        32 * 2 ^ T.degrees.headD T.port + 20 + c_loc + 4 * hdrBound),
    hGrowM.eventually_ge_atTop 1] with n hSc hWc hLog hK hm
  intro R wc m low depth b hb0 hb1 U h kBus W
  have hfl := floor_rpow_localClock hε.ne' hε1 n
  obtain ⟨hTh, hDepth, hLanes, hAmp, hSav, hPort, hProf⟩ := by
    simpa only [Nat.sub_zero] using hSc m hfl.1 hfl.2 b hb0 hb1 0
  -- Every scale is a power of `z = m ^ (1 / 800)`.
  have hzk (k : ℕ) {e : ℝ} (he : 800 * e = k) : (m : ℝ) ^ e = ((m : ℝ) ^ (1 / 800 : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1
    linarith
  set z := (m : ℝ) ^ (1 / 800 : ℝ)
  have hKz : _ ≤ z := hK
  have hc0 : 0 ≤ (3 * C + 1 : ℝ) * (40 * rV + 1510) + 32 * 2 ^ T.degrees.headD T.port := by
    positivity
  have h2low : ((2 ^ (m.log2 / 20) : ℕ) : ℝ) ≤ z ^ 40 := by
    rw [← hzk 40 (e := 1 / 20) (by norm_num)]
    simpa [Nat.log2_eq_log_two, one_div] using Nat.two_pow_log_div_le_rpow (Nat.ne_of_gt hm) 20
  have hA : ((localGrowthBase T ^ depth : ℕ) : ℝ) ≤ z := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 40 ≠ 0)).mp ?_
    rw [← Nat.cast_pow, ← pow_mul, mul_comm]
    exact (Nat.cast_le.mpr hAmp).trans h2low
  rw [hzk 100 (e := 8⁻¹) (by norm_num)] at hPort
  have hLog' : (m.size : ℝ) ≤ z ^ 2 := by
    rw [← hzk 2 (e := 1 / 400) (by norm_num)]
    refine le_trans ?_ (by simpa using hLog)
    exact_mod_cast Nat.size_le_log_two_add_one m
  have hWc' : ((wc + 1 : ℕ) : ℝ) ≤ 2 * z ^ 10 := by
    have h := half_mul_rpow_mul_le_rpow (Nat.cast_nonneg n)
      (by linarith only [hfl.1, (Nat.one_le_cast (α := ℝ)).mpr hm] : (n : ℝ) ^ ε ≤ 2 * m)
      (by norm_num : (0 : ℝ) ≤ 1 / 80) (by norm_num)
    rw [show ε * (1 / 80 : ℝ) = ε / 80 by ring, hzk 10 (e := 1 / 80) (by norm_num)] at h
    linarith only [hWc, h]
  have hmd : (m : ℝ) ^ (d_loc + 1) ≤ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _).trans_eq ?_
    dsimp only [ε]
    rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (Nat.succ_ne_zero d_loc)]
  obtain ⟨records, hPad⟩ := records_of_scale T (hdrBound := hdrBound) (hStruct depth W)
    (by cast_linarith [hKz, hc0]) hzk hfl.2 hA hPort hLog' hWc'
    ((Nat.le_add_right h low).trans hProf.clockWidth)
  exact ⟨hTh, hDepth, ⟨_, (T.inputLanes_eq _ depth).trans (Nat.add_sub_of_le hLanes)⟩, hSav,
    hProf, jobRoom_of_scale T (hStruct depth W) records (by cast_linarith [hKz]) hzk hm hfl.2 hmd
      h2low hPad hA hPort hWc', records⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
