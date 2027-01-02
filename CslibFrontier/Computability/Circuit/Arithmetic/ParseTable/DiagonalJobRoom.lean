/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowCost
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitJobSizes
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryInput
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The room of the local jobs of the diagonal verifier

The diagonal verifier issues one local job `NativeLocalJob.orbitLocalJob` per terminal position.
Downstream, an encoded job `eLocalJob j` must have at most `n.sqrt` bits, the length threshold at
which the diagonal agreement reads jobs, and satisfy `c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤
n ^ 20`, the premise of `NativeLocalJob.exists_localProcessor`. Both follow from
`(eLocalJob j).length + 1 ≤ m ^ (1 / 4)` at a local clock `m` with `m ^ (1 / 4) ≤ n.sqrt` and
`c_loc * (m ^ (1 / 4)) ^ d_loc ≤ n ^ 20`. This file proves the two steps of that bound: an issued
job with a bounded base, at most `wc + 1` input lanes and window records with room encodes in at
most the job length `NativeLocalJob.diagonalJobLength`, and the job length plus one is at most
`m ^ (1 / 4)` under bounds at the clock `m`. Its callers compose the two steps and compare
`m ^ (1 / 4)` with `n`.

By `NativeLocalJob.length_eLocalJob_orbitLocalJob_le`, an issued job encodes in at most
`NativeLocalJob.orbitJobLength` of its encoded base, its input lanes, the length of its window
records, its claim and its received bits. With at most `wc + 1` input lanes, window records with
the room `NativeLocalJob.DiagonalWindowRoom rV wc low`, which encode in at most
`24 * wc + 37 + (4 * wc + 6) * (rV + 5 * 2 ^ low + 26) + (2 * wc + 3) * 2 ^ low` bits, and
`2 * 2 ^ T.degrees.headD T.port`
received directory words of `qDir` bits with payloads of fewer than `2 ^ qDir` bits, a bound
`baseMax` on the encoded base gives the job length `NativeLocalJob.diagonalJobLength`
(`NativeLocalJob.length_eLocalJob_le_diagonalJobLength`).

The job length plus one is at most `m ^ (1 / 4)` when each part is at most a constant times
`m ^ (1 / 5)` and the constants together fit below `m ^ (1 / 4)`
(`NativeLocalJob.diagonalJobLength_add_one_le`). For the lane data, `wc + 1` and `2 ^ low` are each
at most `2 * m ^ (1 / 20)`, so a window record has at most a constant times `m ^ (1 / 10)` bits,
and the halo bound, which is at least the square of the divisor power `divisor T.degrees ^ depth`,
bounds that power by a constant times `m ^ (1 / 10)`. The claim has words of `m.log2` bits, and
the base, the halo and the payloads are bounded by premises.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalJobLength`: the bound on an encoded
  job of the diagonal verifier.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJob_le_diagonalJobLength`: an
  issued job with a bounded base, at most `wc + 1` input lanes and window records with room
  encodes in at most `diagonalJobLength` bits.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalJobLength_add_one_le`: under
  bounds at a local clock `m`, the job length plus one is at most `m ^ (1 / 4)`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

/-- The bound on an encoded window record with room `DiagonalWindowRoom rV wc low`: the bound of
`length_eFreeWindowParamsBin_le_of_room`, with `5 * 2 ^ low` in place of
`2 * (2 ^ low / 4) + 4 * 2 ^ low`, so that it has no division. -/
private def diagonalWindowLength (rV wc low : ℕ) : ℕ :=
  24 * wc + 37 + (4 * wc + 6) * (rV + 5 * 2 ^ low + 26) + (2 * wc + 3) * 2 ^ low

private theorem length_le_diagonalWindowLength {rV wc low : ℕ} {x : FreeWindowParams}
    (h : DiagonalWindowRoom rV wc low x) :
    (eFreeWindowParamsBin x).length ≤ diagonalWindowLength rV wc low := by
  refine (length_eFreeWindowParamsBin_le_of_room h).trans ?_
  have h4 := Nat.div_mul_le_self (2 ^ low) 4
  unfold diagonalWindowLength
  generalize 2 ^ low = L at h4 ⊢
  have h5 : rV + 2 * (L / 4) + 4 * L + 26 ≤ rV + 5 * L + 26 := by omega
  gcongr

/-- **The bound on an encoded job of the diagonal verifier**: `orbitJobLength` at depth `depth`
and public widths from `Wd`, for an encoded base of at most `baseMax` bits, `wc + 1` input lanes,
window records with the room `DiagonalWindowRoom rV wc low`, each of at most
`24 * wc + 37 + (4 * wc + 6) * (rV + 5 * 2 ^ low + 26) + (2 * wc + 3) * 2 ^ low` bits, a claim of
`card` words of `digits` bits and `(d + d) * (qDir + 2 ^ qDir)` received bits, for
`d = 2 ^ T.degrees.headD T.port`. -/
def diagonalJobLength {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth Wd baseMax rV wc low card digits qDir : ℕ) : ℕ :=
  orbitJobLength T depth Wd baseMax (wc + 1) (diagonalWindowLength rV wc low) card digits
    ((2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) * (qDir + 2 ^ qDir))

/-- The job length is at least four times the base bound. -/
theorem four_mul_le_diagonalJobLength {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth Wd baseMax rV wc low card digits qDir : ℕ) :
    4 * baseMax ≤ diagonalJobLength T depth Wd baseMax rV wc low card digits qDir := by
  unfold diagonalJobLength orbitJobLength
  omega

/-- The position divisor of a shrinking history is at most its halo factor:
`divisor (j :: js) = fiberCount j * divisor js` is at most the first summand of
`shrinkFactor (j :: js)`. -/
private theorem divisor_le_shrinkFactor : ∀ js, BinaryLane.divisor js ≤ shrinkFactor js
  | [] => le_rfl
  | j :: js => by
    rw [BinaryLane.divisor, shrinkFactor]
    exact le_add_right (Nat.mul_le_mul_right _
      (le_add_right (Nat.le_mul_of_pos_left (fiberCount j) (by positivity))))

/-- At depth `k ≥ 1` the halo bound is at least `(divisor T.degrees ^ k) ^ 2`: the iteration
factor `2 * blockFactor * (divisor + 1)` is at least `divisor ^ 2`, and the other factors of
`unionLengthBound` are positive. -/
private theorem sq_divisor_pow_le_unionLengthBound {K D : Type} [Fintype D] (T : BlockTables K D)
    {k : ℕ} (hk : 0 < k) (Wd : ℕ) :
    (BinaryLane.divisor T.degrees ^ k) ^ 2 ≤ unionLengthBound T T.fieldGrowth k Wd := by
  have hb : BinaryLane.divisor T.degrees ≤ blockFactor T.port T.degrees :=
    (divisor_le_shrinkFactor _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hit : BinaryLane.divisor T.degrees ^ 2 ≤ T.iterationFactor := by
    unfold iterationFactor
    nlinarith [Nat.mul_le_mul hb (Nat.le_succ (BinaryLane.divisor T.degrees))]
  have hclog : 0 < Nat.clog 2 (T.fieldGrowth + 1) :=
    Nat.clog_pos one_lt_two (Nat.lt_add_of_pos_left (by unfold fieldGrowth; positivity))
  have h1 : 0 < k * blockRowFactor T.port T.degrees :=
    Nat.mul_pos hk (by unfold blockRowFactor; omega)
  have h2 : 0 < stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1) := by
    unfold stageBits; omega
  rw [← pow_mul, mul_comm, pow_mul]
  unfold unionLengthBound
  exact (Nat.pow_le_pow_left hit k).trans <| (Nat.le_mul_of_pos_left _ h1).trans <|
    (Nat.le_mul_of_pos_right _ (by omega)).trans <| (Nat.le_mul_of_pos_right _ h2).trans <|
      Nat.le_mul_of_pos_left _ (by positivity)

/-- The lane data of a job at a scale `z ≥ 1`: if `2 ^ low ≤ z`, `wc + 1 ≤ 2 * z` and
`divPow ≤ (B + 1) * z ^ 2`, then `2 * diagonalWindowLength rV wc low + 3 ≤ (20 * rV + 755) * z ^ 2`
and the lane data is at most `((B + 1) * (20 * rV + 755) + 5) * z ^ 4`. -/
private theorem lane_length_bound {rV wc low divPow : ℕ} {B z : ℝ} (hz : 1 ≤ z)
    (h2low : ((2 ^ low : ℕ) : ℝ) ≤ z) (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * z)
    (hdiv : (divPow : ℝ) ≤ (B + 1) * z ^ 2) :
    ((2 * (wc + 1) + 1 + divPow * (2 * diagonalWindowLength rV wc low + 3) : ℕ) : ℝ) ≤
      ((B + 1) * (20 * rV + 755) + 5) * z ^ 4 := by
  have hw : (wc : ℝ) + 1 ≤ 2 * z := by exact_mod_cast hWc
  have hlow : (2 : ℝ) ^ low ≤ z := by exact_mod_cast h2low
  have h1 : ((rV + 5 * 2 ^ low + 26 : ℕ) : ℝ) ≤ ((rV : ℝ) + 31) * z := by
    cast_nlinarith only [hlow, hz, Nat.cast_nonneg (α := ℝ) rV]
  have h2 : ((4 * wc + 6 : ℕ) : ℝ) ≤ 10 * z := by cast_linarith only [hw, hz]
  have hW : ((2 * diagonalWindowLength rV wc low + 3 : ℕ) : ℝ) ≤ (20 * rV + 755) * z ^ 2 := by
    have hprod := mul_le_mul h2 h1 (by positivity) (by positivity)
    have hlast := mul_le_mul (by cast_linarith only [hw, hz] : ((2 * wc + 3 : ℕ) : ℝ) ≤
      5 * z) h2low (by positivity) (by positivity)
    unfold diagonalWindowLength
    cast_nlinarith only [hprod, hlast, hw, hz]
  have hprod := mul_le_mul hdiv hW (by positivity) ((Nat.cast_nonneg _).trans hdiv)
  cast_linarith only [hprod, hw, hz, le_self_pow₀ hz (by decide : 4 ≠ 0)]

/-- At a scale `y = m ^ (1 / 20) ≥ 4`, `m.log2 + 1 ≤ y ^ 4`: by `Real.log_natCast_le_rpow_div`,
`m.log2 * log 2 ≤ log m ≤ 20 * y`, so `m.log2 ≤ 29 * y`. -/
private theorem log2_add_one_le {m : ℕ} (hy : 4 ≤ (m : ℝ) ^ (1 / 20 : ℝ)) :
    ((m.log2 + 1 : ℕ) : ℝ) ≤ ((m : ℝ) ^ (1 / 20 : ℝ)) ^ 4 := by
  have hlog := Real.log2_le_logb m
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)] at hlog
  have hm := Real.log_natCast_le_rpow_div m (ε := 1 / 20) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m.log2)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy 3)
    (zero_le_four.trans hy)
  cast_linarith only [hlog, hm, h2, h3, hy]

/-- **The job length at local clock `m`.** Let `2 ^ low ≤ m ^ (1 / 20)`,
`wc + 1 ≤ 2 * m ^ (1 / 20)`, `baseMax ≤ A * m ^ (1 / 5)`,
`unionLengthBound T T.fieldGrowth depth Wd ≤ B * m ^ (1 / 5)` and `2 ^ qDir ≤ 4 * m ^ (1 / 5)`.
If `c * m ^ (1 / 5) ≤ m ^ (1 / 4)` for
`c = 4 * A + 12 * B + (B + 1) * (40 * rV + 1510) + 8 * card + 32 * 2 ^ T.degrees.headD T.port + 20`,
then the job length with claim words of `m.log2` bits, plus one, is at most `m ^ (1 / 4)`. -/
theorem diagonalJobLength_add_one_le {K D : Type} [Fintype D] (T : BlockTables K D)
    {depth Wd baseMax rV wc low card qDir m : ℕ} {A B : ℝ}
    (h2low : ((2 ^ low : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ))
    (hWc : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 20 : ℝ))
    (hBase : (baseMax : ℝ) ≤ A * (m : ℝ) ^ (1 / 5 : ℝ))
    (hUnion : (unionLengthBound T T.fieldGrowth depth Wd : ℝ) ≤ B * (m : ℝ) ^ (1 / 5 : ℝ))
    (h2qDir : ((2 ^ qDir : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 5 : ℝ))
    (hRoom : (4 * A + 12 * B + (B + 1) * (40 * rV + 1510) + 8 * card +
      32 * 2 ^ T.degrees.headD T.port + 20) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    ((diagonalJobLength T depth Wd baseMax rV wc low card m.log2 qDir + 1 : ℕ) : ℝ) ≤
      (m : ℝ) ^ (1 / 4 : ℝ) := by
  -- Everything is a power of `z = m ^ (1 / 20)`.
  have hpow (k : ℕ) : (m : ℝ) ^ ((1 / 20 : ℝ) * k) = ((m : ℝ) ^ (1 / 20 : ℝ)) ^ k :=
    Real.rpow_mul_natCast (Nat.cast_nonneg m) _ k
  rw [show (1 / 5 : ℝ) = 1 / 20 * ((4 : ℕ) : ℝ) by norm_num, hpow] at hBase hUnion h2qDir hRoom
  rw [show (1 / 4 : ℝ) = 1 / 20 * ((5 : ℕ) : ℝ) by norm_num, hpow] at hRoom ⊢
  set z := (m : ℝ) ^ (1 / 20 : ℝ)
  have hz : 1 ≤ z := le_trans (by exact_mod_cast Nat.one_le_two_pow) h2low
  have hz4 : 0 < z ^ 4 := by positivity
  have hA := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hBase) hz4
  have hB := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hUnion) hz4
  -- The room gives `4 ≤ c ≤ z`.
  have hc := le_of_mul_le_mul_right (hRoom.trans_eq (pow_succ' z 4)) hz4
  have hLog : ((m.log2 + 1 : ℕ) : ℝ) ≤ z ^ 4 := log2_add_one_le <| le_trans (by
    nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) rV, Nat.cast_nonneg (α := ℝ) card,
      (by positivity : (0 : ℝ) ≤ 2 ^ T.degrees.headD T.port)]) hc
  -- The halo bound bounds the divisor power: `divisor ^ depth ≤ (B + 1) * z ^ 2`.
  have hP : ((BinaryLane.divisor T.degrees ^ depth : ℕ) : ℝ) ≤ (B + 1) * z ^ 2 := by
    rcases Nat.eq_zero_or_pos depth with rfl | hd
    · simp only [pow_zero, Nat.cast_one]
      nlinarith only [one_le_pow₀ (n := 2) hz, hB]
    · have h := (Nat.cast_le (α := ℝ)).mpr (sq_divisor_pow_le_unionLengthBound T hd Wd)
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      cast_nlinarith only [h, hUnion, mul_nonneg (by positivity : (0 : ℝ) ≤ B ^ 2 + B + 1) hz4.le]
  have hLane := lane_length_bound (rV := rV) hz h2low hWc hP
  have hClaims : ((card * (2 * m.log2 + 1) : ℕ) : ℝ) ≤ 2 * (card : ℝ) * z ^ 4 := by
    have h1 : ((card * (2 * m.log2 + 1) : ℕ) : ℝ) ≤ (card : ℝ) * (2 * ((m.log2 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.mul_le_mul_left card (by omega)
    nlinarith only [h1, hLog, Nat.cast_nonneg (α := ℝ) card]
  -- The payloads dominate the directory words: `qDir < 2 ^ qDir`.
  have hRecv : (((2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) *
      (qDir + 2 ^ qDir) : ℕ) : ℝ) ≤ 16 * (2 : ℝ) ^ T.degrees.headD T.port * z ^ 4 := by
    have hq := Nat.mul_le_mul_left (2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port)
      (show qDir + 2 ^ qDir ≤ 2 * 2 ^ qDir by have := Nat.lt_two_pow_self (n := qDir); omega)
    refine (Nat.cast_le.mpr hq).trans ?_
    cast_nlinarith only [h2qDir, (by positivity : (0 : ℝ) ≤ 2 ^ T.degrees.headD T.port)]
  have hJ : ((diagonalJobLength T depth Wd baseMax rV wc low card m.log2 qDir + 1 : ℕ) : ℝ) =
      4 * (baseMax : ℝ) + 2 * ((2 * (wc + 1) + 1 + BinaryLane.divisor T.degrees ^ depth *
        (2 * diagonalWindowLength rV wc low + 3) : ℕ) : ℝ) +
      4 * ((card * (2 * m.log2 + 1) : ℕ) : ℝ) +
      12 * (unionLengthBound T T.fieldGrowth depth Wd : ℝ) +
      2 * (((2 ^ T.degrees.headD T.port + 2 ^ T.degrees.headD T.port) *
        (qDir + 2 ^ qDir) : ℕ) : ℝ) + 10 := by
    simp only [diagonalJobLength, orbitJobLength]; push_cast; ring
  rw [hJ]
  linarith only [hRoom, hBase, hLane, hClaims, hUnion, hRecv, one_le_pow₀ (n := 4) hz]

/-- A terminal position receives `d + d` directory words of `q` bits, each with a payload of
fewer than `2 ^ q` bits. -/
private theorem length_recvList_le_mul {n d r q size : ℕ} (L : Level n d r)
    (x : NumberedPosition n r) (rec : DirectoryTape.Rec n d r q size) :
    (DirectoryTape.recvList L x rec).length ≤ (d + d) * (q + 2 ^ q) :=
  (DirectoryTape.length_recvList_le L x rec).trans <|
    (Finset.sum_le_sum (g := fun _ => q + 2 ^ q) fun _ _ =>
      Nat.add_le_add_left (BitString.equivFin q _).isLt.le q).trans (by simp)

section Jobs

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r depth k : ℕ}
  {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- **The length of an issued job.** Let the job `orbitLocalJob` at a terminal position `x`, for
a layout `lam`, guess bits `c`, the received bits `DirectoryTape.recvList L' x dir` of a directory
`dir` of any level `L'` and a claim `claim` of `card` words of `digits` bits, have an encoded base
of at most `baseMax` bits. If there are at most `wc + 1` input lanes and the window record of every
lane `ℓ < 2 ^ h`, for `h = T.inputLanes r depth`, has the room `DiagonalWindowRoom rV wc low`,
then the job encodes in at most `diagonalJobLength T depth Wd baseMax rV wc low card digits qDir`
bits. -/
theorem length_eLocalJob_le_diagonalJobLength (rep : List (List Bool) → I)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker innerProcessor : Desc)
    (Wd root m padded qDir R wc sz low clock kBus mLit : ℕ)
    (startRow : PublicWiring.Row 115 kBus) (ν : Param (n * 2) sz n →₀ ℕ)
    (lam : List (List Bool)) (c : BitString (guessBitCharge T T.fieldGrowth r depth k Wd))
    (L' : Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r) {Rc : ℕ}
    (dir : DirectoryTape.Rec (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r qDir Rc)
    (x : NumberedPosition (T.outputBases depth k) r) {digits : ℕ} (claim : Claim card digits)
    {baseMax : ℕ}
    (hBase : (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root m
      padded qDir low clock kBus wc mLit startRow lam x.1)).length ≤ baseMax)
    (hh : T.inputLanes r depth ≤ wc + 1)
    (hwin : ∀ ℓ < 2 ^ T.inputLanes r depth, DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
        (Cslib.Encoding.delimit (eDesc checker)).length R wc sz (T.inputLanes r depth) low clock
        mLit ν ℓ)) :
    let job := orbitLocalJob e scalar fixed rep emit addr sel cmp family alu w n t p pc
      origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus
      mLit startRow ν lam c x (DirectoryTape.recvList L' x dir) claim
    (eLocalJob job).length ≤ diagonalJobLength T depth Wd baseMax rV wc low card digits qDir := by
  have hrecv := length_recvList_le_mul L' x dir
  refine (length_eLocalJob_orbitLocalJob_le e scalar fixed rep emit addr sel cmp family alu
    w n t p pc origStartRow adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low
    clock kBus mLit startRow ν (fun ℓ hℓ => length_le_diagonalWindowLength (hwin ℓ hℓ)) lam c x
    (DirectoryTape.recvList L' x dir) claim).trans ?_
  unfold diagonalJobLength orbitJobLength
  gcongr
  exact hBase

end Jobs

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
