/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.WordRAM.Defs
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionCounts

/-!
# Private input bits over a block iteration

The public width bound grows by a fixed factor after each block. Thus the
bits per word grow by at most an additive constant. Halving the number of
positions at each step bounds the total charge independently of the depth
(`guessBitCharge_le`). Without halving, each stage still packs at most the
initial number of positions, with at most `depth` growth allowances above the
bits of the initial width (`guessBitCharge_le_mul_depth`).

`seed_fits` and `seed_next_le` control the larger temporary value used to
generate the packing rows, including the extra unit for a ceiling logarithm.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM

/-- The bit capacity reserved per private word at one stage. -/
@[expose] def stageBits (growth width : ℕ) :=
  Nat.clog 2 (growth + 1) + Nat.clog 2 (width + 1)

/-- The whole next width bound is representable in the current stage. -/
theorem nextWidth_fit (growth width : ℕ) :
    Fits (stageBits growth width) (growth * (width + 1)) := by
  rw [Fits, stageBits, pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self growth) (Nat.zero_lt_succ width)).trans_le
    (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.le_pow_clog one_lt_two _))

/-- Packing the next block costs at most one additional growth allowance per word. -/
theorem stageBits_next (growth width : ℕ) :
    stageBits growth (growth * (width + 1)) ≤
      stageBits growth width + Nat.clog 2 (growth + 1) := by
  rw [Nat.add_comm (stageBits growth width)]
  exact Nat.add_le_add_left
    (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (nextWidth_fit growth width))) _

/-- The packing loop can store its seed envelope using the initial width bits,
one growth allowance per visit and two spare bits. -/
theorem seed_fits {w growth width depth : ℕ}
    (room : Nat.clog 2 (width + 1) + depth * Nat.clog 2 (growth + 1) + 2 ≤ w) :
    Fits w ((width + 2) * (growth + 1) ^ depth) := by
  have base : width + 2 ≤ 2 ^ (Nat.clog 2 (width + 1) + 1) := by
    have := Nat.le_pow_clog one_lt_two (width + 1)
    rw [pow_succ]
    omega
  have step := Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (growth + 1)) depth
  apply (Nat.mul_le_mul base step).trans_lt
  rw [← pow_mul, ← pow_add, Nat.mul_comm _ depth]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

/-- Advancing the width and dropping one remaining visit never increases the seed
envelope. This comparison is independent of the machine word size. -/
theorem seed_next_le (growth width depth : ℕ) :
    (growth * (width + 1) + 2) * (growth + 1) ^ depth ≤
      (width + 2) * (growth + 1) ^ (depth + 1) := by
  rw [pow_succ', ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm (width + 2), Nat.add_mul, Nat.one_mul, Nat.mul_succ growth (width + 1)]
  omega

variable {K D : Type} [Fintype D] (T : BlockTables K D) (growth r : ℕ)

/-- Exact length of the two word arrays packed at the bit width of each successive stage. -/
@[expose] def guessBitCharge : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, n, width =>
    let s := T.inputLanes r k
    (guessRows T.port s T.degrees n * 8 + T.nextBases n * 2 ^ s * Fintype.card D) *
      stageBits growth width + guessBitCharge k (T.nextBases n) (growth * (width + 1))

/-- The words packed at one stage number at most the input positions of that stage times the
words `guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D` of a single base. -/
private theorem stageWords_le (n s : ℕ) :
    guessRows T.port s T.degrees n * 8 + T.nextBases n * 2 ^ s * Fintype.card D ≤
      n * 2 ^ laneBits T.port s T.degrees *
        (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D) := by
  have rows := guessRows_scale T.port s n T.degrees 1
  rw [Nat.mul_one] at rows
  have enough : s ≤ laneBits T.port s T.degrees := by
    rw [laneBits_eq]
    omega
  apply le_trans _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 2) enough)))
  rw [rows, T.nextBases_eq_mul_one n, Nat.mul_add]
  exact le_of_eq (by ac_rfl)

/-- A depth-independent bound in terms of the initial volume and the initial word width. -/
theorem guessBitCharge_le (factor : 2 ≤ divisor T.degrees) (depth n width : ℕ) :
    guessBitCharge T growth r depth n width ≤ n * 2 ^ T.inputLanes r depth *
      (2 * (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D)) *
      (stageBits growth width + Nat.clog 2 (growth + 1)) := by
  induction depth generalizing n width with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s := T.inputLanes r k
    let volume := n * 2 ^ T.inputLanes r (k + 1)
    let child := T.nextBases n * 2 ^ s
    let unit := guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D
    let bits := stageBits growth width
    let extra := Nat.clog 2 (growth + 1)
    have half : child * 2 ≤ volume := T.twice_output_le factor n s
    have first : _ ≤ volume * unit := stageWords_le T n s
    have shrink : child * (2 * unit) ≤ volume * unit := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right unit half
    have rest := (ih (T.nextBases n) (growth * (width + 1))).trans
      (Nat.mul_le_mul shrink
        (Nat.add_le_add_right (stageBits_next growth width) extra))
    exact (Nat.add_le_add (Nat.mul_le_mul_right bits first) rest).trans_eq
      (by dsimp only [volume, unit, bits, extra]; ring)

/-- Without a lower bound on the divisor, each of the `depth` stages packs at most the initial
volume times the words of a single base, with at most `depth` growth allowances above the bits of
the initial width. -/
theorem guessBitCharge_le_mul_depth (depth n width : ℕ) :
    guessBitCharge T growth r depth n width ≤ depth * (n * 2 ^ T.inputLanes r depth) *
      (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D) *
      (stageBits growth width + depth * Nat.clog 2 (growth + 1)) := by
  induction depth generalizing n width with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s := T.inputLanes r k
    let volume := n * 2 ^ T.inputLanes r (k + 1)
    let unit := guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D
    let bits := stageBits growth width
    let extra := Nat.clog 2 (growth + 1)
    have child : T.nextBases n * 2 ^ s ≤ volume :=
      (Nat.le_mul_of_pos_right _ (divisor_pos T.degrees)).trans_eq (T.positions_eq n s).symm
    have rest := (ih (T.nextBases n) (growth * (width + 1))).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right unit (Nat.mul_le_mul_left k child))
        (Nat.add_le_add_right (stageBits_next growth width) (k * extra)))
    have first : _ ≤ volume * unit := stageWords_le T n s
    refine (Nat.add_le_add (Nat.mul_le_mul_right bits first) rest).trans ?_
    have hk : k * (bits + extra + k * extra) + bits ≤ (k + 1) * (bits + (k + 1) * extra) := by
      nlinarith
    calc _ = volume * unit * (k * (bits + extra + k * extra) + bits) := by
          dsimp only [bits, extra]
          ring
      _ ≤ volume * unit * ((k + 1) * (bits + (k + 1) * extra)) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
