/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Dot

/-!
# Bit-packing and word-parallel parity for bit lists

Executable bit-packing of a `List Bool` prefix into an arbitrary-precision `ℕ` bitmask
(`Cslib.BitString.packBitsLoop`), 64-bit SWAR bit parity (`Cslib.BitString.parityUInt64`), and
64-bit-chunked `ℕ` bit parity (`Cslib.BitString.natParityLoop`), together with their correctness
theorems bridging `Cslib.BitString.listDot` and `Cslib.BitString.lowBits`.

## Main definitions

* `Cslib.BitString.packBitsLoop`: tail-recursive packing of a prefix of a bit list into a `ℕ`
  bitmask.
* `Cslib.BitString.parityUInt64`: word-parallel XOR-fold bit parity of a `UInt64`.
* `Cslib.BitString.natParityLoop`: 64-bit-chunked bit parity of a `ℕ`.

## Main results

* `Cslib.BitString.testBit_packBitsLoop`: bit-level characterization of `packBitsLoop`.
* `Cslib.BitString.parityUInt64_eq_sum`: `parityUInt64` equals the `𝔽₂` sum of all 64 bits.
* `Cslib.BitString.natParityLoop_eq_sum`: `natParityLoop` equals the accumulator plus the `𝔽₂` sum
  of bits below a bound.
* `Cslib.BitString.listDot_lowBits_eq`: `listDot a (lowBits n v)` agrees with masked bit-packed
  parity.
* `Cslib.BitString.zipWith_xor_lowBits`: pointwise XOR of `lowBits` words equals `lowBits` of
  bitwise XOR.
* `Cslib.BitString.any_id_lowBits_of_lt`: for `m < 2 ^ n`, `(lowBits n m).any id = (m != 0)`.
-/

@[expose] public section

namespace Cslib.BitString

/-- Pack up to `rem` bits of a bit list into `acc` starting at bit offset `shift`. -/
def packBitsLoop : ℕ → ℕ → List Bool → ℕ → ℕ
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | rem + 1, shift, b :: bs, acc =>
    packBitsLoop rem (shift + 1) bs (if b then acc ||| (1 <<< shift) else acc)

/-- Bit parity of a 64-bit word via a 6-step XOR-fold. -/
@[inline] def parityUInt64 (w : UInt64) : Bool :=
  let w := w ^^^ (w >>> 32)
  let w := w ^^^ (w >>> 16)
  let w := w ^^^ (w >>> 8)
  let w := w ^^^ (w >>> 4)
  let w := w ^^^ (w >>> 2)
  let w := w ^^^ (w >>> 1)
  (w &&& 1) != 0

/-- Bit parity of a natural number folded with `acc` in 64-bit `UInt64` chunks. -/
def natParityLoop (m : ℕ) (acc : Bool) : Bool :=
  if m == 0 then acc
  else natParityLoop (m >>> 64) (xor acc (parityUInt64 m.toUInt64))
termination_by m
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero (by simp_all)) (by decide)

/-- The bit parity of zero is the initial accumulator. -/
@[simp]
theorem natParityLoop_zero (acc : Bool) : natParityLoop 0 acc = acc := by
  rw [natParityLoop]
  rfl

/-- Bit `k` of `packBitsLoop rem shift l acc` is the OR of `acc.testBit k` and the corresponding
bit of `l` when `k ∈ [shift, shift + rem)`. -/
theorem testBit_packBitsLoop (rem shift : ℕ) (l : List Bool) (acc k : ℕ) :
    (packBitsLoop rem shift l acc).testBit k =
      (acc.testBit k || (decide (shift ≤ k ∧ k < shift + rem) && l.getD (k - shift) false)) := by
  induction rem generalizing shift l acc with
  | zero => simp [packBitsLoop]
  | succ rem ih =>
    cases l with
    | nil => simp [packBitsLoop]
    | cons b bs =>
      rw [packBitsLoop, ih]
      rcases lt_trichotomy k shift with hlt | rfl | hgt
      · cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ shift ≤ k by omega,
          show ¬ shift + 1 ≤ k by omega]
      · cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      · cases b <;> by_cases hkr : k < shift + 1 + rem <;>
          simp [Nat.testBit_or, Nat.testBit_shiftLeft,
            show k - shift = (k - (shift + 1)) + 1 by omega, Nat.testBit_succ,
            show shift ≤ k by omega, show shift + 1 ≤ k by omega, hkr,
            show shift + (rem + 1) = shift + 1 + rem by omega]

/-- `parityUInt64 w` equals the `𝔽₂` sum of all 64 bits of `w`. -/
theorem parityUInt64_eq_sum (w : UInt64) :
    parityUInt64 w = ∑ i ∈ Finset.range 64, w.toNat.testBit i := by
  have hfold (k : ℕ) (x : UInt64) (hk : k < 64) :
      ∑ i ∈ Finset.range (2 * k), x.toNat.testBit i =
        ∑ i ∈ Finset.range k, (x ^^^ (x >>> UInt64.ofNat k)).toNat.testBit i := by
    rw [Nat.two_mul, Finset.sum_range_add]
    simp only [UInt64.toNat_xor, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (lt_trans hk (by decide : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hk,
      Nat.testBit_xor, Nat.testBit_shiftRight, ← Bool.add_eq_xor, Finset.sum_add_distrib]
  have hlsb (x : UInt64) : ((x &&& 1) != 0) = x.toNat.testBit 0 := by
    rw [Nat.testBit_zero]
    have h : (x &&& 1).toNat = x.toNat % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
    · have hx : x &&& 1 = 0 := UInt64.toNat_inj.mp (h.trans hm)
      simp [hx, hm]
    · have hx : x &&& 1 = 1 := UInt64.toNat_inj.mp (h.trans hm)
      simp [hx, hm]
  dsimp only [parityUInt64]
  rw [hfold 32 _ (by decide), hfold 16 _ (by decide), hfold 8 _ (by decide),
    hfold 4 _ (by decide), hfold 2 _ (by decide), hfold 1 _ (by decide), Finset.sum_range_one]
  exact hlsb _

/-- `natParityLoop m acc` equals `acc` plus the `𝔽₂` sum of the bits of `m` below any upper
bound `k` above all set bits of `m`. -/
theorem natParityLoop_eq_sum (m : ℕ) (acc : Bool) {k : ℕ}
    (hk : ∀ i, k ≤ i → m.testBit i = false) :
    natParityLoop m acc = acc + ∑ i ∈ Finset.range k, m.testBit i := by
  induction m using Nat.strongRecOn generalizing acc with
  | ind m ih =>
    rw [natParityLoop]
    split_ifs with hm0
    · obtain rfl : m = 0 := beq_iff_eq.mp hm0
      rw [Finset.sum_eq_zero fun _ _ => Nat.zero_testBit _, add_zero]
    · have hlt : m >>> 64 < m := Nat.shiftRight_eq_div_pow m 64 ▸
        Nat.div_lt_self (Nat.pos_of_ne_zero fun h => hm0 (beq_iff_eq.mpr h)) (by decide)
      rw [ih _ hlt _ fun i hi => (Nat.testBit_shiftRight ..).trans (hk _ (by omega)),
        ← Bool.add_eq_xor, parityUInt64_eq_sum, add_assoc]
      have hpad : ∑ i ∈ Finset.range k, m.testBit i = ∑ i ∈ Finset.range (64 + k), m.testBit i := by
        rw [Nat.add_comm 64 k, Finset.sum_range_add,
          Finset.sum_eq_zero fun i _ => hk _ (Nat.le_add_right k i), add_zero]
      rw [hpad, Finset.sum_range_add]
      refine congrArg (acc + ·) <| congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => by
        simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
          Finset.mem_range.mp hi, decide_true, Bool.true_and])
        (Finset.sum_congr rfl fun _ _ => Nat.testBit_shiftRight ..)

/-- The Boolean inner product `listDot a (lowBits n v)` equals the bit-packed masked parity of
`packBitsLoop n 0 a 0 &&& v` (short-circuited when `v = 0`). -/
theorem listDot_lowBits_eq (n : ℕ) (a : List Bool) (v : ℕ) :
    listDot a (lowBits n v) =
      (v != 0 && natParityLoop (packBitsLoop n 0 a 0 &&& v) false) := by
  have hcomm : listDot a (lowBits n v) = listDot (lowBits n v) a :=
    congrArg (List.foldl Bool.xor false) (List.zipWith_comm_of_comm Bool.and_comm)
  rw [hcomm, listDot_eq_sum_getD, Fin.sum_univ_eq_sum_range
    (fun i => (lowBits n v).getD i false * a.getD i false), length_lowBits]
  have hsum : ∑ i ∈ Finset.range n, (lowBits n v).getD i false * a.getD i false =
      ∑ i ∈ Finset.range n, (packBitsLoop n 0 a 0 &&& v).testBit i :=
    Finset.sum_congr rfl fun i hi => by
      simp [lowBits, Nat.testBit_and, testBit_packBitsLoop, Finset.mem_range.mp hi,
        Bool.mul_eq_and, Bool.and_comm]
  rw [hsum]
  cases hv0 : (v == 0)
  · rw [show (v != 0) = true by simp [bne, hv0], Bool.true_and, natParityLoop_eq_sum (k := n)]
    · rw [← Bool.zero_eq_false, zero_add]
    · intro i hi
      simp [Nat.testBit_and, testBit_packBitsLoop, show ¬ i < n by omega]
  · obtain rfl : v = 0 := beq_iff_eq.mp hv0
    rw [Finset.sum_eq_zero fun _ _ => by simp [Bool.zero_eq_false]]
    rfl

/-- Pointwise XOR of two `lowBits` words of width `n` equals `lowBits` of their bitwise XOR. -/
theorem zipWith_xor_lowBits (n u w : ℕ) :
    (lowBits n u).zipWith xor (lowBits n w) = lowBits n (u ^^^ w) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [lowBits, Nat.testBit_xor]

/-- For a natural `m < 2 ^ n`, `lowBits n m` contains a `true` bit iff `m ≠ 0`. -/
theorem any_id_lowBits_of_lt {n m : ℕ} (hm : m < 2 ^ n) :
    (lowBits n m).any id = (m != 0) := by
  rcases eq_or_ne m 0 with rfl | hne
  · simp [lowBits]
  · rw [bne_iff_ne.mpr hne]
    refine Bool.eq_true_of_not_eq_false fun h => hne <| Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.zero_testBit]
    by_cases hk : k < n
    · exact Bool.eq_false_of_not_eq_true <|
        List.any_eq_false.mp h _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    · exact Nat.testBit_lt_two_pow <|
        hm.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hk))

end Cslib.BitString
