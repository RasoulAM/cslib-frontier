/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Nat.Log
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The speech codec G.711

ITU-T Recommendation G.711 encodes each sample of a telephone signal in eight bits by one of two
laws, the A-law and the μ-law. A law cuts the range of the samples into intervals that grow with
the magnitude, and the decoder returns one value for each interval. The error is therefore
roughly proportional to the magnitude of a sample, except near zero.

The Recommendation defines the laws by tables. Here both come from one sequence, `scale`, which has
sixteen equal steps between successive powers of two: from number `16` on, the decision values of
the A-law are `scale n`, and from number `1` on those of the μ-law are `2 * scale n - 33`.

## Main definitions

* `Cslib.G711.aLaw`, `Cslib.G711.muLaw`: the two laws.
* `Cslib.G711.Law.encode`, `Cslib.G711.Law.decode`: the encoder and the decoder of a law.
* `Cslib.G711.muToA`, `Cslib.G711.aToMu`: the conversions between the laws.

## Main results

* `Cslib.G711.aLaw_index_spec`, `Cslib.G711.muLaw_index_spec`: the encoder chooses the interval of
  the table that contains the sample.
* `Cslib.G711.abs_aLaw_decode_encode_sub_le`, `Cslib.G711.abs_muLaw_decode_encode_sub_le`: the
  error of a sample is at most about one part in 32 of its magnitude.
* `Cslib.G711.aLaw_encode_decode`, `Cslib.G711.muLaw_encode_decode`: encoding a decoded value gives
  the same character signal, except that the μ-law has two signals for zero.
* `Cslib.G711.aToMu_muToA`, `Cslib.G711.muToA_aToMu`: converting to the other law and back changes
  only the last bit, and only for the eight values that the Recommendation lists.

## Conventions

Samples are integers in the units of the tables: the A-law covers magnitudes below `4096` and the
μ-law magnitudes below `8159`, and larger ones are encoded as the last interval. The
Recommendation leaves open how to encode a sample equal to a decision value. Here it belongs to the
interval further from zero, and the sample `0` is positive. Bit 1 of a character signal, the
polarity bit, is the most significant bit. The optional suppression of the all-zero character
signal (§3.2) is not included.

A law does not always choose the nearest decoder output: the A-law decodes `64` to `66`, although
`63` is also an output.

## References

* [ITU-T, *Recommendation G.711*][ITUTG711], Tables 1 and 2 (pp. 3–6) for the laws, and Tables 3
  and 4 with Note 2 (pp. 7–10) for the conversions. The bounds on the error are not stated there.
-/

@[expose] public section

namespace Cslib.G711

/-- The scale shared by the two laws: sixteen equal steps between successive powers of two. -/
def scale (n : ℕ) : ℕ := (16 + n % 16) * 2 ^ (n / 16)

/-- The number of the step of `scale` that contains `y`, for `16 ≤ y`. -/
def scaleIndex (y : ℕ) : ℕ := 16 * (y.log2 - 4) + (y / 2 ^ (y.log2 - 4) - 16)

private theorem scale_succ (n : ℕ) : scale (n + 1) = scale n + 2 ^ (n / 16) := by
  unfold scale
  rcases (by omega : (n + 1) % 16 = n % 16 + 1 ∧ (n + 1) / 16 = n / 16 ∨
    n % 16 = 15 ∧ (n + 1) % 16 = 0 ∧ (n + 1) / 16 = n / 16 + 1) with ⟨h, h'⟩ | ⟨h, h', h''⟩
  · rw [h, h']; ring
  · rw [h, h', h'', pow_succ]; ring

private theorem strictMono_scale : StrictMono scale :=
  strictMono_nat_of_lt_succ fun n => by
    rw [scale_succ]; exact Nat.lt_add_of_pos_right (by positivity)

/-- `scaleIndex y` is the step that contains `y`. -/
theorem scaleIndex_spec {y : ℕ} (hy : 16 ≤ y) :
    scale (scaleIndex y) ≤ y ∧ y < scale (scaleIndex y + 1) := by
  have h4 : 4 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by norm_num) (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h4
  have hlo : 2 ^ (4 + e) ≤ y := he ▸ Nat.pow_log_le_self 2 (by omega)
  have hhi : y < 2 ^ (4 + e + 1) := he ▸ Nat.lt_pow_succ_log_self (by norm_num) y
  have hp : 0 < 2 ^ e := by positivity
  have h1 : 16 ≤ y / 2 ^ e := (Nat.le_div_iff_mul_le hp).2 (by rw [pow_add] at hlo; omega)
  have h2 : y / 2 ^ e < 32 := (Nat.div_lt_iff_lt_mul hp).2 (by
    rw [pow_succ, pow_add] at hhi; omega)
  have hi : scaleIndex y = 16 * e + (y / 2 ^ e - 16) := by
    simp [scaleIndex, Nat.log2_eq_log_two, he]
  have hd : scaleIndex y / 16 = e := by omega
  have hm : 16 + scaleIndex y % 16 = y / 2 ^ e := by omega
  rw [scale_succ, scale, hd, hm]
  exact ⟨Nat.div_mul_le_self y _, by
    simpa [Nat.add_mul, Nat.mul_comm] using Nat.lt_div_mul_add (a := y) hp⟩

/-- An encoding law. That `index` finds the right interval between the decision values is proved for
each law, in `aLaw_index_spec` and `muLaw_index_spec`. -/
structure Law where
  /-- The decision value with number `n`. -/
  decision : ℕ → ℕ
  /-- The number of the interval that contains a magnitude. -/
  index : ℕ → ℕ
  /-- The number of an interval has seven bits. -/
  index_lt : ∀ x, index x < 128
  /-- The quantized value of the interval between the decision values `n` and `n + 1`. -/
  level : ℕ → ℕ
  /-- The bits that are inverted for transmission. -/
  mask : BitVec 8

namespace Law

/-- The character signal of a sample: polarity bit, then interval number, with inverted bits. -/
def encode (L : Law) (v : ℤ) : BitVec 8 :=
  BitVec.ofNat 8 ((if 0 ≤ v then 128 else 0) + L.index v.natAbs) ^^^ L.mask

/-- The value at the decoder output. -/
def decode (L : Law) (c : BitVec 8) : ℤ :=
  let b := (c ^^^ L.mask).toNat
  if 128 ≤ b then L.level (b - 128) else -L.level b

/-- The decoder returns the level of the interval, with the sign of the sample. -/
theorem decode_encode (L : Law) (v : ℤ) :
    L.decode (L.encode v) =
      if 0 ≤ v then (L.level (L.index v.natAbs) : ℤ) else -L.level (L.index v.natAbs) := by
  have h := L.index_lt v.natAbs
  have hb : (L.encode v ^^^ L.mask).toNat = (if 0 ≤ v then 128 else 0) + L.index v.natAbs := by
    rw [encode, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by split <;> omega)
  simp only [decode, hb]
  split <;> simp; omega

/-- The error of a sample is the error of its magnitude. -/
theorem abs_decode_encode_sub (L : Law) (v : ℤ) :
    |L.decode (L.encode v) - v| = |(L.level (L.index v.natAbs) : ℤ) - v.natAbs| := by
  rw [L.decode_encode]
  split
  · congr 1; omega
  · rw [← abs_neg]; congr 1; omega

end Law

/-- The **A-law**, Table 1/G.711. The interval with number `n` has the decoder output value number
`n + 1`. The even bits are inverted (Note 2). -/
def aLaw : Law where
  decision n := if n < 16 then 2 * n else scale n
  index x := if x < 32 then x / 2 else min 127 (scaleIndex x)
  index_lt x := by split <;> omega
  level n := if n < 16 then 2 * n + 1 else scale n + 2 ^ (n / 16) / 2
  mask := 0x55

/-- The **μ-law**, Table 2/G.711. The interval with number `n` has the decoder output value number
`n`. The first decision value is `0` because subtraction of natural numbers is truncated.
The seven bits after the polarity bit are inverted, which gives the numbers `255 - n` and `127 - n`
of Note 2. -/
def muLaw : Law where
  decision n := 2 * scale n - 33
  index x := min 127 (scaleIndex ((x + 33) / 2))
  index_lt x := by omega
  level n := 2 * scale n + 2 ^ (n / 16) - 33
  mask := 0x7F

/-- Below overload, `aLaw.index x` is the interval of Table 1 that contains `x`. -/
theorem aLaw_index_spec {x : ℕ} (hx : x < 4096) :
    aLaw.decision (aLaw.index x) ≤ x ∧ x < aLaw.decision (aLaw.index x + 1) := by
  by_cases h : x < 32
  · have h16 : scale 16 = 32 := by decide
    simp only [aLaw, h, ite_true]
    refine ⟨by split <;> omega, ?_⟩
    split
    · omega
    · rw [show x / 2 + 1 = 16 by omega, h16]; exact h
  · have hs := scaleIndex_spec (y := x) (by omega)
    have h16 : 16 ≤ scaleIndex x := by
      have : scale 16 < scale (scaleIndex x + 1) := by
        rw [show scale 16 = 32 by decide]; omega
      have := strictMono_scale.lt_iff_lt.1 this; omega
    have h128 : scaleIndex x < 128 := strictMono_scale.lt_iff_lt.1
      (hs.1.trans_lt (by rw [show scale 128 = 4096 by decide]; exact hx))
    simp only [aLaw, h, ite_false, min_eq_right (by omega : scaleIndex x ≤ 127)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hs

/-- Below overload, `muLaw.index x` is the interval of Table 2 that contains `x`. -/
theorem muLaw_index_spec {x : ℕ} (hx : x < 8159) :
    muLaw.decision (muLaw.index x) ≤ x ∧ x < muLaw.decision (muLaw.index x + 1) := by
  have hs := scaleIndex_spec (y := (x + 33) / 2) (by omega)
  have h128 : scaleIndex ((x + 33) / 2) < 128 := strictMono_scale.lt_iff_lt.1
    (hs.1.trans_lt (by rw [show scale 128 = 4096 by decide]; omega))
  simp only [muLaw, min_eq_right (by omega : scaleIndex ((x + 33) / 2) ≤ 127)]
  omega

/-- **Precision of the A-law**: the error is at most `1` or the 32nd part of the magnitude. -/
theorem abs_aLaw_decode_encode_sub_le {v : ℤ} (hv : |v| < 4096) :
    |aLaw.decode (aLaw.encode v) - v| ≤ max 1 (|v| / 32) := by
  have hx : v.natAbs < 4096 := by rw [Int.abs_eq_natAbs] at hv; omega
  obtain ⟨h1, h2⟩ := aLaw_index_spec hx
  rw [Law.abs_decode_encode_sub, Int.abs_eq_natAbs v]
  generalize v.natAbs = x at *
  generalize aLaw.index x = n at *
  by_cases hn : n < 16
  · have h16 : scale 16 = 32 := by decide
    simp only [aLaw, hn, ite_true] at h1 h2 ⊢
    have : x < 2 * n + 2 := by
      split at h2
      · omega
      · rw [show n + 1 = 16 by omega, h16] at h2; omega
    rw [abs_le]; omega
  · obtain ⟨e, he⟩ : ∃ e, n / 16 = e + 1 := ⟨n / 16 - 1, by omega⟩
    simp only [aLaw, hn, ite_false, show ¬ n + 1 < 16 by omega, scale_succ] at h1 h2 ⊢
    have hq : 16 * 2 ^ (n / 16) ≤ scale n := Nat.mul_le_mul_right _ (by omega)
    rw [he, pow_succ] at h2 hq ⊢
    generalize 2 ^ e = p at *
    generalize scale n = d at *
    push_cast
    rw [abs_le]; omega

/-- **Precision of the μ-law**: the error is at most the 32nd part of the magnitude
increased by `33`. -/
theorem abs_muLaw_decode_encode_sub_le {v : ℤ} (hv : |v| < 8159) :
    |muLaw.decode (muLaw.encode v) - v| ≤ (|v| + 33) / 32 := by
  have hx : v.natAbs < 8159 := by rw [Int.abs_eq_natAbs] at hv; omega
  obtain ⟨h1, h2⟩ := muLaw_index_spec hx
  rw [Law.abs_decode_encode_sub, Int.abs_eq_natAbs v]
  generalize v.natAbs = x at *
  generalize muLaw.index x = n at *
  simp only [muLaw, scale_succ] at h1 h2 ⊢
  have hq : 16 * 2 ^ (n / 16) ≤ scale n := Nat.mul_le_mul_right _ (by omega)
  have hp : 0 < 2 ^ (n / 16) := by positivity
  generalize 2 ^ (n / 16) = p at *
  generalize scale n = d at *
  rw [abs_le]; omega

/-- **Every A-law character signal survives decoding and encoding again.** -/
theorem aLaw_encode_decode : ∀ c, aLaw.encode (aLaw.decode c) = c := by decide +kernel

/-- μ-law: only the character signal of negative zero changes. -/
theorem muLaw_encode_decode : ∀ c,
    muLaw.encode (muLaw.decode c) = if c = 0x7F then 0xFF else c := by
  decide +kernel

/-- Table 3/G.711: the A-law decoder output value number for the one of the μ-law,
from `0` to `127`. -/
def muToANumber (m : ℕ) : ℕ :=
  if m ≤ 15 then m / 2 + 1 else if m ≤ 32 then m - 7 else if m ≤ 35 then 2 * m - 39
  else if m ≤ 47 then m - 3 else if m = 48 then 46
  else if m ≤ 63 then m - 1 else if m ≤ 79 then m else m + 1

/-- Table 4/G.711: the μ-law decoder output value number for the one of the A-law,
from `1` to `128`. -/
def aToMuNumber (a : ℕ) : ℕ :=
  if a ≤ 8 then 2 * a - 1 else if a ≤ 24 then a + 7 else if a ≤ 32 then (a + 39) / 2
  else if a ≤ 44 then a + 3 else if a ≤ 48 then (a + 51) / 2 else if a ≤ 63 then a + 1
  else if a ≤ 79 then a else a - 1

/-- μ-law character signal to A-law. -/
def muToA (c : BitVec 8) : BitVec 8 :=
  ((c &&& 0x80) ||| BitVec.ofNat 8 (muToANumber ((c ^^^ 0x7F) &&& 0x7F).toNat - 1)) ^^^ 0x55

/-- A-law character signal to μ-law. -/
def aToMu (c : BitVec 8) : BitVec 8 :=
  ((c &&& 0x80) ||| BitVec.ofNat 8 (aToMuNumber (((c ^^^ 0x55) &&& 0x7F).toNat + 1))) ^^^ 0x7F

/-- **From the μ-law to the A-law and back** (Note 2 to Tables 3 and 4): only the values with
numbers 0, 2, 4, 6, 8, 10, 12 and 14 change, and only in the last bit. -/
theorem aToMu_muToA : ∀ c : BitVec 8, aToMu (muToA c) =
    if ((c ^^^ 0x7F) &&& 0x7F).toNat ∈ [0, 2, 4, 6, 8, 10, 12, 14] then c ^^^ 1 else c := by
  decide +kernel

/-- **From the A-law to the μ-law and back** (Note 2 to Tables 3 and 4): only the values with
numbers 26, 28, 30, 32, 45, 47, 63 and 80 change, and only in the last bit. -/
theorem muToA_aToMu : ∀ c : BitVec 8, muToA (aToMu c) =
    if ((c ^^^ 0x55) &&& 0x7F).toNat + 1 ∈ [26, 28, 30, 32, 45, 47, 63, 80] then c ^^^ 1
    else c := by
  decide +kernel

-- The printed rows of Tables 1 and 2, and Note 3: a level is the middle of its interval.
private example : [1,32,33,48,49,64,65,80,81,96,97,112,113,127,128].map
    aLaw.decision =
  [2,64,68,128,136,256,272,512,544,1024,1088,2048,2176,3968,4096] := by decide
private example : [0,1,2,16,17,32,33,48,49,64,65,80,81,96,97,112,113,126,127,128].map
    muLaw.decision =
  [0,1,3,31,35,95,103,223,239,479,511,991,1055,2015,2143,4063,4319,7647,7903,8159] := by decide
private example : [0,32,48,64,80,96,112,127].map aLaw.level =
  [1,66,132,264,528,1056,2112,4032] := by
  decide
private example : [0,1,16,32,48,64,80,96,112,126,127].map muLaw.level =
  [0,2,33,99,231,495,1023,2079,4191,7775,8031] := by decide
private example : (List.range 128).all fun n =>
  2 * aLaw.level n == aLaw.decision n + aLaw.decision (n + 1) := by decide +kernel
private example : (List.range 127).all fun n =>
  2 * muLaw.level (n + 1) == muLaw.decision (n + 1) + muLaw.decision (n + 2) := by decide +kernel

-- Tables 3 and 4 in full; the Recommendation leaves out the rows from 88 and from 99 on.
private example : (List.range 128).map muToANumber =
  [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
    97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
    116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] := by
  decide +kernel
private example : (List.range' 1 128).map aToMuNumber =
  [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 32, 33, 33, 34, 34, 35, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 48, 49,
    49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 64, 65, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92,
    93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
  decide +kernel

-- The first intervals of Tables 1 and 2; Note 2 to Table 1 inverts the even bits.
private example : aLaw.encode 0 = 0b10000000 ^^^ 0b01010101 ∧ aLaw.encode (-1) = 0b01010101 ∧
    muLaw.encode 0 = 0b11111111 ∧ muLaw.encode (-1) = 0b01111110 := by decide +kernel

-- One half period of the 1 kHz test signals of Tables 5 and 6, which do not print these values.
private example : [0x34, 0x21, 0x21, 0x34].map aLaw.decode = [-1120, -2624, -2624, -1120] := by
  decide +kernel
private example : [0x1E, 0x0B, 0x0B, 0x1E].map muLaw.decode = [-2207, -5215, -5215, -2207] := by
  decide +kernel

private example : aLaw.decode (aLaw.encode 64) = 66 ∧ aLaw.level 31 = 63 := by decide +kernel

end Cslib.G711
