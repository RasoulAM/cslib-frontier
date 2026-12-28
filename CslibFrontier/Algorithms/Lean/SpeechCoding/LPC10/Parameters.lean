/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson

import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MinimumDelay
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Simulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The parameters of the speech codec LPC-10

LPC-10, Federal Standard 1015, sends speech at 2400 bit/s. The receiver excites a filter by pulses
at the pitch period, or by noise, and the transmitter sends the pitch, the amplitude and the
reflection coefficients of the filter: ten in a voiced frame and four in a nonvoiced one. This file
has the tables that encode and decode these parameters, and facts about them that the standard does
not state.

## Main definitions

* `Cslib.LPC10.Quantizer`: a table of the standard, with its encoder and decoder.
* `Cslib.LPC10.reflectionTable`, `Cslib.LPC10.amplitudeTable`: the tables of the reflection
  coefficients and of the amplitude.
* `Cslib.LPC10.errorFilter`: the inverse of the synthesis filter.
* `Cslib.LPC10.decodeVoicing`: the decoder of the pitch and voicing field.

## Main results

* `Cslib.LPC10.aeval_errorFilter_ne_zero_of_value_eq`: the synthesis filter is stable for every
  combination of codes that have decoded values.
* `Cslib.LPC10.value_toInt_eq_none_iff`: the only codes without a decoded value are the codes
  `10000` of `RC(1)` and `RC(2)`.
* `Cslib.LPC10.index_of_value_eq`: encoding a decoded coefficient gives the same index.
* `Cslib.LPC10.exists_amplitude_value_index`: the decoded amplitude is within 11 percent, for
  amplitudes up to 511.
* `Cslib.LPC10.decodeVoicing_of_cpop_le_one`, `Cslib.LPC10.decodeVoicing_xor_ne`: one wrong bit
  never turns a voiced frame into an unvoiced one or a transition, or the reverse.

## Conventions

Reflection coefficients are integers in units of `0.0001`, the precision of the tables. The rows of
a table have consecutive indices and adjacent ranges, so a table is given by its first index, the
"From" column without its first entry, and the "Decode" column. Inputs outside the table get the
first or the last index.

The scanned standard has three irregular rows. In the tables of `RC(3)` and `RC(4)` the inputs
`.6807` and `-.7236` are in two rows; here they belong to the second one. In the table of `RC(5)`
the code `1111` has the index `1`; here it is `-1`, as two's complement requires.

The standard asks for interpolation when the amplitude is decoded. This is not included.

## References

* [General Services Administration, *Federal Standard 1015*][FEDSTD1015], Section 3.4 (pp. 3–4) for
  the pitch, Section 3.5 (p. 4) for the amplitude, and Section 3.6 (pp. 4–7) for the reflection
  coefficients.
-/

public section

open Polynomial Filter Topology

namespace Cslib.LPC10

open LinearPrediction

/-- A table of the standard for one parameter. Its rows have consecutive indices. -/
structure Quantizer where
  /-- The index of the first row. -/
  first : ℤ
  /-- The least input of each row after the first one. -/
  cuts : List ℤ
  /-- The decoded value of each row. -/
  values : List ℤ

namespace Quantizer

/-- The encoder: the index of the row that contains the input. -/
@[expose] def index (q : Quantizer) (v : ℤ) : ℤ := q.first + q.cuts.countP (· ≤ v)

/-- The decoder: the value in the row with index `i`, or `none` if the table has no such row. -/
@[expose] def value (q : Quantizer) (i : ℤ) : Option ℤ :=
  if q.first ≤ i then q.values[(i - q.first).toNat]? else none

end Quantizer

/-- The tables of the reflection coefficients `RC(1)` to `RC(10)`, in units of `0.0001`. -/
@[expose] def reflectionTable (j : Fin 10) : Quantizer :=
  match j with
  | 0 | 1 => ⟨-15,
      [-9843, -9687, -9530, -9374, -9062, -8749, -8280, -7655, -6874, -6093, -5312, -4218,
       -3124, -2031, -937, 938, 2032, 3125, 4219, 5313, 6094, 6875, 7656, 8281, 8750, 9063,
       9375, 9531, 9688, 9844],
      [-9844, -9688, -9531, -9375, -9218, -8906, -8438, -7812, -7187, -6406, -5625, -4688,
       -3593, -2500, -1406, 313, 1406, 2500, 3593, 4688, 5625, 6406, 7187, 7812, 8438, 8906,
       9218, 9375, 9531, 9688, 9844]⟩
  | 2 => ⟨-16,
      [-5890, -5455, -5018, -4582, -4147, -3711, -3275, -2839, -2403, -1966, -1531, -1095, -659,
       -223, 213, 649, 1140, 1576, 2012, 2448, 2884, 3319, 3756, 4192, 4627, 5063, 5500, 5935,
       6371, 6807, 7243],
      [-6033, -5598, -5164, -4729, -4295, -3860, -3426, -2991, -2557, -2122, -1687, -1253, -818,
       -384, 51, 485, 920, 1355, 1789, 2224, 2658, 3093, 3527, 3962, 4396, 4831, 5266, 5700,
       6135, 6569, 7004, 7438]⟩
  | 3 => ⟨-16,
      [-7626, -7236, -6845, -6454, -6064, -5673, -5282, -4892, -4501, -4111, -3720, -3329,
       -2939, -2548, -2157, -1767, -1328, -937, -547, -156, 235, 625, 1016, 1406, 1797, 2188,
       2578, 2969, 3360, 3750, 4141],
      [-7774, -7383, -6993, -6602, -6211, -5821, -5430, -5040, -4649, -4258, -3868, -3477,
       -3086, -2696, -2305, -1914, -1524, -1133, -743, -352, 39, 429, 820, 1211, 1601, 1992,
       2382, 2773, 3164, 3554, 3945, 4336]⟩
  | 4 => ⟨-8,
      [-6046, -5323, -4599, -3876, -3152, -2429, -1706, -983, -213, 510, 1233, 1956, 2680, 3404,
       4127],
      [-6358, -5635, -4912, -4190, -3467, -2744, -2022, -1299, -577, 146, 869, 1591, 2314, 3037,
       3759, 4482]⟩
  | 5 => ⟨-8,
      [-7010, -6327, -5644, -4961, -4278, -3595, -2912, -2229, -1504, -821, -138, 545, 1228,
       1911, 2594],
      [-7315, -6631, -5948, -5264, -4581, -3897, -3213, -2530, -1846, -1162, -479, 205, 888,
       1572, 2256, 2939]⟩
  | 6 => ⟨-8,
      [-5473, -4808, -4144, -3479, -2815, -2151, -1487, -823, -116, 548, 1212, 1876, 2541, 3205,
       3870],
      [-5762, -5098, -4434, -3770, -3106, -2442, -1778, -1114, -450, 214, 878, 1542, 2206, 2870,
       3534, 4198]⟩
  | 7 => ⟨-8,
      [-6241, -5567, -4894, -4220, -3547, -2873, -2200, -1526, -810, -137, 537, 1210, 1884,
       2557, 3231],
      [-6539, -5865, -5191, -4517, -3843, -3169, -2496, -1822, -1148, -474, 200, 874, 1548,
       2222, 2895, 3569]⟩
  | 8 => ⟨-4,
      [-3076, -1907, -737, 433, 1639, 2808, 3978],
      [-3634, -2462, -1290, -118, 1054, 2226, 3398, 4570]⟩
  | 9 => ⟨-2,
      [-3116, -1202, 744],
      [-4043, -2129, -215, 1699]⟩

/-- Every table has one more row than cuts. -/
private theorem length_values_reflectionTable (j : Fin 10) :
    (reflectionTable j).values.length = (reflectionTable j).cuts.length + 1 := by
  fin_cases j <;> decide +kernel

private theorem mem_values_of_value_eq {q : Quantizer} {i d : ℤ} (h : q.value i = some d) :
    d ∈ q.values := by
  unfold Quantizer.value at h
  split_ifs at h
  exact List.mem_of_getElem? h

/-- The encoder only sends indices that the decoder knows. -/
theorem isSome_value_index (j : Fin 10) (v : ℤ) :
    ((reflectionTable j).value ((reflectionTable j).index v)).isSome := by
  have h := (reflectionTable j).cuts.countP_le_length (p := (· ≤ v))
  have hl := length_values_reflectionTable j
  simp only [Quantizer.value, Quantizer.index, le_add_iff_nonneg_right, Nat.cast_nonneg, ite_true,
    add_sub_cancel_left, Int.toNat_natCast, isSome_getElem?]
  omega

private theorem index_getElem : ∀ (j : Fin 10) (n : Fin (reflectionTable j).values.length),
    (reflectionTable j).index (reflectionTable j).values[n] = (reflectionTable j).first + n := by
  decide +kernel

/-- Encoding a decoded value gives the same index. -/
theorem index_of_value_eq {j : Fin 10} {i d : ℤ} (h : (reflectionTable j).value i = some d) :
    (reflectionTable j).index d = i := by
  unfold Quantizer.value at h
  split_ifs at h with hi
  obtain ⟨n, rfl⟩ := Int.le.dest hi
  rw [add_sub_cancel_left, Int.toNat_natCast] at h
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact index_getElem j ⟨n, hn⟩

/-- No decoded reflection coefficient has a magnitude above `0.9844`. -/
private theorem abs_le_of_value_eq {j : Fin 10} {i d : ℤ}
    (h : (reflectionTable j).value i = some d) :
    |d| ≤ 9844 := by
  have key : ∀ j : Fin 10, ∀ d ∈ (reflectionTable j).values, |d| ≤ 9844 := by decide +kernel
  exact key j d (mem_values_of_value_eq h)

/-- The numbers of bits of `RC(1)` to `RC(10)`, Section 3.3.2. -/
@[expose] def reflectionWidth : Fin 10 → ℕ := ![5, 5, 5, 5, 4, 4, 4, 4, 3, 2]

/-- A received code is an index in two's complement. The only codes without a decoded value are the
codes `10000` of `RC(1)` and `RC(2)`. -/
theorem value_toInt_eq_none_iff (j : Fin 10) (c : BitVec (reflectionWidth j)) :
    (reflectionTable j).value c.toInt = none ↔ j < 2 ∧ c.toInt = -16 := by
  revert c; fin_cases j <;> decide +kernel

/-- The prediction error filter with the reflection coefficients `k`. The standard defines `RC(1)`
as `R₁ / R₀`, so the coefficients have the sign opposite to that of `LinearPrediction.stepUp`. -/
@[expose] noncomputable def errorFilter (k : ℕ → ℝ) (m : ℕ) : ℝ[X] := stepUp (fun i => -k i) m

/-- The first coefficient is `R₁ / R₀`, as in Section 3.6.1. -/
theorem errorFilter_one_eq_levinson (r : ℤ → ℝ) :
    errorFilter (fun _ => r 1 / r 0) 1 = (levinson r 1).poly := by
  rw [levinson_one]
  simp [errorFilter, stepUp, stepUpOnce, sub_eq_add_neg]

private theorem aeval_errorFilter_ne_zero {k : ℕ → ℝ} {m : ℕ} (hk : ∀ i < m, |k i| < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : aeval w (errorFilter k m) ≠ 0 :=
  aeval_stepUp_ne_zero (fun i hi => by rw [abs_neg]; exact hk i hi) hw

/-- **The synthesis filter of a received frame is stable.** This holds for every combination of
codes that have decoded values, also after transmission errors. -/
theorem aeval_errorFilter_ne_zero_of_value_eq {k : ℕ → ℝ} {m : ℕ} {i d : Fin m → ℤ}
    (hm : m ≤ 10)
    (hd : ∀ j, (reflectionTable (j.castLE hm)).value (i j) = some (d j))
    (hk : ∀ j : Fin m, k j = d j / 10000) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (errorFilter k m) ≠ 0 := by
  refine aeval_errorFilter_ne_zero (fun n hn => ?_) hw
  have h : |(d ⟨n, hn⟩ : ℝ)| ≤ 9844 := by exact_mod_cast abs_le_of_value_eq (hd ⟨n, hn⟩)
  rw [hk ⟨n, hn⟩, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), div_lt_one (by norm_num)]
  linarith

/-- Two outputs of a synthesis filter with the same excitation approach each other: the filter
forgets its initial state. -/
theorem tendsto_sub_of_errorFilter {k : ℕ → ℝ} {m : ℕ} (hk : ∀ i < m, |k i| < 1)
    {x y : ℤ → ℝ} {n₀ : ℤ}
    (h : ∀ n ≥ n₀, filter x n (errorFilter k m) = filter y n (errorFilter k m)) :
    Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
  tendsto_sub_of_filter_eq (fun _ => aeval_errorFilter_ne_zero hk) h

/-! ### Amplitude -/

/-- The table of the root-mean-square amplitude, Section 3.5. -/
@[expose] def amplitudeTable : Quantizer :=
  ⟨0,
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 18, 22, 26, 31, 36, 43, 52, 61, 73, 87, 104, 124, 148,
      177, 211, 252, 301, 360, 429],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 19, 23, 27, 32, 39, 46, 55, 66, 79, 94, 113, 135,
      164, 192, 230, 275, 328, 392, 468]⟩

/-- The decoded amplitude differs from the amplitude, which is at most 511, by at most
11 percent. -/
theorem exists_amplitude_value_index (v : Fin 512) :
    ∃ d, amplitudeTable.value (amplitudeTable.index v.val) = some d ∧
      100 * |d - v.val| ≤ 11 * v.val := by
  have key : ∀ v : Fin 512, ∃ d ∈ amplitudeTable.value (amplitudeTable.index v.val),
      100 * |d - v.val| ≤ 11 * v.val := by decide +kernel
  exact key v

/-! ### Pitch and voicing -/

/-- The 60 pitch periods, in samples, with their codes. -/
@[expose] def pitchTable : List (ℕ × BitVec 7) :=
  [(156, 76), (152, 101), (148, 100), (144, 108), (140, 104), (136, 106), (132, 98), (128, 114),
   (124, 112), (120, 113), (116, 97), (112, 99), (108, 67), (104, 71), (100, 70), (96, 78), (92,
   74), (88, 75), (84, 73), (80, 77), (78, 69), (76, 85), (74, 81), (72, 83), (70, 82), (68,
   86), (66, 84), (64, 92), (62, 88), (60, 90), (58, 26), (56, 58), (54, 56), (52, 60), (50,
   52), (48, 54), (46, 50), (44, 51), (42, 49), (40, 53), (39, 37), (38, 45), (37, 41), (36,
   43), (35, 42), (34, 46), (33, 38), (32, 39), (31, 7), (30, 15), (29, 14), (28, 30), (27, 22),
   (26, 23), (25, 21), (24, 29), (23, 25), (22, 27), (21, 11), (20, 19)]

/-- All periods of the standard are from 20 to 156 samples. -/
theorem mem_Icc_of_mem_pitchTable {p : ℕ × BitVec 7} (hp : p ∈ pitchTable) :
    p.1 ∈ Set.Icc 20 156 := by
  have key : ∀ p ∈ pitchTable, 20 ≤ p.1 ∧ p.1 ≤ 156 := by decide +kernel
  exact key p hp

/-- The meaning of a received pitch and voicing code. -/
inductive Voicing
  /-- The frame is unvoiced. -/
  | unvoiced
  /-- The frame is in voicing transition. -/
  | transition
  /-- The frame is voiced with the given pitch period. -/
  | voiced (period : ℕ)
  /-- No frame has this code. -/
  | invalid
  deriving DecidableEq

/-- The decoder of the pitch and voicing field, Section 3.4.2. -/
@[expose] def decodeVoicing (c : BitVec 7) : Voicing :=
  if c.cpop.toNat ≤ 1 then .unvoiced
  else if 6 ≤ c.cpop.toNat then .transition
  else match pitchTable.find? (·.2 = c) with
    | some p => .voiced p.1
    | none => .invalid

/-- The decoder returns the period of each code. -/
theorem decodeVoicing_of_mem {p : ℕ × BitVec 7} (hp : p ∈ pitchTable) :
    decodeVoicing p.2 = .voiced p.1 := by
  have key : ∀ p ∈ pitchTable, decodeVoicing p.2 = .voiced p.1 := by decide +kernel
  exact key p hp

/-- One wrong bit does not change the voicing decision: a voiced frame is decoded as voiced or
invalid. -/
theorem decodeVoicing_xor_ne {p : ℕ × BitVec 7} (hp : p ∈ pitchTable) (i : Fin 7) :
    decodeVoicing (p.2 ^^^ 1#7 <<< i.val) ≠ .unvoiced ∧
      decodeVoicing (p.2 ^^^ 1#7 <<< i.val) ≠ .transition := by
  have key : ∀ p ∈ pitchTable, ∀ i : Fin 7,
      decodeVoicing (p.2 ^^^ 1#7 <<< i.val) ≠ .unvoiced ∧
        decodeVoicing (p.2 ^^^ 1#7 <<< i.val) ≠ .transition := by decide +kernel
  exact key p hp i

/-- One wrong bit in the code of an unvoiced frame, which is all zeros, or of a transition, which is
all ones, is corrected. -/
theorem decodeVoicing_of_cpop_le_one {e : BitVec 7} (he : e.cpop.toNat ≤ 1) :
    decodeVoicing e = .unvoiced ∧ decodeVoicing (~~~e) = .transition := by
  revert e; decide +kernel

/-- Two wrong bits never make a voiced frame of an unvoiced one or of a transition. -/
theorem decodeVoicing_double_error (i j : Fin 7) (n : ℕ) :
    decodeVoicing (1#7 <<< i.val ^^^ 1#7 <<< j.val) ≠ .voiced n ∧
      decodeVoicing (~~~(1#7 <<< i.val ^^^ 1#7 <<< j.val)) ≠ .voiced n := by
  have key : ∀ i j : Fin 7,
      decodeVoicing (1#7 <<< i.val ^^^ 1#7 <<< j.val) ∈ [Voicing.unvoiced, .invalid] ∧
        decodeVoicing (~~~(1#7 <<< i.val ^^^ 1#7 <<< j.val)) ∈ [Voicing.transition, .invalid] := by
    decide +kernel
  have := key i j
  constructor <;> intro h <;> simp [h] at this

end Cslib.LPC10
