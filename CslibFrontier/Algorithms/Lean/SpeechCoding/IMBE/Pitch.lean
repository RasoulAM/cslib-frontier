/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Batteries.Data.Nat.Lemmas
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Pitch and voicing codes of the IMBE vocoder

A frame of the Project 25 IMBE vocoder has an eight bit code for the fundamental frequency and one
bit for the voicing decision of each frequency band. The number of harmonics determines how the
decoder reads the other bits of the frame. This file proves that the decoder finds the number that
the encoder computes from the frequency before it is quantized, if the six most significant bits of
the pitch code are right and the period is at least 19.5 samples. The shortest period in the
standard is 19.875 samples. The standard says this without a proof. The frequencies are exact real
numbers.

## Main definitions

* `Cslib.IMBE.encodePitch`, `Cslib.IMBE.decodePitch`: the pitch code, equations (45) and (46).
* `Cslib.IMBE.harmonicCount`: the number of harmonics, equations (31) and (47).
* `Cslib.IMBE.encodeVoicing`, `Cslib.IMBE.decodeVoicing`: the code of the voicing decisions,
  equations (49) to (51).

## Main results

* `Cslib.IMBE.harmonicCount_decodePitch_of_div_eq`: the decoder finds the number of harmonics.
* `Cslib.IMBE.harmonicCount_decodePitch_mem_Icc`: this number is from 9 to 56 for the codes up to
  207.
* `Cslib.IMBE.encodePitch_le`: the periods of the standard have codes up to 207.
* `Cslib.IMBE.abs_period_sub_le`: the decoded period is within a quarter of a sample of a period of
  at least 19.5 samples.
* `Cslib.IMBE.encodePitch_decodePitch`: encoding a decoded frequency gives the same code.
* `Cslib.IMBE.decodeVoicing_encodeVoicing`: each harmonic gets the decision of its band.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 5.1.5 (p. 18)
  and Sections 6.1 and 6.2 (pp. 23-26).
-/

@[expose] public section

namespace Cslib.IMBE

open Real

variable {ω : ℝ}

/-- The code of a fundamental frequency, equation (45). It is 0 if the period is less than 19.5
samples or the frequency is not positive. -/
noncomputable def encodePitch (ω : ℝ) : ℕ := ⌊4 * π / ω - 39⌋₊

/-- The fundamental frequency of a code, equation (46). -/
noncomputable def decodePitch (b : ℕ) : ℝ := 4 * π / (b + 39.5)

/-- The number of harmonics at a fundamental frequency: equation (31) in the encoder and equation
(47) in the decoder. -/
noncomputable def harmonicCount (ω : ℝ) : ℕ := ⌊(0.9254 : ℝ) * ⌊π / ω + 0.25⌋₊⌋₊

private theorem period_decodePitch (b : ℕ) : 2 * π / decodePitch b = (b + 39.5) / 2 := by
  have : (b + 39.5 : ℝ) ≠ 0 := by positivity
  rw [decodePitch]
  field_simp
  ring

/-- Encoding a decoded frequency gives the same code. -/
theorem encodePitch_decodePitch (b : ℕ) : encodePitch (decodePitch b) = b := by
  have h : 4 * π / decodePitch b - 39 = b + 0.5 := by
    linear_combination 2 * period_decodePitch b
  rw [encodePitch, h, Nat.floor_eq_iff (by positivity)]
  constructor <;> norm_num

/-- The number of harmonics depends only on the code of the frequency without its last two bits, if
the period is at least 19.5 samples. -/
theorem harmonicCount_eq (h : 19.5 ≤ 2 * π / ω) :
    harmonicCount ω = 9254 * (encodePitch ω / 4 + 10) / 10000 := by
  have hx : 0 ≤ 4 * π / ω - 39 := by linarith [show 4 * π / ω = 2 * (2 * π / ω) by ring]
  have h1 : π / ω + 0.25 = (4 * π / ω - 39 + (40 : ℕ)) / (4 : ℕ) := by
    push_cast
    ring
  have h2 (n : ℕ) : (0.9254 : ℝ) * n = (9254 * n : ℕ) / (10000 : ℕ) := by
    push_cast
    ring
  rw [harmonicCount, h1, Nat.floor_div_natCast, Nat.floor_add_natCast hx, h2,
    Nat.floor_div_eq_div, encodePitch]
  congr 2
  omega

/-- The number of harmonics that the decoder computes from a code. -/
theorem harmonicCount_decodePitch (b : ℕ) :
    harmonicCount (decodePitch b) = 9254 * (b / 4 + 10) / 10000 := by
  rw [harmonicCount_eq, encodePitch_decodePitch]
  rw [period_decodePitch]
  linarith [b.cast_nonneg (α := ℝ)]

/-- **The decoder finds the number of harmonics of the encoder**, which is computed from the
frequency before it is quantized, from any code with the right six most significant bits. The
period must be at least 19.5 samples. -/
theorem harmonicCount_decodePitch_of_div_eq (h : 19.5 ≤ 2 * π / ω) {b : ℕ}
    (hb : b / 4 = encodePitch ω / 4) : harmonicCount (decodePitch b) = harmonicCount ω := by
  rw [harmonicCount_decodePitch, hb, harmonicCount_eq h]

/-- The codes up to 207 give 9 to 56 harmonics, the frames of `amplitude_bits`. -/
theorem harmonicCount_decodePitch_mem_Icc {b : ℕ} (hb : b ≤ 207) :
    harmonicCount (decodePitch b) ∈ Set.Icc 9 56 := by
  rw [harmonicCount_decodePitch, Set.mem_Icc]
  omega

/-- Periods of at most 123.125 samples, the longest in the standard, have codes up to 207. -/
theorem encodePitch_le (h : 2 * π / ω ≤ 123.125) : encodePitch ω ≤ 207 := by
  rw [encodePitch, ← Nat.lt_succ_iff, Nat.floor_lt' (by norm_num)]
  push_cast
  linarith [show 4 * π / ω = 2 * (2 * π / ω) by ring]

/-- The period of the decoded frequency is within a quarter of a sample of the period that was
encoded, if that is at least 19.5 samples. -/
theorem abs_period_sub_le (h : 19.5 ≤ 2 * π / ω) :
    |2 * π / decodePitch (encodePitch ω) - 2 * π / ω| ≤ 1 / 4 := by
  have h1 : 4 * π / ω = 2 * (2 * π / ω) := by ring
  have h2 := Nat.floor_le (show 0 ≤ 4 * π / ω - 39 by linarith)
  have h3 := Nat.lt_floor_add_one (4 * π / ω - 39)
  rw [period_decodePitch, encodePitch, abs_le]
  constructor <;> linarith

/-- The code of the voicing decisions `v 1, …, v K`, equation (49): the first decision is the most
significant bit. -/
def encodeVoicing (K : ℕ) (v : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin K => v (K - i)

/-- The decoded voicing decision of harmonic `l`: the bit of its band, which is `bandCount l` by
equation (50). It is only meaningful if there is such a band, `bandCount l ≤ K`. -/
def decodeVoicing (K b l : ℕ) : Bool := b.testBit (K - bandCount l)

/-- The decoded voicing decision is given by equation (51). -/
theorem toNat_decodeVoicing {K l : ℕ} (h : bandCount l ≤ K) (b : ℕ) :
    (decodeVoicing K b l).toNat =
      b / 2 ^ (K - bandCount l) - 2 * (b / 2 ^ (K + 1 - bandCount l)) := by
  rw [decodeVoicing, Nat.toNat_testBit, Nat.sub_add_comm h, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- Each harmonic gets the voicing decision of its band. -/
theorem decodeVoicing_encodeVoicing (v : ℕ → Bool) {L l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) :
    decodeVoicing (bandCount L) (encodeVoicing (bandCount L) v) l = v (bandCount l) := by
  have h1 : 1 ≤ bandCount l := by unfold bandCount; split <;> omega
  have h2 : bandCount l ≤ bandCount L := by unfold bandCount; split <;> split <;> omega
  rw [decodeVoicing, encodeVoicing, Nat.testBit_ofBits_lt _ _ (by omega)]
  congr 1
  simp only
  omega

end Cslib.IMBE
