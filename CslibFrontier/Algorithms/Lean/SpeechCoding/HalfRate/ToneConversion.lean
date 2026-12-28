/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch
import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ToneFrame

/-!
# Conversion of tone frames from the half-rate to the full-rate vocoder of Project 25

The half-rate vocoder has special frames for tones, such as DTMF digits. The full-rate vocoder has
none. A converter between the two sends a tone as a voice frame in which only one or two harmonics
of a fundamental frequency are not zero. Annex J of the half-rate standard gives the fundamental
frequency and the harmonics for each tone.

This file proves how near the harmonics are to the tone, in the table and after the pitch code of
the full-rate vocoder. It also compares the numbers of harmonics. The half-rate standard gives the
number of the converted frame by equation (66), and the full-rate vocoder computes it from the
fundamental frequency, equations (31) and (47). The two numbers differ for 70 of the 154 tones.

The standard says that the converted frame is quantized as a voice frame. It does not say which of
the two numbers the quantizer uses. If it uses equation (66), the full-rate decoder reads the frames
of the 70 tones with another number of harmonics. If it uses its own number, only the tones 120 to
122 are affected: their harmonic in Annex J is above this number, so that the frame does not have
it.

## Main definitions

* `Cslib.HalfRate.toneFrequencies`: the frequencies of a tone, Table 9.
* `Cslib.HalfRate.toneParams`: the fundamental frequency and the harmonics, Annex J.
* `Cslib.HalfRate.toneOmega`, `Cslib.HalfRate.toneHarmonicCount`: the fundamental frequency in
  radians and the number of harmonics, equations (65) and (66).

## Main results

* `Cslib.HalfRate.abs_toneParams_sub_le`, `Cslib.HalfRate.abs_toneParams_sub_le_of_single`: the
  harmonics are within 20 Hz of the tone, and within 0.05 Hz for a single tone.
* `Cslib.HalfRate.abs_decodePitch_toneOmega_sub_le`: with the frequency that the full-rate decoder
  finds, they are within 43 Hz.
* `Cslib.HalfRate.toneHarmonicCount_mem_Icc`, `Cslib.HalfRate.ncard_toneHarmonicCount_ne`: the
  number of equation (66) is at most two larger than that of the full-rate vocoder, and it is larger
  for 70 tones.
* `Cslib.HalfRate.harmonicCount_lt_iff`: the harmonic is above the number of the full-rate vocoder
  exactly for the tones 120 to 122.

## Implementation notes

* The fundamental frequency of a single tone is a factor times the index. For the indices 65 to 76
  the standard has the factor 5.2803. This file has 5.2083, which is 31.25 / 6 with four decimals,
  because the harmonic is the sixth and the other nine factors are 31.25 divided by the harmonic.
  With the printed factor the harmonic for the index 76 would be more than 32 Hz too high.
* The harmonics of the single tones are given by a formula, which is checked against the rows of
  Annex J. It gives the first harmonic with a fundamental frequency of at most 400 Hz.
* The voicing decisions and the amplitudes, equations (67) and (68), are not included. The index
  255, the amplitude zero, has no frequency and is not included.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 7 (p. 20, Table 9), Section 8
  (pp. 22-23) and Annex J (p. 42).
* [TIA, *Project 25 Vocoder Description*][TIA102BABA], Section 5.1 (p. 18) and Section
  6.1 (pp. 23-24).
-/

@[expose] public section

namespace Cslib.HalfRate

open Real Cslib.IMBE

/-- The two frequencies of a tone in Hz. -/
structure ToneFrequencies where
  /-- The lower frequency. -/
  low : ℚ
  /-- The higher frequency. -/
  high : ℚ

/-- The parameters of the voice frame for a tone. -/
structure ToneParams where
  /-- The fundamental frequency `f₀` in Hz. -/
  fundamental : ℚ
  /-- The harmonic `l₁` for the lower frequency. -/
  lowHarmonic : ℕ
  /-- The harmonic `l₂` for the higher frequency. -/
  highHarmonic : ℕ

/-- The frequencies of the tones 128 to 163, Table 9, the lower one first. -/
def dualTones : List ToneFrequencies :=
  [⟨941, 1336⟩, ⟨697, 1209⟩, ⟨697, 1336⟩, ⟨697, 1477⟩, ⟨770, 1209⟩, ⟨770, 1336⟩, ⟨770, 1477⟩,
  ⟨852, 1209⟩, ⟨852, 1336⟩, ⟨852, 1477⟩, ⟨697, 1633⟩, ⟨770, 1633⟩, ⟨852, 1633⟩, ⟨941, 1633⟩,
  ⟨941, 1209⟩, ⟨941, 1477⟩, ⟨820, 1162⟩, ⟨606, 1052⟩, ⟨606, 1162⟩, ⟨606, 1279⟩, ⟨672, 1052⟩,
  ⟨672, 1162⟩, ⟨672, 1279⟩, ⟨743, 1052⟩, ⟨743, 1162⟩, ⟨743, 1279⟩, ⟨606, 1430⟩, ⟨672, 1430⟩,
  ⟨743, 1430⟩, ⟨820, 1430⟩, ⟨820, 1052⟩, ⟨820, 1279⟩, ⟨350, 440⟩, ⟨440, 480⟩, ⟨480, 620⟩,
  ⟨350, 490⟩]

/-- The frequencies of the tone with the index `I` in Hz, Table 9, the lower one first. A single
frequency is given twice. This is meant for the indices 5 to 122 and 128 to 163. -/
def toneFrequencies (I : ℕ) : ToneFrequencies :=
  if I < 128 then ⟨31.25 * I, 31.25 * I⟩ else dualTones.getD (I - 128) ⟨0, 0⟩

/-- The fundamental frequency in Hz and the two harmonics for the tones 128 to 163, Annex J. -/
def dualToneParams : List ToneParams :=
  [⟨78.5, 12, 17⟩, ⟨173.48, 4, 7⟩, ⟨70, 10, 19⟩, ⟨87, 8, 17⟩, ⟨109.95, 7, 11⟩, ⟨191.68, 4, 7⟩,
  ⟨70.17, 11, 21⟩, ⟨71.06, 12, 17⟩, ⟨121.58, 7, 11⟩, ⟨212, 4, 7⟩, ⟨116.41, 6, 14⟩, ⟨96.15, 8, 17⟩,
  ⟨71, 12, 23⟩, ⟨234.26, 4, 7⟩, ⟨134.38, 7, 9⟩, ⟨134.35, 7, 11⟩, ⟨68.33, 12, 17⟩, ⟨150.89, 4, 7⟩,
  ⟨67.82, 9, 17⟩, ⟨86.5, 7, 15⟩, ⟨95.79, 7, 11⟩, ⟨166.92, 4, 7⟩, ⟨67.7, 10, 19⟩, ⟨74.74, 10, 14⟩,
  ⟨105.9, 7, 11⟩, ⟨92.78, 8, 14⟩, ⟨101.55, 6, 14⟩, ⟨84.02, 8, 17⟩, ⟨67.83, 11, 21⟩,
  ⟨102.3, 8, 14⟩, ⟨117, 7, 9⟩, ⟨117.49, 7, 11⟩, ⟨87.78, 4, 5⟩, ⟨70.83, 6, 7⟩, ⟨122, 4, 5⟩,
  ⟨70, 5, 7⟩]

/-- The factors of the fundamental frequency for the single tones, Annex J. The factor number `n`
is for the harmonic `n + 1`. The standard has 5.2803 for the sixth, see the implementation notes. -/
def singleToneFactors : List ℚ :=
  [31.25, 15.625, 10.417, 7.8125, 6.25, 5.2083, 4.4643, 3.9063, 3.4722, 3.125]

/-- The harmonic for the single tone with the index `I`, Annex J. -/
def singleToneHarmonic (I : ℕ) : ℕ := (10 * I + 127) / 128

/-- The parameters `f₀`, `l₁` and `l₂` of the tone with the index `I`, Annex J. This is meant for
the indices 5 to 122 and 128 to 163. -/
def toneParams (I : ℕ) : ToneParams :=
  if I < 128 then
    ⟨singleToneFactors.getD (singleToneHarmonic I - 1) 0 * I,
      singleToneHarmonic I, singleToneHarmonic I⟩
  else dualToneParams.getD (I - 128) ⟨0, 0, 0⟩

/-- The harmonics in the rows of Annex J for the indices 5 to 122. -/
private example : (List.range' 5 118).map singleToneHarmonic =
  List.replicate 8 1 ++ List.replicate 13 2 ++ List.replicate 13 3 ++ List.replicate 13 4 ++
  List.replicate 13 5 ++ List.replicate 12 6 ++ List.replicate 13 7 ++ List.replicate 13 8 ++
  List.replicate 13 9 ++ List.replicate 7 10 := by decide +kernel

/-- With the printed factor 5.2803 the sixth harmonic for the index 76 is more than 32 Hz too high.
-/
private example : 32 < 6 * (5.2803 * 76) - (toneFrequencies 76).low := by decide +kernel

/-- The indices of the tones with a frequency, Table 9. -/
def HasFrequency (I : ℕ) : Prop := 5 ≤ I ∧ I ≤ 122 ∨ 128 ≤ I ∧ I ≤ 163

instance : DecidablePred HasFrequency := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- These are the valid tone indices without 255, the amplitude zero. -/
private example (I : BitVec 8) : IsToneIndex I ↔ HasFrequency I.toNat ∨ I.toNat = 255 :=
  or_assoc.symm

/-- The fundamental frequency for the tone with the index `I` in radians per sample, equation (65).
-/
noncomputable def toneOmega (I : ℕ) : ℝ := 2 * π / 8000 * (toneParams I).fundamental

/-- The number of harmonics for the tone with the index `I`, equation (66). -/
def toneHarmonicCount (I : ℕ) : ℕ := ⌊3812.5 / (toneParams I).fundamental⌋₊

private theorem forall_tone {p : ℕ → Prop} (h : ∀ I ∈ List.range 164, HasFrequency I → p I) {I : ℕ}
    (hI : HasFrequency I) : p I :=
  h I (List.mem_range.2 (by unfold HasFrequency at hI; omega)) hI

/-- **The harmonics are near the tone.** They are within 20 Hz of the two frequencies. -/
theorem abs_toneParams_sub_le {I : ℕ} (hI : HasFrequency I) :
    |(toneParams I).lowHarmonic * (toneParams I).fundamental - (toneFrequencies I).low| ≤ 20 ∧
      |(toneParams I).highHarmonic * (toneParams I).fundamental - (toneFrequencies I).high| ≤ 20 :=
  forall_tone (p := fun I =>
    |(toneParams I).lowHarmonic * (toneParams I).fundamental - (toneFrequencies I).low| ≤ 20 ∧
      |(toneParams I).highHarmonic * (toneParams I).fundamental - (toneFrequencies I).high| ≤ 20)
    (by decide +kernel) hI

/-- The harmonic for a single tone is within 0.05 Hz of its frequency. -/
theorem abs_toneParams_sub_le_of_single {I : ℕ} (h5 : 5 ≤ I) (h122 : I ≤ 122) :
    |(toneParams I).lowHarmonic * (toneParams I).fundamental - 31.25 * I| ≤ 0.05 := by
  have : ∀ I ∈ List.range' 5 118,
      |(toneParams I).lowHarmonic * (toneParams I).fundamental - 31.25 * I| ≤ 0.05 := by
    decide +kernel
  exact this I (List.mem_range'_1.2 ⟨h5, by omega⟩)

/-- The pitch code of the tone, computed with rational numbers. -/
private def toneCode (I : ℕ) : ℕ := ⌊16000 / (toneParams I).fundamental - 39⌋₊

private theorem toneParams_bounds {I : ℕ} (hI : HasFrequency I) :
    67 ≤ (toneParams I).fundamental ∧ (toneParams I).fundamental ≤ 400 :=
  forall_tone (p := fun I => 67 ≤ (toneParams I).fundamental ∧ (toneParams I).fundamental ≤ 400)
    (by decide +kernel) hI

private theorem period_toneOmega {I : ℕ} (hI : HasFrequency I) :
    2 * π / toneOmega I = 8000 / (toneParams I).fundamental := by
  have : (0 : ℝ) < (toneParams I).fundamental := by
    exact_mod_cast (by linarith [(toneParams_bounds hI).1])
  rw [toneOmega]
  field_simp

private theorem period_toneOmega_lt {I : ℕ} (hI : HasFrequency I) :
    2 * π / toneOmega I < 123.5 := by
  have h : (67 : ℝ) ≤ (toneParams I).fundamental := by exact_mod_cast (toneParams_bounds hI).1
  rw [period_toneOmega hI, div_lt_iff₀ (by linarith)]
  linarith

/-- The full-rate vocoder encodes each tone via the unclamped equation (45) floor without saturating
at the upper clamp `207`. -/
theorem encodePitch_toneOmega_eq_floor {I : ℕ} (hI : HasFrequency I) :
    encodePitch (toneOmega I) = ⌊4 * π / toneOmega I - 39⌋₊ :=
  encodePitch_eq_floor (period_toneOmega_lt hI)

private theorem encodePitch_toneOmega {I : ℕ} (hI : HasFrequency I) :
    encodePitch (toneOmega I) = toneCode I := by
  have h : 4 * π / toneOmega I - 39 = ((16000 / (toneParams I).fundamental - 39 : ℚ) : ℝ) := by
    rw [show 4 * π / toneOmega I = 2 * (2 * π / toneOmega I) by ring, period_toneOmega hI]
    push_cast
    ring
  rw [encodePitch_toneOmega_eq_floor hI, h, toneCode, ← Int.floor_toNat,
    ← Int.floor_toNat, Rat.floor_cast]

private theorem le_period_toneOmega {I : ℕ} (hI : HasFrequency I) :
    19.5 ≤ 2 * π / toneOmega I := by
  obtain ⟨h0, h1⟩ := toneParams_bounds hI
  have h0' : (0 : ℝ) < (toneParams I).fundamental := by exact_mod_cast (by linarith)
  have h1' : ((toneParams I).fundamental : ℝ) ≤ 400 := by exact_mod_cast h1
  rw [period_toneOmega hI, le_div_iff₀ h0']
  linarith

private theorem harmonicCount_toneOmega {I : ℕ} (hI : HasFrequency I) :
    harmonicCount (toneOmega I) = 9254 * (toneCode I / 4 + 10) / 10000 := by
  rw [harmonicCount_eq (le_period_toneOmega hI) (period_toneOmega_lt hI), encodePitch_toneOmega hI]

/-- The full-rate decoder finds the number of harmonics that the full-rate encoder computes. -/
theorem harmonicCount_decodePitch_toneOmega {I : ℕ} (hI : HasFrequency I) :
    harmonicCount (decodePitch (encodePitch (toneOmega I))) = harmonicCount (toneOmega I) :=
  harmonicCount_decodePitch_of_div_eq (le_period_toneOmega hI) (period_toneOmega_lt hI) rfl

/-- **The harmonics of the full-rate decoder are near the tone.** The frequency is quantized by the
pitch code. The harmonics of the decoded frequency, in Hz, are within 43 Hz of the tone. -/
theorem abs_decodePitch_toneOmega_sub_le {I : ℕ} (hI : HasFrequency I) :
    let f : ℝ := 8000 * decodePitch (encodePitch (toneOmega I)) / (2 * π)
    |(toneParams I).lowHarmonic * f - (toneFrequencies I).low| ≤ 43 ∧
      |(toneParams I).highHarmonic * f - (toneFrequencies I).high| ≤ 43 := by
  have h := forall_tone (p := fun I =>
    |(toneParams I).lowHarmonic * (16000 / (toneCode I + 39.5)) - (toneFrequencies I).low| ≤ 43 ∧
      |(toneParams I).highHarmonic * (16000 / (toneCode I + 39.5)) - (toneFrequencies I).high| ≤ 43)
    (by decide +kernel) hI
  have hf : 8000 * decodePitch (encodePitch (toneOmega I)) / (2 * π) =
      ((16000 / (toneCode I + 39.5) : ℚ) : ℝ) := by
    rw [encodePitch_toneOmega hI, decodePitch]
    push_cast
    field_simp
    norm_num
  dsimp only
  rw [hf]
  exact_mod_cast h

/-- **The number of harmonics of equation (66)** is at least the number that the full-rate vocoder
computes from the same frequency, and at most two more. -/
theorem toneHarmonicCount_mem_Icc {I : ℕ} (hI : HasFrequency I) :
    toneHarmonicCount I ∈ Set.Icc (harmonicCount (toneOmega I))
      (harmonicCount (toneOmega I) + 2) := by
  rw [harmonicCount_toneOmega hI, Set.mem_Icc]
  exact forall_tone (p := fun I => 9254 * (toneCode I / 4 + 10) / 10000 ≤ toneHarmonicCount I ∧
    toneHarmonicCount I ≤ 9254 * (toneCode I / 4 + 10) / 10000 + 2) (by decide +kernel) hI

/-- There are 154 tones with a frequency. -/
theorem ncard_hasFrequency : {I | HasFrequency I}.ncard = 154 := by
  have : {I | HasFrequency I} = ↑((Finset.range 164).filter HasFrequency) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, HasFrequency]
    omega
  rw [this, Set.ncard_coe_finset]
  decide +kernel

/-- **The two numbers of harmonics differ for 70 tones.** -/
theorem ncard_toneHarmonicCount_ne :
    {I | HasFrequency I ∧ toneHarmonicCount I ≠ harmonicCount (toneOmega I)}.ncard = 70 := by
  have : {I | HasFrequency I ∧ toneHarmonicCount I ≠ harmonicCount (toneOmega I)} =
      ↑((Finset.range 164).filter fun I => HasFrequency I ∧
        toneHarmonicCount I ≠ 9254 * (toneCode I / 4 + 10) / 10000) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨hI, h⟩
      exact ⟨by unfold HasFrequency at hI; omega, hI, harmonicCount_toneOmega hI ▸ h⟩
    · rintro ⟨-, hI, h⟩
      exact ⟨hI, (harmonicCount_toneOmega hI).symm ▸ h⟩
  rw [this, Set.ncard_coe_finset]
  decide +kernel

/-- Equation (66) gives enough harmonics for each tone. -/
theorem le_toneHarmonicCount {I : ℕ} (hI : HasFrequency I) :
    (toneParams I).highHarmonic ≤ toneHarmonicCount I :=
  forall_tone (p := fun I => (toneParams I).highHarmonic ≤ toneHarmonicCount I)
    (by decide +kernel) hI

/-- **Three tones have a harmonic above the number of the full-rate vocoder.** They are the single
tones 120 to 122, at 3750, 3781.25 and 3812.5 Hz. The full-rate decoder finds the same number by
`harmonicCount_decodePitch_toneOmega`, so its frame does not have this harmonic. -/
theorem harmonicCount_lt_iff {I : ℕ} (hI : HasFrequency I) :
    harmonicCount (toneOmega I) < (toneParams I).highHarmonic ↔ 120 ≤ I ∧ I ≤ 122 := by
  rw [harmonicCount_toneOmega hI]
  exact forall_tone (p := fun I =>
    9254 * (toneCode I / 4 + 10) / 10000 < (toneParams I).highHarmonic ↔ 120 ≤ I ∧ I ≤ 122)
    (by decide +kernel) hI

end Cslib.HalfRate
