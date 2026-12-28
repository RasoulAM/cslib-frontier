/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables
public import Mathlib.Analysis.Real.Pi.Bounds
import CslibFrontier.Algorithms.Lean.SpeechCoding.TableQuantizer
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The pitch and voicing codes of the Project 25 half-rate vocoder

The half-rate vocoder sends the fundamental frequency of a voice frame as one of 120 codes, and the
voicing decisions of the frame as one of 32 vectors with eight elements. Both are tables of the
standard. This file has the tables and proves facts about them that the standard does not state.

## Main definitions

* `Cslib.HalfRate.pitchTable`: the table of the frequencies and the numbers of harmonics, Annex A.
* `Cslib.HalfRate.IsPitchCode`: the codes that the encoder can choose for a frequency.
* `Cslib.HalfRate.voicingTable`: the voicing vectors, Annex B.
* `Cslib.HalfRate.decodeVoicing`: the decoded voicing decision of a harmonic.
* `Cslib.HalfRate.voicingDistance`: the distance that the encoder of the voicing decisions
  minimizes.

## Main results

* `Cslib.HalfRate.abs_frequency_sub_le`: the quantizer changes the frequency by at most 0.9 %, if
  the period is between 19.875 and 123.125 samples.
* `Cslib.HalfRate.isPitchCode_frequency_iff`: a frequency of the table has only its own code.
* `Cslib.HalfRate.harmonicCount_eq`: a formula for the numbers of harmonics in the table.
* `Cslib.HalfRate.voicingIndex_lt`: at the frequency of a code, each of its harmonics has an element
  of the voicing vectors.
* `Cslib.HalfRate.decodeVoicing_of_le`: the vectors from 16 are unvoiced.
* `Cslib.HalfRate.decodeVoicing_eq`: the decoder finds voicing decisions that are in the table, for
  the harmonics whose amplitude is not zero.

## Implementation notes

* The frequencies in Annex A are in cycles per sample, although the heading of the column is the
  symbol of the frequency in radians per sample. In this unit they are the reciprocals of periods
  from about 20.01 to 123.08 samples, inside the range of Section 4.1, which is 19.875 to 123.125.
* Equation (5) of the standard is `⌊16 ω / (2 π)⌋`, without the harmonic `l`. This is zero for each
  frequency of the table, so all harmonics would have the first element. This file has the factor
  `l`, which gives each harmonic the element for its own frequency.
* The definitions of the voicing decisions take one frequency for the encoder and the decoder. This
  is the decoded one, which the encoder also has.
* The vectors 0, 1 and 3 of the voicing table are equal, and so are the vectors 10, 13 and 15. The
  decoder finds the decisions and not the code.
* If two codes are as close to the frequency, `IsPitchCode` holds for both.
* The formula for the number of harmonics is not that of the full-rate vocoder,
  `Cslib.IMBE.harmonicCount`, which rounds `π / ω + 0.25` first.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Sections 4.1 and 4.2 (pp. 4-6), Annex A
  (p. 25) and Annex B (p. 26).
-/

@[expose] public section

namespace Cslib.HalfRate

open Real

/-- Annex A: for each code, the number of harmonics and the frequency in millionths of a cycle per
sample. -/
def pitchTable : List (ℕ × ℕ) :=
  [(9, 49971), (9, 49215), (9, 48471), (9, 47739), (9, 47010), (9, 46299), (10, 45601), (10,
    44905), (10, 44226), (10, 43558), (10, 42900), (10, 42246), (11, 41609), (11, 40979), (11,
    40356), (11, 39747), (11, 39148), (11, 38559), (12, 37971), (12, 37399), (12, 36839), (12,
    36278), (12, 35732), (13, 35198), (13, 34672), (13, 34145), (13, 33636), (13, 33133), (14,
    32635), (14, 32148), (14, 31670), (14, 31122), (15, 30647), (15, 30184), (15, 29728), (15,
    29272), (16, 28831), (16, 28395), (16, 27966), (16, 27538), (17, 27122), (17, 26712), (17,
    26304), (17, 25906), (18, 25515), (18, 25129), (18, 24746), (18, 24372), (19, 24002), (19,
    23636), (19, 23279), (20, 22926), (20, 22581), (20, 22236), (21, 21900), (21, 21570), (21,
    21240), (22, 20920), (22, 20605), (22, 20294), (23, 19983), (23, 19684), (23, 19386), (24,
    19094), (24, 18805), (24, 18520), (25, 18242), (25, 17965), (26, 17696), (26, 17431), (26,
    17170), (27, 16911), (27, 16657), (28, 16409), (28, 16163), (29, 15923), (29, 15686), (30,
    15411), (30, 15177), (30, 14946), (31, 14721), (31, 14496), (32, 14277), (32, 14061), (33,
    13847), (33, 13636), (34, 13430), (34, 13227), (35, 13025), (36, 12829), (36, 12634), (37,
    12444), (37, 12253), (38, 12068), (38, 11887), (39, 11703), (40, 11528), (40, 11353), (41,
    11183), (42, 11011), (42, 10845), (43, 10681), (43, 10517), (44, 10359), (45, 10202), (46,
    10050), (46, 9895), (47, 9747), (48, 9600), (48, 9453), (49, 9312), (50, 9172), (51, 9033),
    (52, 8896), (52, 8762), (53, 8633), (54, 8501), (55, 8375), (56, 8249), (56, 8125)]

/-- The number of harmonics of a voice frame with the code `b`. It is zero if `b` is not below 120.
-/
def harmonicCount (b : ℕ) : ℕ := (pitchTable.getD b (0, 0)).1

/-- The fundamental frequency of the code `b`, in radians per sample. It is zero if `b` is not below
120. -/
noncomputable def frequency (b : ℕ) : ℝ := 2 * π * ((pitchTable.getD b (0, 0)).2 / 10 ^ 6)

/-- The code `b` is one of a voice frame whose frequency is the closest to `ω`, Section 4.1. -/
def IsPitchCode (ω : ℝ) (b : ℕ) : Prop :=
  b < 120 ∧ ∀ c < 120, |frequency b - ω| ≤ |frequency c - ω|

/-- Each frequency has a code. -/
theorem exists_isPitchCode (ω : ℝ) : ∃ b, IsPitchCode ω b := by
  obtain ⟨b, hb, h⟩ := Finset.exists_min_image (Finset.range 120) (fun b => |frequency b - ω|)
    ⟨0, by simp⟩
  exact ⟨b, Finset.mem_range.1 hb, fun c hc => h c (Finset.mem_range.2 hc)⟩

/-- **A frequency of the table has only its own code.** -/
theorem isPitchCode_frequency_iff {b c : ℕ} (hb : b < 120) :
    IsPitchCode (frequency b) c ↔ c = b := by
  constructor
  · rintro ⟨hc, h⟩
    have h := h b hb
    rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero, frequency, frequency] at h
    have h : (pitchTable.getD c (0, 0)).2 = (pitchTable.getD b (0, 0)).2 := by
      have := mul_left_cancel₀ (by positivity) h
      rw [div_left_inj₀ (by positivity)] at this
      exact_mod_cast this
    have inj : ∀ c < 120, ∀ b < 120,
        (pitchTable.getD c (0, 0)).2 = (pitchTable.getD b (0, 0)).2 → c = b := by decide +kernel
    exact inj c hc b hb h
  · rintro rfl
    exact ⟨hb, fun d _ => by rw [sub_self, abs_zero]; exact abs_nonneg _⟩

/-- **The number of harmonics** in the table is `⌊0.9254 π / ω⌋`. The standard does not give a
formula. The table does not determine the constant, which is that of the full-rate vocoder. -/
theorem harmonicCount_eq {b : ℕ} (hb : b < 120) :
    harmonicCount b = ⌊0.9254 * π / frequency b⌋₊ := by
  have h : ∀ b < 120, 0 < (pitchTable.getD b (0, 0)).2 ∧
      harmonicCount b = 462700 / (pitchTable.getD b (0, 0)).2 := by decide +kernel
  obtain ⟨h0, h⟩ := h b hb
  rw [h, ← Nat.floor_div_eq_div (K := ℝ), frequency]
  have : ((pitchTable.getD b (0, 0)).2 : ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp
  norm_num

/-- If neighboring entries `a ≤ x ≤ b` differ by at most `2 * t` relative to `a`, one of them has
the relative distance at most `t` from `x`. -/
private theorem abs_sub_le_or {t x a b : ℝ} (ht : 0 ≤ t) (ha : a ≤ x) (hb : x ≤ b)
    (h : b - a ≤ 2 * t * a) : |b - x| ≤ t * x ∨ |a - x| ≤ t * x := by
  have := mul_le_mul_of_nonneg_left ha ht
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  by_contra! hc
  linarith

/-- The table has 9 to 56 harmonics. -/
theorem harmonicCount_mem_Icc {b : ℕ} (hb : b < 120) : harmonicCount b ∈ Set.Icc 9 56 := by
  have h : ∀ b < 120, 9 ≤ harmonicCount b ∧ harmonicCount b ≤ 56 := by decide +kernel
  exact h b hb

/-- **The quantizer changes the frequency by at most 0.9 %**, if the period is between 19.875 and
123.125 samples, the range of the standard. -/
theorem abs_frequency_sub_le {ω : ℝ} (h1 : 2 * π / 123.125 ≤ ω) (h2 : ω ≤ 2 * π / 19.875) {b : ℕ}
    (hb : IsPitchCode ω b) : |frequency b - ω| ≤ 0.009 * ω := by
  suffices h : ∃ i < 120, |frequency i - ω| ≤ 0.009 * ω by
    obtain ⟨i, hi, h⟩ := h
    exact (hb.2 i hi).trans h
  have hπ := pi_pos
  have hf0 : frequency 0 = 2 * π * (49971 / 10 ^ 6) := by simp [frequency, pitchTable]
  have hfn : frequency 119 = 2 * π * (8125 / 10 ^ 6) := by simp [frequency, pitchTable]
  have hω : 0 ≤ ω := le_trans (by positivity) h1
  have hs (i : ℕ) (hi : i < 119) :
      frequency i - frequency (i + 1) ≤ 2 * 0.009 * frequency (i + 1) := by
    have h : ∀ i < 119, 1000 * (pitchTable.getD i (0, 0)).2 ≤
        1018 * (pitchTable.getD (i + 1) (0, 0)).2 := by decide +kernel
    have h : (1000 * (pitchTable.getD i (0, 0)).2 : ℝ) ≤
        1018 * (pitchTable.getD (i + 1) (0, 0)).2 := by exact_mod_cast h i hi
    have := mul_le_mul_of_nonneg_left h hπ.le
    unfold frequency
    linarith
  norm_num at h1 h2 hf0 hfn
  rcases le_total ω (frequency 0) with h0 | h0
  · rcases le_total (frequency 119) ω with hn | hn
    · obtain ⟨i, hi, h1, h2⟩ := exists_le_le_succ (α := ℝᵒᵈ) (f := frequency) (n := 118) h0 hn
      rcases abs_sub_le_or (by norm_num) h2 h1 (hs i (by omega)) with h | h
      · exact ⟨i, by omega, h⟩
      · exact ⟨i + 1, by omega, h⟩
    · refine ⟨119, by decide, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      linarith
  · refine ⟨0, by decide, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Annex B, the rows 0 to 15. The first element of a vector is the most significant bit. The rows
16 to 31 are zero. -/
def voicingTable : List (BitVec 8) :=
  [0b11111111, 0b11111111, 0b11111110, 0b11111111, 0b11111100, 0b11011111, 0b11101111, 0b11111011,
    0b11110000, 0b11111000, 0b11100000, 0b11100001, 0b11000000, 0b11100000, 0b10000000,
    0b11100000]

/-- The element of the voicing vectors for the harmonic `l`, equation (5). -/
noncomputable def voicingIndex (ω : ℝ) (l : ℕ) : ℕ := ⌊l * (16 * ω / (2 * π))⌋₊

/-- The decoded voicing decision of the harmonic `l`, equation (7). It is unvoiced if the vectors
have no element for the harmonic, and for each `b` from 16. -/
noncomputable def decodeVoicing (ω : ℝ) (b l : ℕ) : Bool :=
  (voicingTable.getD b 0).getMsbD (voicingIndex ω l)

/-- The distance of the voicing decisions `v` of the bands to the vector `b`, equation (4), for `L`
harmonics with the amplitudes `M`. The band of the harmonic `l`, equation (6), is `bandCount l` as
in the full-rate vocoder. -/
noncomputable def voicingDistance (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) (v : ℕ → Bool) (b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, if v (IMBE.bandCount l) = decodeVoicing ω b l then 0 else |M l| ^ 2

/-- **Each harmonic has an element of the voicing vectors**, which have eight: the index is below 8
for the frequency and the harmonics of a code `b`. -/
theorem voicingIndex_lt {b l : ℕ} (hb : b < 120) (hl : l ≤ harmonicCount b) :
    voicingIndex (frequency b) l < 8 := by
  have h : ∀ b < 120, 16 * (harmonicCount b * (pitchTable.getD b (0, 0)).2) < 8 * 10 ^ 6 := by
    decide +kernel
  have h' : 16 * (l * (pitchTable.getD b (0, 0)).2) < 8 * 10 ^ 6 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)).trans_lt (h b hb)
  have h' : (16 * (l * (pitchTable.getD b (0, 0)).2) : ℝ) < 8 * 10 ^ 6 := by exact_mod_cast h'
  have hπ := pi_ne_zero
  rw [voicingIndex, Nat.floor_lt' (by decide), frequency]
  field_simp
  push_cast
  linarith

/-- Some vectors are in the table more than once, so the decoder does not find the code. -/
private example : voicingTable.getD 0 0 = voicingTable.getD 1 0 ∧
    voicingTable.getD 0 0 = voicingTable.getD 3 0 ∧
    voicingTable.getD 10 0 = voicingTable.getD 13 0 ∧
    voicingTable.getD 10 0 = voicingTable.getD 15 0 := by decide

/-- The vectors from 16 are unvoiced. -/
theorem decodeVoicing_of_le {b : ℕ} (hb : 16 ≤ b) (ω : ℝ) (l : ℕ) :
    decodeVoicing ω b l = false := by
  rw [decodeVoicing, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [voicingTable])]
  simp

/-- **The decoder finds voicing decisions that are in the table.** Let the decisions of a vector `n`
be those of `v` for each harmonic, and let `b` be a vector whose distance to `v` is at most that of
`n`. Then the decoder finds from `b` the decision of each harmonic whose amplitude is not zero. The
encoder takes a vector `b` with the least distance among the first 17, so this holds for each `n`
below 17. -/
theorem decodeVoicing_eq {ω : ℝ} {L : ℕ} {M : ℕ → ℝ} {v : ℕ → Bool} {b n : ℕ}
    (hb : voicingDistance ω L M v b ≤ voicingDistance ω L M v n)
    (h : ∀ l ∈ Finset.Icc 1 L, v (IMBE.bandCount l) = decodeVoicing ω n l) {l : ℕ}
    (hl : l ∈ Finset.Icc 1 L) (hM : M l ≠ 0) : decodeVoicing ω b l = v (IMBE.bandCount l) := by
  have h0 : voicingDistance ω L M v n = 0 :=
    Finset.sum_eq_zero fun l hl => ite_eq_left (h l hl)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).1
    ((hb.trans_eq h0).antisymm (Finset.sum_nonneg fun l _ => by positivity)) l hl
  by_contra hc
  rw [ite_eq_right (Ne.symm hc)] at hz
  exact hM (by simpa using hz)

end Cslib.HalfRate
