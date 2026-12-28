/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.PitchTracking

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Foundations.Data.List.ArgMin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pitch refinement in the IMBE vocoder

The encoder of the Project 25 vocoder first estimates the pitch period to half a sample. It then
compares ten candidates near this estimate. For each one it fits a harmonic spectrum to the spectrum
of the speech, and it keeps the candidate with the least error in the upper bins. This file defines
this step and proves that it is consistent with the rest of the encoder. The standard does not state
these results.

## Main definitions

* `Cslib.IMBE.refinementCandidate`: the ten candidates.
* `Cslib.IMBE.refinementError`: the error of a fundamental frequency, equation (24).
* `Cslib.IMBE.refinedPitch`: the refined fundamental frequency.

## Main results

* `Cslib.IMBE.exists_refinedPitch_eq`: the refined frequency is the candidate with the least error.
* `Cslib.IMBE.encodePitch_refinedPitch_eq_floor`: for an initial estimate in the standard periods,
  the refined frequency encodes via the unclamped equation (45) floor without saturating at 207.
* `Cslib.IMBE.lastBin_mem_Icc`: the sum (24) is never empty and stays inside the transform.
* `Cslib.IMBE.refinementError_refinedPitch_eq_zero`: if the spectrum is harmonic for one of the
  candidates, the refined frequency has the error zero.

## Implementation notes

The initial estimate is counted in half samples, as in `Cslib.IMBE.initialPitch`. Among candidates
with the same error the one with the shortest period is taken, as in the flow chart.

The sum (24) starts at bin 50, which can be inside the band of a harmonic, and ends at or just below
the center of one, while the amplitudes (28) come from whole bands. So for one candidate these
amplitudes do not have to give the least value of (24), in contrast to
`Cslib.IMBE.fitError_amplitude_le`.

A frequency with the error zero does not have to be the one that the spectrum was made with.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §5.1.5, pp. 16–17, and
  Annex K, Flow Chart 12, pp. 117–118
-/

public section

namespace Cslib.IMBE

open Finset Real

/-- The ten candidates for the fundamental frequency near the initial estimate of the period, which
is `p` half samples. Their periods differ from it by `-9/8, -7/8, …, 9/8` samples. -/
@[expose] noncomputable def refinementCandidate (p : ℕ) (j : Fin 10) : ℝ :=
  2 * π / (p / 2 + (2 * j - 9) / 8)

/-- The last bin of the sum (24), at or just below the center of the last harmonic that the sum
includes. -/
@[expose] noncomputable def lastBin (ω : ℝ) : ℤ :=
  ⌊⌊0.9254 * π / ω - 0.5⌋ * (256 / (2 * π)) * ω⌋

/-- The error `E_R` of a fundamental frequency, equation (24): the squared distance of the spectrum
`S` from the synthetic spectrum fitted over whole harmonic bands, over the bins from 50 to
`lastBin ω`. -/
@[expose] noncomputable def refinementError (w : ℤ → ℝ) (S : ℤ → ℂ) (ω : ℝ) : ℝ :=
  ∑ m ∈ Icc 50 (lastBin ω), ‖S m - synthetic w ω (amplitude w ω S) m‖ ^ 2

/-- The refined fundamental frequency: the first candidate with the least error. -/
@[expose] noncomputable def refinedPitch (w : ℤ → ℝ) (S : ℤ → ℂ) (p : ℕ) : ℝ :=
  refinementCandidate p
    (((List.finRange 10).argmin fun j => refinementError w S (refinementCandidate p j)).getD 0)

variable {w : ℤ → ℝ} {S : ℤ → ℂ} {p : ℕ}

/-- The refined frequency is the candidate with the least error, and among several of these the one
with the shortest period. -/
theorem exists_refinedPitch_eq (w : ℤ → ℝ) (S : ℤ → ℂ) (p : ℕ) :
    ∃ j, refinedPitch w S p = refinementCandidate p j ∧
      (∀ i, refinementError w S (refinementCandidate p j) ≤
        refinementError w S (refinementCandidate p i)) ∧
      ∀ i < j, refinementError w S (refinementCandidate p j) <
        refinementError w S (refinementCandidate p i) := by
  let f (j : Fin 10) := refinementError w S (refinementCandidate p j)
  obtain ⟨j, hj⟩ := List.exists_argmin_eq_some (f := f) (l := List.finRange 10) (by simp)
  refine ⟨j, by rw [refinedPitch, hj, Option.getD_some],
    fun i => List.le_of_mem_argmin (f := f) (List.mem_finRange i) hj,
    fun i hi => not_le.1 fun h => ?_⟩
  have := List.index_of_argmin (f := f) hj h
  rw [List.idxOf_finRange, List.idxOf_finRange] at this
  exact absurd hi (not_lt.2 this)

private theorem pos_of_le_period {ω : ℝ} (h : 19.875 ≤ 2 * π / ω) : 0 < ω := by
  by_contra hn
  have := div_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * π) (not_lt.1 hn)
  linarith

/-- The period of a candidate. -/
private theorem period_refinementCandidate (hp : p ∈ periods) (j : Fin 10) :
    2 * π / refinementCandidate p j = p / 2 + (2 * j - 9) / 8 := by
  have hp : (42 : ℝ) ≤ p := by exact_mod_cast (mem_periods.1 hp).1
  rw [refinementCandidate, div_div_cancel₀ (by positivity)]

/-- The periods of the candidates are within 9/8 samples of the initial estimate. -/
theorem abs_period_refinementCandidate_sub_le (hp : p ∈ periods) (j : Fin 10) :
    |2 * π / refinementCandidate p j - p / 2| ≤ 9 / 8 := by
  have hj : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have hj0 : (0 : ℝ) ≤ j := j.val.cast_nonneg
  rw [period_refinementCandidate hp, abs_le]
  constructor <;> linarith

/-- The periods of the candidates are between 19.875 and 123.125 samples. -/
theorem period_refinementCandidate_mem_Icc (hp : p ∈ periods) (j : Fin 10) :
    2 * π / refinementCandidate p j ∈ Set.Icc 19.875 123.125 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_period_refinementCandidate_sub_le hp j)
  have h3 : (42 : ℝ) ≤ p := by exact_mod_cast (mem_periods.1 hp).1
  have h4 : (p : ℝ) ≤ 244 := by exact_mod_cast (mem_periods.1 hp).2
  constructor <;> linarith

/-- **The refined frequency encodes without clamping**: for any initial estimate in `periods`, its
clamped pitch code equals the unclamped equation (45) floor, so it lies in `0..207` without
saturation. -/
theorem encodePitch_refinedPitch_eq_floor (hp : p ∈ periods) :
    encodePitch (refinedPitch w S p) = ⌊4 * π / refinedPitch w S p - 39⌋₊ := by
  obtain ⟨j, hj, -⟩ := exists_refinedPitch_eq w S p
  exact hj ▸ encodePitch_eq_floor
    ((period_refinementCandidate_mem_Icc hp j).2.trans_lt (by norm_num))

/-- For the periods of the candidates the sum (24) ends between the bins 99 and 117. So it is not
empty, and it stays inside the 256 point transform. -/
theorem lastBin_mem_Icc {ω : ℝ} (h : 2 * π / ω ∈ Set.Icc 19.875 123.125) :
    lastBin ω ∈ Set.Icc 99 117 := by
  have hω := pos_of_le_period h.1
  have hc : 0 < 256 / (2 * π) * ω := by positivity
  have h1 := Int.floor_le (0.9254 * π / ω - 0.5)
  have h2 := Int.lt_floor_add_one (0.9254 * π / ω - 0.5)
  have e : 0.9254 * π / ω * (256 / (2 * π) * ω) = 118.4512 := by field_simp; norm_num
  have hs : 256 / (2 * π) * ω ≤ 256 / 19.875 := by
    have h3 := h.1
    rw [le_div_iff₀ hω] at h3
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hl : 256 / 123.125 ≤ 256 / (2 * π) * ω := by
    have h3 := h.2
    rw [div_le_iff₀ hω] at h3
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [lastBin, mul_assoc, Set.mem_Icc, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
  generalize (⌊0.9254 * π / ω - 0.5⌋ : ℤ) = n at h1 h2 ⊢
  constructor <;> cast_nlinarith

/-- A synthetic spectrum has the error zero at its own frequency, if the bands are at least one bin
wide. The window is as in `eq_amplitude_of_window_nonneg`. -/
theorem refinementError_synthetic (h0 : ∀ n, 0 ≤ w n) (hw : w ≠ 0)
    (hs : ∀ n, 110 < |n| → w n = 0) {ω : ℝ} (hω : 2 * π / 256 ≤ ω) (a : ℕ → ℂ) :
    refinementError w (synthetic w ω a) ω = 0 := by
  have : amplitude w ω (synthetic w ω a) = a :=
    funext fun l => amplitude_synthetic a (sum_norm_shape_sq_pos h0 hw hs hω l)
  simp [refinementError, this]

/-- **A harmonic spectrum is found.** If the spectrum is synthetic for one of the candidates, with
any amplitudes, the refined frequency has the error zero. The window is as in
`eq_amplitude_of_window_nonneg`. -/
theorem refinementError_refinedPitch_eq_zero (h0 : ∀ n, 0 ≤ w n) (hw : w ≠ 0)
    (hs : ∀ n, 110 < |n| → w n = 0) (hp : p ∈ periods) (j : Fin 10) (a : ℕ → ℂ) :
    refinementError w (synthetic w (refinementCandidate p j) a)
      (refinedPitch w (synthetic w (refinementCandidate p j) a) p) = 0 := by
  obtain ⟨k, hk, hle, -⟩ := exists_refinedPitch_eq w (synthetic w (refinementCandidate p j) a) p
  have h := period_refinementCandidate_mem_Icc hp j
  have h1 := (div_le_iff₀ (pos_of_le_period h.1)).1 h.2
  rw [hk]
  refine le_antisymm ((hle j).trans_eq (refinementError_synthetic h0 hw hs ?_ a))
    (sum_nonneg fun _ _ => sq_nonneg _)
  rw [div_le_iff₀ (by norm_num)]
  linarith [pos_of_le_period h.1]

end Cslib.IMBE
