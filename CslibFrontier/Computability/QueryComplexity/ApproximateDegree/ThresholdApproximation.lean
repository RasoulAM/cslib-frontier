/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.ThresholdDegree
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation

/-!
# Approximating Boolean functions by polynomial threshold functions

Round the low-degree part of the Fourier expansion to a sign. Its relative Hamming
error is bounded by the Fourier weight above the cutoff. The equivalence with weak
sign rounding allows the truncation to vanish on some inputs.

## Main results

* `Cslib.BitString.exists_isPTF_hammingDist_div_le_sum` gives the Fourier tail bound.
* `Cslib.BitString.exists_isPTF_hammingDist_div_le_noiseSensitivity` takes the floor
  of the reciprocal noise rate as the degree bound.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Proposition 5.6, p. 115.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rounding the degree-`k` truncation gives a PTF with error at most the omitted weight. -/
theorem exists_isPTF_hammingDist_div_le_sum (f : (ι → Bool) → Bool) (k : ℕ) :
    ∃ g, IsPTF k g ∧ (hammingDist g f : ℝ) / 2 ^ Fintype.card ι ≤
      ∑ S with k < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  let F := fun x => signVal (f x)
  refine ⟨signRound (lowDegreePart k F), BooleanAnalysis.isPTF_iff_exists_signRound_weak.2
    ⟨lowDegreePart k F, fun S hS => ?_, fun _ => rfl⟩, ?_⟩
  · rw [fourierCoeff_lowDegreePart, ite_eq_right (not_le.mpr hS)]
  · unfold lowDegreePart
    simpa [F, compl_filter] using
      hammingDist_signRound_sum_mul_chi_div_le f {S : Finset ι | #S ≤ k} (fourierCoeff F)

/-- **Low-degree PTF approximation** [O'Donnell, Proposition 5.6][ODonnell2014].
At noise rate `0 < δ ≤ 1/2`, degree at most `⌊1/δ⌋` suffices for relative Hamming
error at most three times the noise sensitivity. -/
theorem exists_isPTF_hammingDist_div_le_noiseSensitivity (f : (ι → Bool) → Bool)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    ∃ g, IsPTF ⌊1 / δ⌋₊ g ∧ (hammingDist g f : ℝ) / 2 ^ Fintype.card ι ≤
      3 * noiseSensitivity δ f := by
  obtain ⟨g, hg, he⟩ := exists_isPTF_hammingDist_div_le_sum f ⌊1 / δ⌋₊
  refine ⟨g, hg, he.trans (sum_fourierCoeff_sq_le_three_mul_noiseSensitivity hhalf ?_ f)⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1 / δ))).le

end Cslib.BitString
