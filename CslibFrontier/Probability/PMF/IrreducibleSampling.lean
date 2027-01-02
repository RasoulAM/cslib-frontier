/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.IrreducibleSampling
public import CslibFrontier.Probability.PMF.RejectionSample
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Rejection sampling of monic irreducible polynomials

The correction to [GuruswamiRudraSudan2025, Algorithm 5.1.1, p. 98] includes the proper
divisor one and uses an equivalent remainder test at full degree. A uniform coefficient
tuple supplies the lower coefficients of each fresh monic polynomial. We analyze the
unbounded loop, counting proposals only. The bit complexity of a proposal and hence
Corollary 5.1.11 remain open.

## Main definitions

* `irreducibleStep`: a uniform proposal with the corrected Frobenius tests.

## Main results

* `rejectionSample_irreducibleStep`: the output is uniform over monic irreducibles.
* `irreducibleStep_expected_trials_le`: the loop takes at most twice the degree in expectation.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §5.1.2][GuruswamiRudraSudan2025].
-/

public section

namespace Cslib.Probability.PMF

open Polynomial Cslib.NumberTheory Cslib.FieldTheory.OreStickelberger
open scoped ENNReal

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- One iteration for positive degree. The list includes divisor one for degrees above one.
At degree zero the test accepts the unit polynomial, outside the sampling theorem. -/
noncomputable def irreducibleStep (n : ℕ) : PMF (Option F[X]) :=
  (uniformOfFintype (Fin n → F)).map fun c =>
    let f := monicOfTuple n c
    if (X ^ (Fintype.card F ^ n) - X) % f = 0 ∧
        ∀ g ∈ frobeniusGcds f n.properDivisors.toList, g = 1 then some f else none

variable {n : ℕ}

/-- Each accepted polynomial has exactly one preimage under the coefficient map. -/
private theorem irreducibleStep_some (hn : 0 < n) (f : F[X]) :
    irreducibleStep F n (some f) =
      if f ∈ monicIrredOfDeg F n then (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ else 0 := by
  have htest (c : Fin n → F) :
      ((X ^ (Fintype.card F ^ n) - X) % monicOfTuple n c = 0 ∧
        ∀ g ∈ frobeniusGcds (monicOfTuple n c) n.properDivisors.toList, g = 1) ↔
        Irreducible (monicOfTuple n c) := by
    have hd := monicOfTuple_natDegree n c
    simpa only [hd] using
      (irreducible_iff_properDivisorGcds (f := monicOfTuple n c) (hd.symm ▸ hn)).2.symm
  rw [irreducibleStep, PMF.map_apply]
  have hfiber (c : Fin n → F) :
      (some f = if (X ^ (Fintype.card F ^ n) - X) % monicOfTuple n c = 0 ∧
        ∀ g ∈ frobeniusGcds (monicOfTuple n c) n.properDivisors.toList, g = 1
        then some (monicOfTuple n c) else none) ↔
      f ∈ monicIrredOfDeg F n ∧ f = monicOfTuple n c := by
    split_ifs with hc
    · simp only [Option.some.injEq]
      exact ⟨fun he => ⟨he.symm ▸ (mem_monicIrredOfDeg_iff _ _ _).mpr
        ⟨monicOfTuple_monic n c, monicOfTuple_natDegree n c, (htest c).mp hc⟩, he⟩, And.right⟩
    · simp only [false_iff, not_and]
      rintro hmem rfl
      obtain ⟨_, _, hi⟩ := (mem_monicIrredOfDeg_iff _ _ _).mp hmem
      exact hc ((htest c).mpr hi)
  by_cases hf : f ∈ monicIrredOfDeg F n
  · obtain ⟨hm, hd, _⟩ := (mem_monicIrredOfDeg_iff _ _ _).mp hf
    have he := eq_monicOfTuple_of_monic_deg hm hd
    rw [tsum_eq_single (fun i : Fin n => f.coeff i.val)]
    · rw [ite_eq_left ((hfiber _).mpr ⟨hf, he⟩), ite_eq_left hf, uniformOfFintype_apply]
    · intro c hc
      exact ite_eq_right fun h => hc (monicOfTuple_injective n (((hfiber c).mp h).2.symm.trans he))
  · simp only [hfiber, hf, false_and, ↓reduceIte, tsum_zero]

private theorem irreducibleStep_accept (hn : 0 < n) :
    1 - irreducibleStep F n none =
      (monicIrredOfDeg F n).card * (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ := by
  rw [← tsum_some_eq_one_sub_none, tsum_eq_sum (s := monicIrredOfDeg F n) (fun f hf => by
    rw [irreducibleStep_some F hn, ite_eq_right hf])]
  rw [Finset.sum_congr rfl (fun f hf => (irreducibleStep_some F hn f).trans (ite_eq_left hf)),
    Finset.sum_const, nsmul_eq_mul]

/-- A positive degree ensures positive acceptance probability and almost sure termination. -/
theorem irreducibleStep_none_lt_one (hn : 0 < n) : irreducibleStep F n none < 1 := by
  apply tsub_pos_iff_lt.mp
  rw [irreducibleStep_accept F hn]
  have hpos : 0 < (monicIrredOfDeg F n).card :=
    (mul_card_monicIrredOfDeg_eq_sum_moebius F hn).2
  rw [← div_eq_mul_inv]
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- The corrected unbounded loop returns a uniform monic irreducible of the requested degree. -/
theorem rejectionSample_irreducibleStep (hn : 0 < n) :
    rejectionSample (irreducibleStep F n) (irreducibleStep_none_lt_one F hn) =
      uniformOfFinset (monicIrredOfDeg F n) (Finset.card_pos.mp
        (mul_card_monicIrredOfDeg_eq_sum_moebius F hn).2) := by
  ext f
  rw [rejectionSample_apply, irreducibleStep_some F hn, irreducibleStep_accept F hn,
    uniformOfFinset_apply]
  split_ifs
  · have hq : (Fintype.card (Fin n → F) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simpa only [one_mul, one_div] using ENNReal.mul_div_mul_right 1
      ((monicIrredOfDeg F n).card : ℝ≥0∞) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr hq)
  · exact ENNReal.zero_div

/-- The expected number of proposals in the rejection loop is at most `2n`. -/
theorem irreducibleStep_expected_trials_le (hn : 0 < n) :
    (∑' s : ℕ × Option F[X],
      (rejectionTrialLoop (irreducibleStep F n) s).toReal * (s.1 : ℝ)) ≤ 2 * n := by
  rw [rejectionTrialLoop_tsum_trials _ (irreducibleStep_none_lt_one F hn),
    ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    irreducibleStep_accept F hn, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv,
    inv_div]
  have hpos : 0 < (monicIrredOfDeg F n).card :=
    (mul_card_monicIrredOfDeg_eq_sum_moebius F hn).2
  apply (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr
  rw [mul_assoc]
  exact_mod_cast (mul_card_monicIrredOfDeg_bounds F hn).2

-- The factor two is sharp. Exactly one of the four binary quadratics is accepted.
private example :
    (∑' s : ℕ × Option (ZMod 2)[X],
      (rejectionTrialLoop (irreducibleStep (ZMod 2) 2) s).toReal * (s.1 : ℝ)) = 4 := by
  have hcard : (monicIrredOfDeg (ZMod 2) 2).card = 1 := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp
      (mul_card_monicIrredOfDeg_eq_sum_moebius (ZMod 2) (n := 2) (by decide)).2
    refine Finset.card_eq_one.mpr ⟨g, Finset.eq_singleton_iff_unique_mem.mpr ⟨hg, ?_⟩⟩
    intro f hf
    obtain ⟨_, hd, hi⟩ := (mem_monicIrredOfDeg_iff _ _ _).mp hf
    obtain ⟨_, hd', hi'⟩ := (mem_monicIrredOfDeg_iff _ _ _).mp hg
    exact ((irreducible_quadratic_iff hd).mp hi).trans
      ((irreducible_quadratic_iff hd').mp hi').symm
  rw [rejectionTrialLoop_tsum_trials _ (irreducibleStep_none_lt_one _ (by decide)),
    ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    irreducibleStep_accept _ (by decide), Fintype.card_fun, Fintype.card_fin, ZMod.card, hcard]
  norm_num

end Cslib.Probability.PMF
