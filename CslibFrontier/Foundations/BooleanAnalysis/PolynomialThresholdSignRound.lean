/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
import Mathlib.Tactic.Linarith

/-!
# `signRound` characterizations of polynomial threshold functions

This module connects `Cslib.BitString.IsPTF` (strict nowhere-vanishing sign representation
`0 < signVal (f x) * p x`) with `Cslib.BitString.signRound`, both in the nowhere-vanishing form
(`isPTF_iff_exists_signRound`) and in the zeros-allowed form (`isPTF_iff_exists_signRound_weak`,
where adding a small positive constant removes zeros without altering signs or degree)
[O'Donnell, Section 5.1][ODonnell2014].

## Main results

* `Cslib.BitString.pos_signVal_mul_iff_signRound`: pointwise equivalence between
  `0 < signVal (f x) * p x` and `p x ≠ 0 ∧ signRound p x = f x`.
* `Cslib.BitString.isPTF_iff_exists_signRound`: nowhere-vanishing `signRound` bridge for `IsPTF`.
* `Cslib.BitString.isPTF_iff_exists_signRound_weak`: zeros-allowed `signRound` bridge for `IsPTF`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.1, p. 114.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*}

/-- Pointwise equivalence between strict sign agreement `0 < signVal (f x) * p x` and
nonvanishing `signRound` agreement (`p x ≠ 0 ∧ signRound p x = f x`). -/
theorem pos_signVal_mul_iff_signRound (f : (ι → Bool) → Bool) (p : (ι → Bool) → ℝ)
    (x : ι → Bool) : 0 < signVal (f x) * p x ↔ p x ≠ 0 ∧ signRound p x = f x := by
  cases hf : f x <;> simp only [signVal_false, signVal_true, one_mul, neg_one_mul, signRound_apply,
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  · exact ⟨fun h => ⟨h.ne', h.le⟩, fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne.symm⟩
  · exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, hlt⟩ => by linarith⟩

variable [Fintype ι] [DecidableEq ι]

/-- Exact bridge between `IsPTF d f` and nowhere-vanishing `signRound` representations. -/
theorem isPTF_iff_exists_signRound {d : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF d f ↔ ∃ p : (ι → Bool) → ℝ,
      (∀ S : Finset ι, d < #S → fourierCoeff p S = 0) ∧
      (∀ x, p x ≠ 0) ∧ ∀ x, signRound p x = f x := by
  simp only [isPTF_iff, pos_signVal_mul_iff_signRound, forall_and]

/-- **O'Donnell zeros-allowed equivalence**: for degree bounds `d`, allowing `p` to vanish
(`signRound p x = false` when `p x = 0`) defines the exact same class as `IsPTF d f`, since adding
a small positive constant removes all zeros without altering signs or degree
[O'Donnell, Section 5.1][ODonnell2014]. -/
theorem isPTF_iff_exists_signRound_weak {d : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF d f ↔ ∃ p : (ι → Bool) → ℝ,
      (∀ S : Finset ι, d < #S → fourierCoeff p S = 0) ∧ ∀ x, signRound p x = f x := by
  constructor
  · intro hf
    obtain ⟨p, hpdeg, _, hpround⟩ := isPTF_iff_exists_signRound.1 hf
    exact ⟨p, hpdeg, hpround⟩
  · rintro ⟨p, hpdeg, hpround⟩
    let Sneg : Finset (ι → Bool) := univ.filter fun x => p x < 0
    have hshift (δ : ℝ) (hδpos : 0 < δ) (hδlt : ∀ x ∈ Sneg, δ < -p x) : IsPTF d f := by
      refine isPTF_iff.2 ⟨fun x => p x + δ, fun S hS => by
        rw [fourierCoeff_add, hpdeg S hS, fourierCoeff_const, zero_add,
          ite_eq_right (card_pos.1 (Nat.zero_lt_of_lt hS)).ne_empty], fun x => ?_⟩
      have hr := signRound_apply p x ▸ hpround x
      cases hf : f x
      · rw [hf, decide_eq_false_iff_not, not_lt] at hr
        rw [signVal_false, one_mul]
        linarith
      · rw [hf, decide_eq_true_eq] at hr
        have := hδlt x (mem_filter.2 ⟨mem_univ x, hr⟩)
        rw [signVal_true, neg_one_mul]
        linarith
    rcases Sneg.eq_empty_or_nonempty with hempty | hne
    · exact hshift 1 one_pos fun x hx => absurd (hempty ▸ hx) (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := Sneg.exists_min_image (fun x => -p x) hne
      have hx₀lt : p x₀ < 0 := (mem_filter.1 hx₀).2
      exact hshift ((-p x₀) / 2) (by linarith) fun x hx => by linarith [hmin x hx]

end Cslib.BitString
