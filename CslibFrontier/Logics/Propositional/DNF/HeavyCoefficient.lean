/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Logics.Propositional.DNF.Width

/-!
# A heavy low-degree coefficient of a small DNF

Apply the one-sided approximation of Proposition 4.9. If any term remains,
fix its variables to satisfy it. Otherwise the target is close to false.

## Main results

* `Cslib.Logic.PL.DNF.exists_heavy_fourierCoeff` gives the coefficient in Exercise 4.4(a).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.6, pp. 107–108.
-/

public section

namespace Cslib.Logic.PL

open BitString Finset

/-- **Exercise 4.4(a)** [O'Donnell][ODonnell2014]. A DNF with at most `s`
terms has a Fourier coefficient of magnitude at least `1/(4s)` on at most
`log₂ s + 2` coordinates. -/
theorem DNF.exists_heavy_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (φ : DNF ι) (hs : 1 ≤ s) (hlen : φ.length ≤ s) :
    ∃ S : Finset ι, 2 ^ #S ≤ 4 * s ∧
      1 / (4 * (s : ℝ)) ≤ |fourierCoeff (fun x => signVal (φ.eval x)) S| := by
  obtain ⟨ψ, hsize, ht, himp, hd⟩ := exists_dnf_hammingDist_div_le φ (by norm_num : (0 : ℝ) < 1 / 4)
  by_cases h : ψ = []
  · have hc : (fun x => ψ.eval x) = parityOn ∅ := by subst ψ; funext; simp
    rw [hc] at hd
    refine ⟨∅, by simp; omega, ?_⟩
    rw [fourierCoeff_signVal, mul_div_assoc]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    exact le_trans ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s)).mpr
      (by linarith : 1 ≤ 1 / 2 * (4 * (s : ℝ)))) (le_trans (by linarith) (le_abs_self _))
  obtain ⟨t, hmem⟩ := List.exists_mem_of_ne_nil ψ h
  obtain ⟨_, hcon, hw⟩ := ht t hmem
  obtain ⟨x, hx⟩ := Term.consistent_iff_exists_eval.mp hcon
  let J := (t.map Prod.fst).toFinset
  have he (z : ι → Bool) : φ.eval (J.piecewise x z) = true := by
    apply himp
    refine (DNF.eval_eq_true_iff _ _).mpr ⟨t, hmem, (Term.eval_eq_true_iff _ _).mpr ?_⟩
    intro l hl
    rw [piecewise_eq_of_mem _ _ _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))]
    exact (Term.eval_eq_true_iff x t).mp hx l hl
  have hx' := himp x ((DNF.eval_eq_true_iff x ψ).mpr ⟨t, hmem, hx⟩)
  obtain ⟨S, hS, hmass⟩ := exists_le_abs_fourierCoeff_of_piecewise
    (fun z => signVal (φ.eval z)) J x (fun z => by rw [he, hx'])
  have hlen' : 0 < φ.length := (List.length_pos_of_mem hmem).trans_le hsize
  have hJ : #J ≤ t.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
  have hpow : (2 : ℝ) ^ #J ≤ 4 * s := by
    have hp := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < φ.length / (1 / 4))).mp hw
    rw [Real.rpow_natCast] at hp
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJ).trans
      (by linarith [show (φ.length : ℝ) ≤ s by exact_mod_cast hlen])
  refine ⟨S, (Nat.pow_le_pow_right (by decide) (card_le_card hS)).trans
    (by exact_mod_cast hpow), ?_⟩
  rw [abs_signVal] at hmass
  exact (one_div_le_one_div_of_le (by positivity) hpow).trans hmass

end Cslib.Logic.PL
