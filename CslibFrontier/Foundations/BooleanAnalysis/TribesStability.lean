/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.BooleanAnalysis.NoiseAffine
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noise stability and noise sensitivity of the Tribes function

This file computes the exact noise stability `Stab_ρ[Tribes_{w,s}]` and noise sensitivity
`NS_δ[Tribes_{w,s}]` of the Tribes function `Tribes_{w,s}` [O'Donnell, Exercise 2.38][ODonnell2014].

Because the `s` tribes occupy disjoint blocks of `w` coordinates, both the noise operator `T_ρ` and
the noise stability `Stab_ρ` factor multiplicatively over products of functions of the separate
tribes (`BitString.noiseOp_prod_tribe`, `BitString.noiseStability_prod_tribe`). Writing
`signVal (tribes w s x) = 2 ∏ⱼ (1 - 1_{allTrue}(xⱼ)) - 1` and evaluating the stability of a single
all-`true` indicator via its Fourier expansion gives
`Stab_ρ[Tribes_{w,s}] = 4 (1 - 2 · 2^(-w) + ((1 + ρ) / 4)^w)^s - 4 (1 - 2^(-w))^s + 1`
(`BitString.noiseStability_signVal_tribes`) for all `w, s : ℕ` and all real `ρ`, and
`NS_δ[Tribes_{w,s}] = 2 (1 - 2^(-w))^s - 2 (1 - 2 · 2^(-w) + ((1 - δ) / 2)^w)^s`
(`BitString.noiseSensitivity_tribes`) for all real `δ`.

## Main results

* `Cslib.BitString.noiseOp_prod_tribe`: `T_ρ` factors across products of functions of the `s`
  tribes.
* `Cslib.BitString.noiseStability_prod_tribe`: `Stab_ρ` factors across products of functions of
  the `s` tribes.
* `Cslib.BitString.noiseStability_signVal_tribes`: exact closed form for `Stab_ρ[Tribes_{w,s}]`
  [O'Donnell, Exercise 2.38][ODonnell2014].
* `Cslib.BitString.noiseSensitivity_tribes`: exact closed form for `NS_δ[Tribes_{w,s}]`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- The noise operator `T_ρ` factors across products of functions of the `s` disjoint tribes. -/
theorem noiseOp_prod_tribe {w s : ℕ} (ρ : ℝ) (g : Fin s → (Fin w → Bool) → ℝ) :
    noiseOp ρ (fun x => ∏ j, g j (fun i => x (finProdFinEquiv (j, i)))) =
      fun x => ∏ j, noiseOp ρ (g j) (fun i => x (finProdFinEquiv (j, i))) := by
  apply fourierCoeff_injective
  funext T
  rw [fourierCoeff_noiseOp, fourierCoeff_prod_tribe, fourierCoeff_prod_tribe]
  simp_rw [fourierCoeff_noiseOp]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_card_tribePart]

/-- Noise stability `Stab_ρ` factors across products of functions of the `s` disjoint tribes. -/
theorem noiseStability_prod_tribe {w s : ℕ} (ρ : ℝ) (g : Fin s → (Fin w → Bool) → ℝ) :
    noiseStability ρ (fun x => ∏ j, g j (fun i => x (finProdFinEquiv (j, i)))) =
      ∏ j, noiseStability ρ (g j) := by
  simp_rw [noiseStability, noiseOp_prod_tribe, ← prod_mul_distrib]
  exact expect_prod_tribe fun j z => g j z * noiseOp ρ (g j) z

private theorem noiseStability_allTrue (w : ℕ) (ρ : ℝ) :
    noiseStability ρ (fun z : Fin w → Bool => if z = fun _ => true then (1 : ℝ) else 0) =
      ((1 + ρ) / 4) ^ w := by
  rw [noiseStability_eq_sum]
  have hcoeff (U : Finset (Fin w)) :
      fourierCoeff (fun z : Fin w → Bool => if z = fun _ => true then (1 : ℝ) else 0) U ^ 2 =
        (4⁻¹ : ℝ) ^ w := by
    rw [fourierCoeff_ite_eq, div_pow, sq (chi ℝ U _), chi_mul_self, Fintype.card_fin, one_div,
      ← pow_mul, mul_comm w 2, pow_mul, ← inv_pow]
    norm_num
  simp_rw [hcoeff, ← sum_mul]
  have hsum : ∑ U : Finset (Fin w), ρ ^ #U = (1 + ρ) ^ w := by
    have h := Finset.prod_one_add (s := (univ : Finset (Fin w))) (f := fun _ => ρ)
    simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ] at h
    exact h.symm
  rw [hsum, ← mul_pow, div_eq_mul_inv]

private theorem noiseStability_one_sub_allTrue (w : ℕ) (ρ : ℝ) :
    noiseStability ρ (fun z : Fin w → Bool => 1 - if z = fun _ => true then (1 : ℝ) else 0) =
      1 - 2 * 2⁻¹ ^ w + ((1 + ρ) / 4) ^ w := by
  let a : (Fin w → Bool) → ℝ := fun z => if z = fun _ => true then 1 else 0
  have ha_exp : 𝔼 z : Fin w → Bool, a z = 2⁻¹ ^ w := by
    rw [← fourierCoeff_empty, fourierCoeff_ite_eq, chi_empty, Fintype.card_fin, one_div, inv_pow]
  have hsub : (fun z : Fin w → Bool => 1 - if z = fun _ => true then (1 : ℝ) else 0) =
      fun z => 1 + (-1 : ℝ) * a z := by
    funext z
    change 1 - a z = 1 + (-1 : ℝ) * a z
    ring
  rw [hsub, noiseStability_affine, ha_exp,
    show noiseStability ρ a = ((1 + ρ) / 4) ^ w from noiseStability_allTrue w ρ]
  ring

/-- **Noise stability of `Tribes_{w,s}`** [O'Donnell, Exercise 2.38][ODonnell2014]:
for all `w, s : ℕ` and every real `ρ`,
`Stab_ρ[Tribes_{w,s}] = 4 (1 - 2 · 2^(-w) + ((1 + ρ) / 4)^w)^s - 4 (1 - 2^(-w))^s + 1`. -/
theorem noiseStability_signVal_tribes (w s : ℕ) (ρ : ℝ) :
    noiseStability ρ (fun x => signVal (tribes w s x)) =
      4 * (1 - 2 * 2⁻¹ ^ w + ((1 + ρ) / 4) ^ w) ^ s - 4 * (1 - 2⁻¹ ^ w) ^ s + 1 := by
  let g : (Fin w → Bool) → ℝ := fun z => 1 - if z = fun _ => true then 1 else 0
  let H : BitString (s * w) → ℝ := fun x => ∏ j, g (fun i => x (finProdFinEquiv (j, i)))
  have hbit (x : BitString (s * w)) : bitVal ℝ (tribes w s x) = 1 - H x := by
    simpa only [H, g, tribes, mem_univ, true_and, forall_const, bitVal, decide_eq_true_eq,
      funext_iff] using
      bitVal_decide_exists_mem (R := ℝ) univ fun j : Fin s =>
        ∀ i : Fin w, x (finProdFinEquiv (j, i)) = true
  have hH_exp : 𝔼 x, H x = (1 - 2⁻¹ ^ w) ^ s := by
    have htri := expect_bitVal_tribes w s
    simp_rw [hbit, expect_sub_distrib, Fintype.expect_const] at htri
    linarith
  have hH_stab : noiseStability ρ H = (1 - 2 * 2⁻¹ ^ w + ((1 + ρ) / 4) ^ w) ^ s := by
    rw [noiseStability_prod_tribe (g := fun _ => g), prod_const, card_univ, Fintype.card_fin]
    exact congrArg (· ^ s) (noiseStability_one_sub_allTrue w ρ)
  have hfun : (fun x : BitString (s * w) => signVal (tribes w s x)) =
      fun x => (-1 : ℝ) + 2 * H x := by
    funext x
    rw [signVal_eq_one_sub_two_mul_bitVal, hbit]
    ring
  rw [hfun, noiseStability_affine, hH_exp, hH_stab]
  ring

/-- **Noise sensitivity of `Tribes_{w,s}`**: for all `w, s : ℕ` and every real `δ`,
`NS_δ[Tribes_{w,s}] = 2 (1 - 2^(-w))^s - 2 (1 - 2 · 2^(-w) + ((1 - δ) / 2)^w)^s`. -/
theorem noiseSensitivity_tribes (w s : ℕ) (δ : ℝ) :
    noiseSensitivity δ (tribes w s) =
      2 * (1 - 2⁻¹ ^ w) ^ s - 2 * (1 - 2 * 2⁻¹ ^ w + ((1 - δ) / 2) ^ w) ^ s := by
  rw [noiseSensitivity_eq_noiseStability, noiseStability_signVal_tribes,
    show (1 + (1 - 2 * δ)) / 4 = (1 - δ) / 2 by ring]
  ring

end Cslib.BitString
