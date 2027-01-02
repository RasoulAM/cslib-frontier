/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Reduction Steps for Salted Dual-DH Signcryption

This module proves asymptotic `Negligible` reduction steps for salted dual-DH signcryption in
`AI-ROM`, together with internal `T = 1` concrete and asymptotic non-vacuity checks for the
`INT-CTXT` reduction step via an explicit 1-RO-query adversary with strictly positive prime-order
CDH success probability `(q - 1) / q ^ 2`.

## Main results

* `Cslib.Crypto.AIROM.negligible_airom_signcrypt_intCtxt_of_cdh_le`: asymptotic `AI-ROM`
  outsider `INT-CTXT` reduction step.
* `Cslib.Crypto.AIROM.negligible_airom_signcrypt_indCca_of_cdh_le`: asymptotic `AI-ROM`
  outsider `IND-CCA` reduction step.
* `Cslib.Crypto.AIROM.negligible_airom_signcrypt_insiderLR_of_cdh_le`: asymptotic `AI-ROM`
  insider-sender left-vs-right `IND-CPA` reduction step.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Shared Polynomial-Factor Asymptotic Lifting Helper -/

private theorem div_two_pow_le_of_le {a lam len : ℕ} (h : lam ≤ len) :
    (a : ℝ) / (2 ^ len : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ lam :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right two_pos h)

private theorem airom_presample_scale_le {A S lam B : ℕ} {d : ℝ} (hS : 1 ≤ S) (hd : 0 ≤ d) :
    ((A * (S + lam + 1) * B : ℕ) : ℝ) / d ≤ ((A * (lam + 2) * B : ℕ) : ℝ) * ((S : ℝ) / d) := by
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hd
  push_cast
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  nlinarith [show (S : ℝ) + (lam : ℝ) + 1 ≤ ((lam : ℝ) + 2) * (S : ℝ) by nlinarith,
    show (0 : ℝ) ≤ (A : ℝ) * (B : ℝ) by positivity]

private theorem airom_exp_log2_le_two (S lam Q : ℕ) :
    Real.exp (Real.log 2 * ((S : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) /
      (((S + lam + 1) * (Q + 1) : ℕ) : ℝ)) ≤ 2 := by
  have hP1 : (0 : ℝ) < (((S + lam + 1) * (Q + 1) : ℕ) : ℝ) := by positivity
  refine (Real.exp_le_exp.mpr ((div_le_iff₀ hP1).mpr ?_)).trans_eq (Real.exp_log two_pos)
  push_cast
  have hnum : ((S : ℝ) + ((lam : ℝ) + 1)) * (Q : ℝ) ≤
      ((S : ℝ) + (lam : ℝ) + 1) * ((Q : ℝ) + 1) := by
    nlinarith [show (0 : ℝ) ≤ (S : ℝ) + (lam : ℝ) + 1 by positivity]
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-! ### Asymptotic `AI-ROM` Reduction Steps -/

section AsymptoticReductions

variable {Salt G State : ℕ → Type} {q len S qOps T : ℕ → ℕ}
  [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
  [∀ lam, AddCommGroup (G lam)] [∀ lam, Fintype (G lam)] [∀ lam, DecidableEq (G lam)]
  [∀ lam, NeZero (q lam)] [∀ lam, Module (ZMod (q lam)) (G lam)]

/-- Reduction step (not a standalone computational security theorem): lifts a negligible `BF-ROM`
single-guess CDH bound to asymptotic `AI-ROM` outsider `INT-CTXT` security. -/
public theorem negligible_airom_signcrypt_intCtxt_of_cdh_le
    (g : ∀ lam, G lam) (hgen : ∀ lam, Function.Injective (fun x : ZMod (q lam) => x • g lam))
    (hqOps : PolynomiallyBounded qOps) (hT : PolynomiallyBounded T)
    (hSR : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ lam, SigncryptAdversary (Salt lam) (G lam) (State lam) (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hCdh : ∀ᶠ lam in Filter.atTop,
      ∀ (O : BitFixingOracle (SigncryptDomain (Salt lam) (G lam) (len lam)) (BitString (len lam))
          ((S lam + lam + 1) * (qOps lam * (T lam + 2) + 1)))
        (σ : BitString (S lam)),
        Game.succProbability (bfromGame O
          (signcryptIntCtxtCdhExperiment (q lam) (g lam) (qOps lam) (T lam))
          ((A lam).online σ)) ≤ ε lam) :
    Negligible fun lam =>
      Game.succProbability (signcryptIntCtxtGame (q lam) (g lam) (qOps lam) (A lam)) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 2) * (qOps lam * (T lam + 2) + 1))
  let polyC : ℕ → ℕ := fun lam => 2 * (qOps lam * T lam)
  let polyQ : ℕ → ℕ := fun lam => 2 * qOps lam
  have h1 : Negligible fun lam =>
      (poly lam : ℝ≥0) * ((S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2)) :=
    hSR.polynomiallyBounded_mul (by fun_prop)
  have h2 : Negligible fun lam => (polyC lam : ℝ≥0) * ε lam :=
    hε.polynomiallyBounded_mul (by fun_prop)
  have h3 : Negligible fun lam => (polyQ lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := by
    simpa [div_eq_mul_inv] using
      (by negligible : Negligible fun lam => ((2 : ℝ≥0) ^ lam)⁻¹).polynomiallyBounded_mul
        (by fun_prop : PolynomiallyBounded polyQ)
  refine negligible_of_eventually_le (Negligible.add (Negligible.add (Negligible.add h1 h2) h3)
    (by negligible : Negligible fun lam => ((2 : ℝ≥0) ^ (lam + 1))⁻¹)) ?_
  filter_upwards [hLen, hA, hCdh] with lam hLenn hAn hCdhn
  refine NNReal.coe_le_coe.mp ?_
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  by_cases hS : S lam = 0
  · have hzero {s : ℕ} (hs : s = 0)
        (An : SigncryptAdversary (Salt lam) (G lam) (State lam) (len lam) s)
        (hAn' : An.IsQueryBounded (T lam))
        (hCn : ∀ (O : BitFixingOracle _ _ ((s + lam + 1) * (qOps lam * (T lam + 2) + 1)))
          (σ : BitString s), Game.succProbability (bfromGame O
            (signcryptIntCtxtCdhExperiment (q lam) (g lam) (qOps lam) (T lam)) (An.online σ)) ≤
            ε lam) :
        (Game.succProbability (signcryptIntCtxtGame (q lam) (g lam) (qOps lam) An) : ℝ) ≤
          ((qOps lam * T lam : ℕ) : ℝ) * (ε lam : ℝ) + (qOps lam : ℝ) / (2 : ℝ) ^ lam := by
      subst hs
      have hc := NNReal.coe_le_coe.mpr (hCn ⟨∅, Nat.zero_le _, fun _ _ => false⟩ fun _ => false)
      rw [← airomGame_zero_advice_eq_bfromGame] at hc
      linarith [rom_signcrypt_intCtxt_le_cdh (q := q lam) (g := g lam) (qOps := qOps lam) An hAn',
        div_two_pow_le_of_le (a := qOps lam) hLenn,
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (qOps lam * T lam))]
    have hz := hzero hS (A lam) hAn hCdhn
    simp only [polyC, polyQ, hS, Nat.cast_zero, zero_div, mul_zero, zero_add, Nat.cast_mul,
      Nat.cast_ofNat, mul_div_assoc, mul_assoc] at hz ⊢
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (lam + 1))⁻¹ by positivity,
      show (0 : ℝ) ≤ (qOps lam : ℝ) * ((T lam : ℝ) * (ε lam : ℝ)) by positivity,
      show (0 : ℝ) ≤ (qOps lam : ℝ) / (2 : ℝ) ^ lam by positivity]
  · set P : ℕ := (S lam + lam + 1) * (qOps lam * (T lam + 2) + 1)
    have hb := airom_signcrypt_intCtxt_le_of_cdh_le (qOps := qOps lam) (P := P)
      (slack := ((lam + 1 : ℕ) : ℝ)) (ε := (ε lam : ℝ)) (hgen lam) (A lam) hAn
      (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by positivity) fun O σ =>
        NNReal.coe_le_coe.mpr (hCdhn O σ)
    have hexp : Real.exp (Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
        ((qOps lam * (T lam + 2) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := airom_exp_log2_le_two ..
    have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) ≤
        (((lam + 2) * (qOps lam * (T lam + 2) + 1) : ℕ) : ℝ) *
          ((S lam : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2)) := by
      simpa only [P, one_mul] using airom_presample_scale_le (A := 1) (S := S lam) (lam := lam)
        (B := qOps lam * (T lam + 2) + 1) (Nat.one_le_iff_ne_zero.mpr hS) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    simp only [poly, polyC, polyQ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      mul_div_assoc, mul_assoc] at hb ht1 hexp ⊢
    nlinarith [div_two_pow_le_of_le (a := qOps lam) hLenn,
      show (0 : ℝ) ≤ (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (q lam : ℝ) ^ 2) +
        (qOps lam : ℝ) * ((T lam : ℝ) * (ε lam : ℝ)) + (qOps lam : ℝ) / (2 ^ len lam : ℝ) by
        positivity]

/-- Reduction step (not a standalone computational security theorem): lifts a negligible `BF-ROM`
single-guess CDH bound family to asymptotic `AI-ROM` outsider `IND-CCA` security. -/
public theorem negligible_airom_signcrypt_indCca_of_cdh_le
    (g : ∀ lam, G lam) (hgen : ∀ lam, Function.Injective (fun x : ZMod (q lam) => x • g lam))
    (hqOps : PolynomiallyBounded qOps) (hT : PolynomiallyBounded T)
    (hSR : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    (hqInv : Negligible fun lam => ((q lam : ℝ≥0))⁻¹)
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ lam, SigncryptAdversary (Salt lam) (G lam) (State lam) (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hCdh : ∀ d : ℕ, ∀ᶠ lam in Filter.atTop,
      ∀ (O : BitFixingOracle (SigncryptDomain (Salt lam) (G lam) (len lam)) (BitString (len lam))
          ((lam + 1) ^ (d + 1) * (S lam + lam + 1) * ((qOps lam + 1) * (T lam + 2))))
        (σ : BitString (S lam)),
        Game.succProbability (bfromGame O
          (signcryptCcaCdhExperiment (q lam) (g lam) (qOps lam) (T lam))
          ((A lam).online σ)) ≤ ε d lam) :
    Negligible fun lam =>
      Game.advantage (signcryptCcaRealGame (q lam) (g lam) (qOps lam) (A lam))
        (signcryptCcaIdealGame (q lam) (g lam) (qOps lam) (A lam)) := by
  let Q : ℕ → ℕ := fun lam => (qOps lam + 1) * (T lam + 2)
  let rest : ℕ → ℝ≥0 := fun lam =>
    (qOps lam : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((qOps lam).choose 2 : ℝ≥0) / (q lam : ℝ≥0)
  have hrest : Negligible rest := by
    have hch : PolynomiallyBounded fun lam => (qOps lam).choose 2 :=
      (by fun_prop : PolynomiallyBounded fun lam => qOps lam * qOps lam).mono <|
        Filter.Eventually.of_forall fun lam => by
          dsimp only
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h1 : Negligible fun lam => (qOps lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := by
      simpa [div_eq_mul_inv] using
        (by negligible : Negligible fun lam => ((2 : ℝ≥0) ^ lam)⁻¹).polynomiallyBounded_mul hqOps
    exact h1.add (by simpa [div_eq_mul_inv] using hqInv.polynomiallyBounded_mul hch)
  refine negligible_of_airom_poly (T_exp := Q) (c := 1) (by fun_prop)
    (fun lam => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hSR
    (fun d => ((hε d).polynomiallyBounded_mul (p := fun lam => (qOps lam + 1) * T lam)
      (by fun_prop)).add hrest)
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hLen, hA, hCdh d] with lam hLenn hAn hCdhn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SigncryptAdversary (Salt lam) (G lam) (State lam) (len lam) s)
        (hAn' : An.IsQueryBounded (T lam))
        (hCn : ∀ (O : BitFixingOracle (SigncryptDomain (Salt lam) (G lam) (len lam))
            (BitString (len lam))
            ((lam + 1) ^ (d + 1) * (s + lam + 1) * ((qOps lam + 1) * (T lam + 2))))
            (σ : BitString s),
          Game.succProbability (bfromGame O
            (signcryptCcaCdhExperiment (q lam) (g lam) (qOps lam) (T lam)) (An.online σ)) ≤
            ε d lam) :
        (Game.advantage (signcryptCcaRealGame (q lam) (g lam) (qOps lam) An)
          (signcryptCcaIdealGame (q lam) (g lam) (qOps lam) An) : ℝ) ≤
          (1 : ℝ≥0) * (((((qOps lam + 1) * T lam : ℕ) : ℝ≥0) * ε d lam + rest lam : ℝ≥0) : ℝ) := by
      subst hs
      have hrom := rom_signcrypt_indCca_le_cdh (qOps := qOps lam) (hgen lam) An hAn'
      have hc := NNReal.coe_le_coe.mpr (hCn ⟨∅, Nat.zero_le _, fun _ _ => false⟩ fun _ => false)
      rw [← airomGame_zero_advice_eq_bfromGame] at hc
      have hdiv := div_two_pow_le_of_le (a := qOps lam) hLenn
      have hcdh' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg ((qOps lam + 1) * T lam))
      simp only [rest, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      linarith
    exact hstep hS0 (A lam) hAn hCdhn
  · filter_upwards [hLen, hA, hCdh d] with lam hLenn hAn hCdhn _
    have hP : 1 ≤ (lam + 1) ^ (d + 1) * (S lam + lam + 1) * Q lam :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _))
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have hb := airom_signcrypt_indCca_le_of_cdh_le (qOps := qOps lam)
      (P := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * Q lam)
      (slack := ((lam + 1 : ℕ) : ℝ)) (ε := (ε d lam : ℝ))
      (hgen lam) (A lam) hAn hP (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hCdhn O σ)
    have hdiv := div_two_pow_le_of_le (a := qOps lam) hLenn
    simp only [rest, Q, Pi.add_apply, NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] at hb ⊢
    linarith

/-- Reduction step (not a standalone computational security theorem): lifts a negligible `BF-ROM`
single-guess ephemeral-CDH bound family to asymptotic `AI-ROM` insider-sender left-vs-right
`IND-CPA` security. -/
public theorem negligible_airom_signcrypt_insiderLR_of_cdh_le
    (g : ∀ lam, G lam) (hgen : ∀ lam, Function.Injective (fun x : ZMod (q lam) => x • g lam))
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ lam, SigncryptInsiderAdversary (Salt lam) (G lam) (State lam)
      (BitString (len lam) × BitString (len lam)) (q lam) (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam))
    (hCdh : ∀ d : ℕ, ∀ᶠ lam in Filter.atTop,
      ∀ (O : BitFixingOracle (SigncryptDomain (Salt lam) (G lam) (len lam)) (BitString (len lam))
          ((lam + 1) ^ (d + 1) * (S lam + lam + 1) * (2 * T lam + 2)))
        (σ : BitString (S lam)),
        Game.succProbability (bfromGame O
          (signcryptInsiderCdhExperiment (q lam) (g lam) (T lam)) ((A lam).online σ)) ≤ ε d lam) :
    Negligible fun lam =>
      Game.advantage (signcryptInsiderLRGame (q lam) (g lam) false (A lam))
        (signcryptInsiderLRGame (q lam) (g lam) true (A lam)) := by
  let Q : ℕ → ℕ := fun lam => 2 * T lam + 2
  refine negligible_of_airom_poly (T_exp := Q) (c := 2) (by fun_prop)
    (fun lam => Nat.succ_pos (2 * T lam + 1)) hSR
    (fun d => (hε d).polynomiallyBounded_mul (p := fun lam => 2 * T lam) (by fun_prop))
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCdh d] with lam hAn hCdhn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SigncryptInsiderAdversary (Salt lam) (G lam) (State lam)
          (BitString (len lam) × BitString (len lam)) (q lam) (len lam) s)
        (hAn' : An.IsQueryBounded (T lam))
        (hCn : ∀ (O : BitFixingOracle (SigncryptDomain (Salt lam) (G lam) (len lam))
            (BitString (len lam))
            ((lam + 1) ^ (d + 1) * (s + lam + 1) * (2 * T lam + 2))) (σ : BitString s),
          Game.succProbability (bfromGame O
            (signcryptInsiderCdhExperiment (q lam) (g lam) (T lam)) (An.online σ)) ≤ ε d lam) :
        (Game.advantage (signcryptInsiderLRGame (q lam) (g lam) false An)
          (signcryptInsiderLRGame (q lam) (g lam) true An) : ℝ) ≤
          (2 : ℝ≥0) * ((((2 * T lam : ℕ) : ℝ≥0) * ε d lam : ℝ≥0) : ℝ) := by
      subst hs
      let v₀ : SigncryptDomain (Salt lam) (G lam) (len lam) → BitString (len lam) :=
        fun _ _ => false
      have hrom := rom_signcrypt_insiderLR_le_cdh (q := q lam) (g := g lam) An hAn'
      have hc := NNReal.coe_le_coe.mpr (hCn ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
      rw [← airomGame_zero_advice_eq_bfromGame] at hc
      have hmul : 2 * (((2 * T lam : ℕ) : ℝ) * (Game.succProbability (airomGame
          (signcryptInsiderCdhExperiment (q lam) (g lam) (T lam)) An) : ℝ)) ≤
          2 * (((2 * T lam : ℕ) : ℝ) * (ε d lam : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) zero_le_two
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
      exact hrom.trans hmul
    exact hstep hS0 (A lam) hAn hCdhn
  · filter_upwards [hA, hCdh d] with lam hAn hCdhn _
    have hP : 1 ≤ (lam + 1) ^ (d + 1) * (S lam + lam + 1) * Q lam :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _))
        (Nat.succ_pos (2 * T lam + 1))
    have hb := airom_signcrypt_insiderLR_le_of_cdh_le
      (P := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * Q lam)
      (slack := ((lam + 1 : ℕ) : ℝ)) (ε := (ε d lam : ℝ))
      (hgen lam) (A lam) hAn hP (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hCdhn O σ)
    simp only [Q, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_pow] at hb ⊢
    exact hb

end AsymptoticReductions

/-! ### Genuine `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

section OneQueryWitnesses

private noncomputable def oneQuerySigncryptOnline {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) : SigncryptOnline Salt G Unit n :=
  fun ch =>
    ProbOracleComp.query ⟨ch.salt, ch.senderPK, ch.receiverPK, 0, (1 : ZMod q) • g, 0, .pad⟩ >>=
      fun _ => pure (.inr false)

private noncomputable def oneQuerySigncryptAdversary {Salt G : Type} {q n S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) : SigncryptAdversary Salt G Unit n S where
  preprocess _ := fun _ => false
  online _ := oneQuerySigncryptOnline (q := q) g

private theorem isQueryBounded_oneQuerySigncryptAdversary {Salt G : Type} {q n S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) :
    (oneQuerySigncryptAdversary (Salt := Salt) (q := q) (n := n) (S := S) g).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem succProbability_oneQuery_intCtxtCdh_eq {Salt G : Type} {q n P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fact q.Prime]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G]
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g)) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment q g 1 1)
      (oneQuerySigncryptOnline (q := q) g)) : ℝ) = ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
  have htr (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (skS skR : ZMod q)
      (f : G × SigncryptOp n → BitString n) :
      ProbComp.eval (((simulateState (OracleComp.traceHandler ProbOracleComp.query
          (signcryptStatEmit a (skS • g) (skR • g)))
        (signcryptBlindIntCtxtProg (q := q) g a (skS • g) (skR • g) f
          (oneQuerySigncryptOnline (q := q) g) 1 [] none false)).run []).run
        fun x => pure (H x)) = PMF.pure (false, [(1 : ZMod q) • g]) := by
    rw [← ProbOracleComp.interpret_pure_eq_eval_run,
      ProbOracleComp.interpret_simulateState_traceHandler]
    have hq : (fun d => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (H x))
        (ProbOracleComp.query d)) = fun x => PMF.pure (H x) := by
      funext d
      simp [ProbOracleComp.query, OracleComp.sumHandler]
    rw [hq]
    simp only [signcryptBlindIntCtxtProg, oneQuerySigncryptOnline, runWith_bind, runWith_query,
      runWith_pure, OracleComp.traceHandler_apply, signcryptStatEmit, and_self, ↓reduceIte,
      PMF.monad_map_eq_map, PMF.map, Function.comp_def, PMF.pure_bind, List.append_nil]
  have hrun (H : SigncryptDomain Salt G n → BitString n) (skS skR : ZMod q) :
      ProbComp.eval ((signcryptIntCtxtCdhSolver q g 1 1 (oneQuerySigncryptOnline (q := q) g)
          (skS • g) (skR • g)).run fun x => pure (H x)) = PMF.pure ((1 : ZMod q) • g) := by
    simp only [signcryptIntCtxtCdhSolver, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, htr, PMF.pure_bind, pickUniformCandidate, Nat.mul_one,
      Nat.zero_lt_one, ↓reduceDIte, run_pure, ProbComp.eval_pure]
    have hfin1 (i : Fin 1) : ([(1 : ZMod q) • g]).getD i.val 0 = (1 : ZMod q) • g := by
      rw [Fin.eq_zero i]
      rfl
    simp only [hfin1, PMF.bind_const]
  have hgame : bfromGame O (signcryptIntCtxtCdhExperiment q g 1 1)
      (oneQuerySigncryptOnline (q := q) g) =
      (PMF.uniformOfFintype (ZMod q)).bind fun skS =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skR =>
          PMF.pure (decide ((skS * skR) • g = (1 : ZMod q) • g)) := by
    simp only [bfromGame, evalAgainstOracle, signcryptIntCtxtCdhExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hrun,
      PMF.pure_bind, eq_comm (a := (1 : ZMod q) • g), PMF.bind_const]
  rw [hgame, prob_mul_smul_eq_one_smul hgen]

/-- **Concrete `T = 1` Non-Vacuity Witness.** Instantiates `airom_signcrypt_intCtxt_le_of_cdh_le`
at `T = 1`, `G = ZMod 5`, `Salt = BitString 8`, `n = 8`, `S = 4`, `P = 100`, `slack = 4` with an
explicit 1-RO-query adversary whose single-guess CDH success probability is strictly positive
(`4 / 25 > 0`) and whose concrete RHS bound is `< 1`. -/
private example :
    let A := oneQuerySigncryptAdversary (Salt := BitString 8) (G := ZMod 5) (q := 5) (n := 8)
      (S := 4) (1 : ZMod 5)
    let rhs : ℝ :=
      Real.exp (Real.log 2 * ((4 : ℝ) + 4) * ((1 * (1 + 2) : ℕ) : ℝ) / (100 : ℝ)) *
          ((100 : ℝ) / ((Fintype.card (BitString 8) : ℝ) * (5 : ℝ) ^ 2) +
            ((1 * 1 : ℕ) : ℝ) * (4 / 25 : ℝ) + (1 : ℝ) / (2 ^ 8 : ℝ)) +
        (2 : ℝ) ^ (-(4 : ℝ))
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    A.IsQueryBounded 1 ∧
      (∀ (O : BitFixingOracle (SigncryptDomain (BitString 8) (ZMod 5) 8) (BitString 8) 100)
          (σ : BitString 4),
        (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment 5 (1 : ZMod 5) 1 1)
          (A.online σ)) : ℝ) = 4 / 25) ∧
      (Game.succProbability (signcryptIntCtxtGame 5 (1 : ZMod 5) 1 A) : ℝ) ≤ rhs ∧
      rhs < 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hgen : Function.Injective (fun x : ZMod 5 => x • (1 : ZMod 5)) := fun x y h => by
    simpa using h
  have hcdh : ∀ (O : BitFixingOracle (SigncryptDomain (BitString 8) (ZMod 5) 8) (BitString 8) 100)
      (σ : BitString 4),
      (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment 5 (1 : ZMod 5) 1 1)
        ((oneQuerySigncryptAdversary (Salt := BitString 8) (G := ZMod 5) (q := 5) (n := 8)
          (S := 4) (1 : ZMod 5)).online σ)) : ℝ) = 4 / 25 := fun O _ => by
    simpa [oneQuerySigncryptAdversary] using
      (by norm_num : ((5 - 1 : ℕ) : ℝ) / (5 : ℝ) ^ 2 = 4 / 25) ▸
        succProbability_oneQuery_intCtxtCdh_eq (Salt := BitString 8) (G := ZMod 5) O hgen
  have hbd := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using
      airom_signcrypt_intCtxt_le_of_cdh_le (q := 5) (qOps := 1) (T := 1) (P := 100)
        (slack := 4) (ε := 4 / 25) hgen _ (isQueryBounded_oneQuerySigncryptAdversary _) (by omega)
        (by norm_num) fun O σ => le_of_eq (hcdh O σ)
  have hrhs :
      Real.exp (Real.log 2 * ((4 : ℝ) + 4) * ((1 * (1 + 2) : ℕ) : ℝ) / (100 : ℝ)) *
          ((100 : ℝ) / ((Fintype.card (BitString 8) : ℝ) * (5 : ℝ) ^ 2) +
            ((1 * 1 : ℕ) : ℝ) * (4 / 25 : ℝ) + (1 : ℝ) / (2 ^ 8 : ℝ)) +
        (2 : ℝ) ^ (-(4 : ℝ)) < 1 := by
    have hexp :
        Real.exp (Real.log 2 * ((4 : ℝ) + 4) * ((1 * (1 + 2) : ℕ) : ℝ) / (100 : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr (by
        have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        push_cast
        linarith)).trans_eq (Real.exp_log two_pos)
    norm_num [BitString.card, Real.rpow_neg zero_le_two]
    nlinarith
  exact ⟨isQueryBounded_oneQuerySigncryptAdversary (1 : ZMod 5), hcdh, hbd, hrhs⟩

private noncomputable def signcryptPrimeGePow (lam : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (2 ^ lam))

private theorem signcryptPrimeGePow_prime (lam : ℕ) : (signcryptPrimeGePow lam).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ lam))).2

private theorem signcryptPrimeGePow_ge (lam : ℕ) : 2 ^ lam ≤ signcryptPrimeGePow lam :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ lam))).1

/-- **Asymptotic `T = 1` Non-Vacuity Witness.** Instantiates
`negligible_airom_signcrypt_intCtxt_of_cdh_le` over the prime-order family
`G(lam) = ZMod (signcryptPrimeGePow lam)` with `Salt(lam) = BitString lam`, `S(lam) = lam`,
`T(lam) = 1`, `qOps(lam) = 1`, and `oneQuerySigncryptAdversary`, whose CDH success probability is
strictly positive for every `lam` and asymptotically negligible. -/
private example :
    let q : ℕ → ℕ := signcryptPrimeGePow
    haveI : ∀ lam, NeZero (q lam) := fun lam => ⟨(signcryptPrimeGePow_prime lam).ne_zero⟩
    (∀ lam, 0 < ((q lam - 1 : ℕ) : ℝ) / (q lam : ℝ) ^ 2) ∧
      Negligible fun lam =>
        Game.succProbability (signcryptIntCtxtGame (q lam) (1 : ZMod (q lam)) 1
          (oneQuerySigncryptAdversary (Salt := BitString lam) (q := q lam) (n := lam) (S := lam)
            (1 : ZMod (q lam)))) := by
  intro q
  have : ∀ lam, Fact (q lam).Prime := fun lam => ⟨signcryptPrimeGePow_prime lam⟩
  have : ∀ lam, NeZero (q lam) := fun lam => ⟨(signcryptPrimeGePow_prime lam).ne_zero⟩
  refine ⟨fun lam => ?_, ?_⟩
  · have hp : 2 ≤ q lam := (signcryptPrimeGePow_prime lam).two_le
    exact div_pos (by exact_mod_cast (by omega : 0 < q lam - 1))
      (pow_pos (by exact_mod_cast (signcryptPrimeGePow_prime lam).pos) 2)
  · have hqInv : Negligible fun lam => ((q lam : ℝ≥0))⁻¹ := by
      have hle : ∀ᶠ (lam : ℕ) in Filter.atTop, ((((q lam : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) ≤
          ((2 : ℝ) ^ lam)⁻¹ := Filter.Eventually.of_forall fun lam => by
        push_cast
        exact inv_anti₀ (by positivity) (by exact_mod_cast signcryptPrimeGePow_ge lam)
      negligible eventually hle
    have hSR : Negligible fun lam =>
        (lam : ℝ≥0) / ((Fintype.card (BitString lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) := by
      have hle : ∀ᶠ (lam : ℕ) in Filter.atTop,
          (((lam : ℝ≥0) / ((Fintype.card (BitString lam) : ℝ≥0) * (q lam : ℝ≥0) ^ 2) : ℝ≥0) :
            ℝ) ≤ (lam : ℝ) * ((2 : ℝ) ^ lam)⁻¹ := Filter.Eventually.of_forall fun lam => by
        have hq1 : (1 : ℝ) ≤ (q lam : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (q lam : ℝ) := by
            exact_mod_cast le_trans one_le_two (signcryptPrimeGePow_prime lam).two_le
          nlinarith
        have hcard : (Fintype.card (BitString lam) : ℝ) = (2 : ℝ) ^ lam := by simp
        push_cast
        rw [hcard, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Nat.cast_nonneg _)
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ lam by positivity]
      negligible eventually hle
    exact negligible_airom_signcrypt_intCtxt_of_cdh_le (q := q) (len := id) (S := id)
      (qOps := fun _ => 1) (T := fun _ => 1) (g := fun lam => (1 : ZMod (q lam)))
      (fun lam x y h => by simpa using h) (PolynomiallyBounded.const 1)
      (PolynomiallyBounded.const 1) hSR (Filter.Eventually.of_forall fun _ => le_rfl) hqInv
      (fun lam => oneQuerySigncryptAdversary (1 : ZMod (q lam)))
      (Filter.Eventually.of_forall fun lam => isQueryBounded_oneQuerySigncryptAdversary _)
      (Filter.Eventually.of_forall fun lam O σ => by
        refine NNReal.coe_le_coe.mp ?_
        rw [show (oneQuerySigncryptAdversary (1 : ZMod (q lam))).online σ =
            oneQuerySigncryptOnline (q := q lam) (1 : ZMod (q lam)) from rfl,
          succProbability_oneQuery_intCtxtCdh_eq O (fun x y h => by simpa using h)]
        push_cast
        have hqpos : (0 : ℝ) < (q lam : ℝ) := by exact_mod_cast (signcryptPrimeGePow_prime lam).pos
        have hle : ((q lam - 1 : ℕ) : ℝ) ≤ (q lam : ℝ) := by exact_mod_cast Nat.sub_le (q lam) 1
        exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by field_simp [hqpos.ne']))

end OneQueryWitnesses

end Cslib.Crypto.AIROM
