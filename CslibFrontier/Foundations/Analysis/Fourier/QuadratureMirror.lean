/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.FilterBank
public import CslibFrontier.Foundations.Analysis.Fourier.Polyphase
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.IntervalCases

/-!
# Quadrature mirror filter banks

The second analysis filter is the first shifted by half a cycle per sample. With the
opposite sign in synthesis the aliased terms cancel. The remaining response determines
whether the bank reconstructs its input up to a delay. The two channels also share
the same two low-rate convolutions in each direction.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.7.6, pp. 203–204,
(4.113a–c) through (4.117d) and Figures 4.45–46. We use cycles per sample. The spectral
results require absolute summability. The sharing identities only require convergence
of the indicated series, which holds for FIR filters on arbitrary bilateral inputs.
The odd-delay obstruction is a consequence derived here.
-/

public section

open scoped FourierTransform DiscreteConvolution

namespace Cslib.DiscreteTime

variable {a x : ℤ → ℂ}

/-- The two-channel quadrature mirror bank (4.113) with doubled synthesis taps. -/
@[expose] noncomputable def qmf (a x : ℤ → ℂ) :=
  filterBank 2 ![a, modulate (1 / 2) a] ![(2 : ℂ) • a, (-2 : ℂ) • modulate (1 / 2) a] x

private theorem qmf_coeff (a : ℤ → ℂ) (f : ℝ) :
    dtft ((2 : ℂ) • a) f * dtft a f +
      dtft ((-2 : ℂ) • modulate (1 / 2) a) f * dtft (modulate (1 / 2) a) f =
        2 * (dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2) ∧
    dtft ((2 : ℂ) • a) f * dtft a (f - 1 / 2) +
      dtft ((-2 : ℂ) • modulate (1 / 2) a) f * dtft (modulate (1 / 2) a) (f - 1 / 2) = 0 := by
  simp only [dtft_smul, dtft_modulate]
  rw [show f - 1 / 2 - 1 / 2 = f + ((-1 : ℤ) : ℝ) by push_cast; ring, dtft_add_intCast]
  constructor <;> ring

/-- The alias cancels, leaving the difference of squares in (4.114). -/
theorem dtft_qmf (ha : Summable a) (hx : Summable x) (f : ℝ) :
    dtft (qmf a x) f = (dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2) * dtft x f := by
  have hb := summable_modulate ha (1 / 2)
  rw [qmf, dtft_twoChannel (g := (2 : ℂ) • a) (h := (-2 : ℂ) • modulate (1 / 2) a) ha hb
    (ha.const_smul (2 : ℂ)) (hb.const_smul (-2 : ℂ)) hx,
    (qmf_coeff a f).1, (qmf_coeff a f).2]
  ring

/-- Perfect reconstruction with a prescribed delay is equivalent to (4.115). -/
theorem qmf_delay_iff (ha : Summable a) (m : ℤ) :
    (∀ x : ℤ → ℂ, Summable x → qmf a x = fun n => x (n - m)) ↔
      ∀ f : ℝ, dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2 = (𝐞 (-(m * f)) : ℂ) := by
  have hb := summable_modulate ha (1 / 2)
  have hs : ∀ i : Fin 2, Summable (![a, modulate (1 / 2) a] i) := by
    intro i; fin_cases i <;> assumption
  have ht : ∀ i : Fin 2, Summable (![(2 : ℂ) • a, (-2 : ℂ) • modulate (1 / 2) a] i) := by
    intro i; fin_cases i
    · exact ha.const_smul (2 : ℂ)
    · exact hb.const_smul (-2 : ℂ)
  unfold qmf
  rw [filterBank_delay_iff (by decide) hs ht]
  simp only [Finset.mem_range, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h f
    have e := h f 0 (by decide)
    push_cast at e
    rw [zero_div, add_zero, (qmf_coeff a f).1] at e
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e
  · intro h f j hj
    interval_cases j
    · push_cast
      rw [zero_div, add_zero, (qmf_coeff a f).1, h]
    · push_cast
      rw [show f + 1 / 2 = f - 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
        dtft_add_intCast, dtft_add_intCast,
        (qmf_coeff a f).2]

private theorem half_char : (𝐞 (1 / 2) : ℂ) = -1 := by
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Complex.exp_pi_mul_I]

private theorem mod_even (a : ℤ → ℂ) :
    polyphase 2 (modulate (1 / 2) a) 0 = polyphase 2 a 0 := by
  funext n
  simp only [polyphase, modulate, Fin.val_zero, Nat.cast_zero, add_zero]
  push_cast
  rw [show (n : ℝ) * 2 * (1 / 2) = n by ring, coe_fourierChar_intCast, mul_one]

private theorem mod_odd (a : ℤ → ℂ) :
    polyphase 2 (modulate (1 / 2) a) 1 = -polyphase 2 a 1 := by
  funext n
  simp only [polyphase, modulate, Pi.neg_apply, Fin.val_one, Nat.cast_one]
  push_cast
  rw [show ((n : ℝ) * 2 + 1) * (1 / 2) = n + 1 / 2 by ring,
    coe_fourierChar_add, coe_fourierChar_intCast, half_char, one_mul, mul_neg_one]

/-- Figure 4.45. Both analysis outputs use the same two convolutions. -/
theorem qmf_analysis (hs : ∀ n : ℤ, Summable fun j => a j * x (2 * n - j)) :
    let e := polyphase 2 a 0 ⋆ᵣ₊ decimate 2 x
    let o := polyphase 2 a 1 ⋆ᵣ₊ decimate 2 (fun n => x (n - 1))
    decimate 2 (a ⋆ᵣ₊ x) = e + o ∧
      decimate 2 (modulate (1 / 2) a ⋆ᵣ₊ x) = e - o := by
  have hm (n : ℤ) : Summable fun j => modulate (1 / 2) a j * x (2 * n - j) := by
    exact (summable_modulate (hs n) (1 / 2)).congr fun j => by
      simp only [modulate, mul_right_comm]
  rw [decimate_convolution_polyphase 2 a x hs,
    decimate_convolution_polyphase 2 _ x hm,
    Fin.sum_univ_two, Fin.sum_univ_two, mod_even, mod_odd]
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero, add_zero,
    Fin.val_one, Nat.cast_one, eq_self, true_and, sub_eq_add_neg]
  congr 1
  funext n
  simp [tsum_neg]

private theorem phase_add (w z : ℤ → ℂ) (k : Fin 2) :
    polyphase 2 (w + z) k = polyphase 2 w k + polyphase 2 z k := rfl

private theorem phase_smul (r : ℂ) (w : ℤ → ℂ) (k : Fin 2) :
    polyphase 2 (r • w) k = r • polyphase 2 w k := rfl

/-- Figure 4.46. Subtract before the even filter and add before the odd filter. -/
theorem qmf_synthesis {u v : ℤ → ℂ}
    (hu : ∀ k n, Summable fun j => 2 * polyphase 2 a k j * u (n - j))
    (hv : ∀ k n, Summable fun j => 2 * polyphase 2 a k j * v (n - j)) :
    let y := ((2 : ℂ) • a ⋆ᵣ₊ expand 2 u) +
      ((-2 : ℂ) • modulate (1 / 2) a ⋆ᵣ₊ expand 2 v)
    polyphase 2 y 0 = (2 : ℂ) • polyphase 2 a 0 ⋆ᵣ₊ (u - v) ∧
      polyphase 2 y 1 = (2 : ℂ) • polyphase 2 a 1 ⋆ᵣ₊ (u + v) := by
  dsimp only
  simp only [phase_add, polyphase_interpolate, phase_smul, mod_even, mod_odd]
  constructor
  · funext n
    simp only [Pi.add_apply, convolution_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      neg_mul, tsum_neg, ← sub_eq_add_neg]
    simpa only [mul_sub, Pi.smul_apply, smul_eq_mul] using
      ((hu 0 n).tsum_sub
        (hv 0 n)).symm
  · funext n
    simp only [Pi.add_apply, convolution_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      neg_mul_neg]
    simpa only [mul_add, Pi.smul_apply, smul_eq_mul] using
      ((hu 1 n).tsum_add
        (hv 1 n)).symm

/-- An impulse cannot be reproduced at an even index, even for a nonsummable prototype. -/
theorem qmf_odd (m : ℤ)
    (he : ∀ x : ℤ → ℂ, Summable x → qmf a x = fun n => x (n - m)) : Odd m := by
  by_contra hn
  obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hn
  let δ : ℤ → ℂ := Pi.single 0 1
  have hd : Summable δ := summable_of_ne_finset_zero (s := {0}) (by simp [δ])
  have hu : decimate 2 (modulate (1 / 2) a ⋆ᵣ₊ δ) = decimate 2 (a ⋆ᵣ₊ δ) := by
    funext i
    have h := congrFun (mod_even a) i
    simp only [polyphase, Fin.val_zero, Nat.cast_zero, add_zero, Nat.cast_ofNat] at h
    unfold decimate δ
    rw [convolution_single, convolution_single, sub_zero, Nat.cast_ofNat, mul_comm]
    exact h
  have hz : polyphase 2 (qmf a δ) 0 = 0 := by
    simp only [qmf, filterBank, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu]
    rw [phase_add, polyphase_interpolate, polyphase_interpolate, phase_smul, phase_smul, mod_even]
    funext n
    simp [tsum_neg]
  rw [he δ hd] at hz
  have h := congrFun hz k
  simp [polyphase, δ, hk, mul_two] at h

private theorem scaled_tap (r c : ℂ) (p : ℤ) (x : ℤ → ℂ) (n : ℤ) :
    (r • (Pi.single p c : ℤ → ℂ) ⋆ᵣ₊ x) n = r * c * x (n - p) := by
  rw [convolution_apply, tsum_eq_single p]
  · simp
  intro i hi
  simp [hi]

/-- Two taps on opposite phases reconstruct every bilateral input with delay the sum of
their positions. The two-point moving average (4.116a) takes both weights equal to one half. -/
theorem qmf_pair (p q : ℤ) (c d : ℂ) (hc : c * d = 1 / 4) :
    let w : ℤ → ℂ := Pi.single (2 * p) c + Pi.single (2 * q + 1) d
    ∀ x : ℤ → ℂ, qmf w x = fun n => x (n - (2 * p + (2 * q + 1))) := by
  intro w x
  have he : polyphase 2 w 0 = Pi.single p c := by
    funext n
    simp only [polyphase, w, Pi.add_apply, Pi.single_apply, Fin.val_zero,
      Nat.cast_ofNat, Nat.cast_zero, add_zero]
    split_ifs <;> first | omega | simp
  have ho : polyphase 2 w 1 = Pi.single q d := by
    funext n
    simp only [polyphase, w, Pi.add_apply, Pi.single_apply, Fin.val_one,
      Nat.cast_ofNat, Nat.cast_one]
    split_ifs <;> first | omega | simp
  have hs (n : ℤ) : Summable fun j => w j * x (2 * n - j) := by
    apply summable_of_ne_finset_zero (s := {2 * p, 2 * q + 1})
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [w, hi.1, hi.2]
  have ht (u : ℤ → ℂ) (k : Fin 2) (n : ℤ) :
      Summable fun j => 2 * polyphase 2 w k j * u (n - j) := by
    apply summable_of_ne_finset_zero (s := {p, q})
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    fin_cases k <;> simp [he, ho, hi.1, hi.2]
  obtain ⟨hu, hv⟩ := qmf_analysis hs
  obtain ⟨h₀, h₁⟩ := qmf_synthesis (ht (decimate 2 (w ⋆ᵣ₊ x)))
    (ht (decimate 2 (modulate (1 / 2) w ⋆ᵣ₊ x)))
  simp only [hu, hv, he, ho] at h₀ h₁
  have hsingle (a : ℂ) (m : ℤ) (y : ℤ → ℂ) (n : ℤ) :
      ((Pi.single m a : ℤ → ℂ) ⋆ᵣ₊ y) n = a * y (n - m) := by
    simpa only [one_smul, one_mul] using scaled_tap 1 a m y n
  suffices ∀ k : Fin 2, polyphase 2 (qmf w x) k =
      polyphase 2 (fun n => x (n - (2 * p + (2 * q + 1)))) k by
    funext n
    exact (polyphase_reconstruct 2 _ n).symm.trans
      ((congrFun (this _) _).trans (polyphase_reconstruct 2 _ n))
  intro k
  simp only [qmf, filterBank, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hu, hv, he, ho]
  fin_cases k
  · erw [h₀]
    funext n
    simp only [scaled_tap, Pi.sub_apply, Pi.add_apply, hsingle, decimate, polyphase]
    push_cast
    rw [show n * 2 + 0 - (2 * p + (2 * q + 1)) = 2 * (n - p - q) - 1 by ring]
    linear_combination 4 * x (2 * (n - p - q) - 1) * hc
  · erw [h₁]
    funext n
    simp only [scaled_tap, Pi.sub_apply, Pi.add_apply, hsingle, decimate, polyphase]
    push_cast
    rw [show n * 2 + 1 - (2 * p + (2 * q + 1)) = 2 * (n - q - p) by ring]
    linear_combination 4 * x (2 * (n - q - p)) * hc

end Cslib.DiscreteTime
