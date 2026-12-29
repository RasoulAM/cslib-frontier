/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.DegreeOneWeight
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correlation distillation on noisy and erasure channels

In the *correlation distillation problem* [O'Donnell, Exercise 2.56][ODonnell2014], a uniform
source `x : ι → Bool` is broadcast over independent noisy channels to `q` non-communicating
parties who output unbiased bits `f₁(y⁽¹⁾), …, f_q(y⁽q⁾)` aiming to maximize their joint agreement
probability:

* **Two-party `ρ`-noisy channel (Exercise 2.56(a))**: when `y⁽¹⁾, y⁽²⁾ ~ N_ρ(x)` independently,
  `BitString.twoPartyAgreeProb ρ f₁ f₂` equals `(1 + ⟨T_ρ F₁, T_ρ F₂⟩) / 2`. For unbiased `f₁`,
  arbitrary `f₂`, and `|ρ| ≤ 1`, it is at most `(1 + ρ²) / 2` (`BitString.twoPartyAgreeProb_le`),
  and for `ρ ≠ 0`, `|ρ| < 1` equality holds iff `f₁ = f₂ = ±χ_i` for some `i : ι`
  (`BitString.twoPartyAgreeProb_eq_iff`).
* **Three-party `ρ`-noisy channel (Exercise 2.56(b))**: `BitString.threePartyAgreeProb ρ f₁ f₂ f₃`
  equals `(1 + ⟨T_ρ F₁, T_ρ F₂⟩ + ⟨T_ρ F₂, T_ρ F₃⟩ + ⟨T_ρ F₁, T_ρ F₃⟩) / 4`, is at most
  `(1 + 3 ρ²) / 4` for unbiased `f₁, f₂` and arbitrary `f₃` (`BitString.threePartyAgreeProb_le`),
  and for `ρ ≠ 0`, `|ρ| < 1` attains equality iff `f₁ = f₂ = f₃ = ±χ_i`
  (`BitString.threePartyAgreeProb_eq_iff`).
* **Two-party erasure channel with `ρ ∈ (1/2, 1)` (Exercise 2.56(c))**: party 1 receives `x`
  noiselessly and party 2 receives `BitString.eraseBits m x : ι → Option Bool`, keeping each bit
  independently with probability `ρ` and erasing it (`none`) with probability `1 - ρ`. Introducing
  a fictitious party `1'` receiving `x + !m` (which has the same conditional distribution given
  `eraseBits m x` and is `(2 ρ - 1)`-correlated with `x`), the triangle inequality and
  Proposition 2.50 (`BitString.noiseStability_signVal_le_of_expect_eq_zero`) yield the upper bound
  `1 / 2 + ρ / 2` for every unbiased `f₁` and every randomized (`|g₂ y| ≤ 1`) or deterministic
  strategy for party 2 (`BitString.erasureAgreeProbReal_le`, `BitString.erasureAgreeProb_le`). Any
  literal `f₁ = ±χ_i` achieves `1 / 2 + ρ / 2` (`BitString.erasureAgreeProbReal_xor_eq`,
  `BitString.erasureAgreeProb_xor_eq`), with an exactly unbiased randomized party-2 strategy (which
  flips a fair coin on erased bit `i`; note that no deterministic `f₂ : (ι → Option Bool) → Bool`
  can be unbiased when `(1 - ρ) ^ |ι| > 1 / 2`).
* **Two-party erasure channel with `ρ ∈ (0, 1/2)` (Exercise 2.56(d))**: any literal `f₁ = ±χ_i`
  achieves at most `1 / 2 + ρ / 2` for all `0 ≤ ρ ≤ 1` (`BitString.erasureAgreeProbReal_xor_le`),
  whereas for every `n ≥ 3` and `0 < ρ < 1 / 2`, 3-bit majority on the first three coordinates
  achieves `1 / 2 + (3 / 4) ρ - (3 / 4) ρ² + (1 / 2) ρ³ = (1 / 2 + ρ / 2) + ρ(1 - ρ)(1 - 2ρ) / 4`,
  strictly beating every literal `±χ_i` (`BitString.exists_erasureAgreeProbReal_gt_dictator`,
  `BitString.exists_erasureAgreeProb_gt_dictator`).

## Main definitions

* `Cslib.BitString.twoPartyAgreeProb`, `Cslib.BitString.threePartyAgreeProb`: 2-party and 3-party
  correlation-distillation agreement probabilities on the `ρ`-noisy binary symmetric channel.
* `Cslib.BitString.eraseBits`, `Cslib.BitString.erasureAgreeProb`,
  `Cslib.BitString.erasureAgreeProbReal`: erasure channel and deterministic / randomized 2-party
  agreement probabilities.

## Main results

* `Cslib.BitString.twoPartyAgreeProb_eq`, `Cslib.BitString.twoPartyAgreeProb_le`,
  `Cslib.BitString.twoPartyAgreeProb_eq_iff`: Exercise 2.56(a).
* `Cslib.BitString.threePartyAgreeProb_eq`, `Cslib.BitString.threePartyAgreeProb_le`,
  `Cslib.BitString.threePartyAgreeProb_eq_iff`: Exercise 2.56(b).
* `Cslib.BitString.erasureAgreeProbReal_le`, `Cslib.BitString.erasureAgreeProb_le`,
  `Cslib.BitString.erasureAgreeProbReal_xor_eq`, `Cslib.BitString.erasureAgreeProb_xor_eq`:
  Exercise 2.56(c).
* `Cslib.BitString.erasureAgreeProbReal_xor_le`, `Cslib.BitString.erasureAgreeProb_xor_le`,
  `Cslib.BitString.exists_erasureAgreeProbReal_gt_dictator`,
  `Cslib.BitString.exists_erasureAgreeProb_gt_dictator`: Exercise 2.56(d).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 2.6, Exercise 2.56.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section NoisyChannel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Agreement probability `Pr[f₁(y⁽¹⁾) = f₂(y⁽²⁾)]` when `x` is uniform and `y⁽¹⁾, y⁽²⁾ ~ N_ρ(x)`
independently [O'Donnell, Exercise 2.56(a)][ODonnell2014]. -/
@[expose] noncomputable def twoPartyAgreeProb (ρ : ℝ) (f₁ f₂ : (ι → Bool) → Bool) : ℝ :=
  𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P₁ =>
    bernoulliAverage ((1 - ρ) / 2) fun P₂ =>
      if f₁ (x + P₁) = f₂ (x + P₂) then (1 : ℝ) else 0

/-- Agreement probability `Pr[f₁(y⁽¹⁾) = f₂(y⁽²⁾) = f₃(y⁽³⁾)]` when `x` is uniform and
`y⁽¹⁾, y⁽²⁾, y⁽³⁾ ~ N_ρ(x)` independently [O'Donnell, Exercise 2.56(b)][ODonnell2014]. -/
@[expose] noncomputable def threePartyAgreeProb (ρ : ℝ) (f₁ f₂ f₃ : (ι → Bool) → Bool) : ℝ :=
  𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P₁ =>
    bernoulliAverage ((1 - ρ) / 2) fun P₂ =>
      bernoulliAverage ((1 - ρ) / 2) fun P₃ =>
        if f₁ (x + P₁) = f₂ (x + P₂) ∧ f₂ (x + P₂) = f₃ (x + P₃) then (1 : ℝ) else 0

private theorem ite_eq_one_zero_eq_signVal (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) = 1 / 2 + 1 / 2 * (signVal a * signVal b) := by
  cases a <;> cases b <;> norm_num

private theorem expect_noiseOp_mul_noiseOp_eq_sum (ρ : ℝ) (F₁ F₂ : (ι → Bool) → ℝ) :
    𝔼 x, noiseOp ρ F₁ x * noiseOp ρ F₂ x =
      ∑ S : Finset ι, (ρ ^ 2) ^ #S * (fourierCoeff F₁ S * fourierCoeff F₂ S) := by
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp, sq, mul_pow]
  ring

private theorem bernoulliAverage_mul_noiseOp (ρ : ℝ) (g₁ g₂ : (ι → Bool) → ℝ) (x : ι → Bool) :
    (bernoulliAverage ((1 - ρ) / 2) fun P₁ =>
        g₁ (x + P₁) * bernoulliAverage ((1 - ρ) / 2) fun P₂ => g₂ (x + P₂)) =
      noiseOp ρ g₁ x * noiseOp ρ g₂ x := by
  simp only [noiseOp]
  rw [mul_comm, ← bernoulliAverage_const_mul]
  exact congrArg (bernoulliAverage ((1 - ρ) / 2)) (funext fun P₁ => mul_comm _ _)

/-- **Two-party agreement probability via `T_ρ`**: `twoPartyAgreeProb ρ f₁ f₂` equals
`(1 + ⟨T_ρ F₁, T_ρ F₂⟩) / 2` [O'Donnell, Exercise 2.56(a)][ODonnell2014]. -/
theorem twoPartyAgreeProb_eq (ρ : ℝ) (f₁ f₂ : (ι → Bool) → Bool) :
    twoPartyAgreeProb ρ f₁ f₂ =
      (1 + 𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x *
        noiseOp ρ (fun y => signVal (f₂ y)) x) / 2 := by
  have hinner (x : ι → Bool) :
      (bernoulliAverage ((1 - ρ) / 2) fun P₁ =>
          bernoulliAverage ((1 - ρ) / 2) fun P₂ =>
            if f₁ (x + P₁) = f₂ (x + P₂) then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * (noiseOp ρ (fun y => signVal (f₁ y)) x *
          noiseOp ρ (fun y => signVal (f₂ y)) x) := by
    simp only [ite_eq_one_zero_eq_signVal, bernoulliAverage_add, bernoulliAverage_const_mul,
      bernoulliAverage_const]
    rw [bernoulliAverage_mul_noiseOp ρ (fun y => signVal (f₁ y)) (fun y => signVal (f₂ y))]
  rw [twoPartyAgreeProb, expect_congr rfl fun x _ => hinner x, expect_add_distrib, ← mul_expect,
    Fintype.expect_const]
  ring

private theorem rho_sq_sub_expect_noiseOp_mul_noiseOp {ρ : ℝ} {f₁ f₂ : (ι → Bool) → Bool}
    (hf₁ : 𝔼 x, signVal (f₁ x) = 0) :
    ρ ^ 2 - 𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x * noiseOp ρ (fun y => signVal (f₂ y)) x =
      ρ ^ 2 * fourierCoeff (fun y => signVal (f₂ y)) ∅ ^ 2 / 2 +
        ∑ S ∈ univ.erase ∅,
          ((ρ ^ 2 - (ρ ^ 2) ^ #S) *
            (fourierCoeff (fun y => signVal (f₁ y)) S ^ 2 +
              fourierCoeff (fun y => signVal (f₂ y)) S ^ 2) / 2 +
            (ρ ^ 2) ^ #S *
              (fourierCoeff (fun y => signVal (f₁ y)) S -
                fourierCoeff (fun y => signVal (f₂ y)) S) ^ 2 / 2) := by
  set F₁ := fun y => signVal (f₁ y)
  set F₂ := fun y => signVal (f₂ y)
  have h0 : fourierCoeff F₁ ∅ = 0 := by rw [fourierCoeff_empty, hf₁]
  have hp1 : ∑ S : Finset ι, fourierCoeff F₁ S ^ 2 = 1 := sum_fourierCoeff_sq_signVal f₁
  have hp2 : ∑ S : Finset ι, fourierCoeff F₂ S ^ 2 = 1 := sum_fourierCoeff_sq_signVal f₂
  have hlhs : ρ ^ 2 - 𝔼 x, noiseOp ρ F₁ x * noiseOp ρ F₂ x =
      ∑ S : Finset ι,
        (ρ ^ 2 * (fourierCoeff F₁ S ^ 2 + fourierCoeff F₂ S ^ 2) / 2 -
          (ρ ^ 2) ^ #S * (fourierCoeff F₁ S * fourierCoeff F₂ S)) := by
    rw [expect_noiseOp_mul_noiseOp_eq_sum, sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← mul_sum, sum_add_distrib, hp1, hp2]
    ring
  rw [hlhs, ← add_sum_erase _ _ (mem_univ ∅), h0]
  have hzero : ρ ^ 2 * (0 ^ 2 + fourierCoeff F₂ ∅ ^ 2) / 2 -
      (ρ ^ 2) ^ #(∅ : Finset ι) * (0 * fourierCoeff F₂ ∅) =
      ρ ^ 2 * fourierCoeff F₂ ∅ ^ 2 / 2 := by ring
  rw [hzero]
  congr 1
  refine sum_congr rfl fun S _ => by ring

private theorem expect_noiseOp_mul_noiseOp_le {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {f₁ f₂ : (ι → Bool) → Bool} (hf₁ : 𝔼 x, signVal (f₁ x) = 0) :
    𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x * noiseOp ρ (fun y => signVal (f₂ y)) x ≤
      ρ ^ 2 := by
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.1 hρ]
  have hdiff := rho_sq_sub_expect_noiseOp_mul_noiseOp (ρ := ρ) (f₂ := f₂) hf₁
  have hsum_nonneg :
      0 ≤ ∑ S ∈ univ.erase ∅,
        ((ρ ^ 2 - (ρ ^ 2) ^ #S) *
          (fourierCoeff (fun y => signVal (f₁ y)) S ^ 2 +
            fourierCoeff (fun y => signVal (f₂ y)) S ^ 2) / 2 +
          (ρ ^ 2) ^ #S *
            (fourierCoeff (fun y => signVal (f₁ y)) S -
              fourierCoeff (fun y => signVal (f₂ y)) S) ^ 2 / 2) := by
    refine sum_nonneg fun S hS => ?_
    have hcard : 1 ≤ #S := card_pos.2 (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS))
    have hpow : (ρ ^ 2) ^ #S ≤ ρ ^ 2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one hρ2_0 hρ2_1 hcard
    have hsub : 0 ≤ ρ ^ 2 - (ρ ^ 2) ^ #S := sub_nonneg.2 hpow
    positivity
  have h0_nonneg : 0 ≤ ρ ^ 2 * fourierCoeff (fun y => signVal (f₂ y)) ∅ ^ 2 / 2 := by positivity
  linarith

private theorem expect_noiseOp_mul_noiseOp_eq_iff {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1)
    {f₁ f₂ : (ι → Bool) → Bool} (hf₁ : 𝔼 x, signVal (f₁ x) = 0) :
    𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x * noiseOp ρ (fun y => signVal (f₂ y)) x = ρ ^ 2 ↔
      ∃ (i : ι) (b : Bool), f₁ = (fun x => b ^^ x i) ∧ f₂ = (fun x => b ^^ x i) := by
  set F₁ := fun y => signVal (f₁ y)
  set F₂ := fun y => signVal (f₂ y)
  have hρ2_0 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ0
  have hρ2_1 : ρ ^ 2 < 1 := by nlinarith [abs_lt.1 hρ1]
  constructor
  · intro heq
    have hdiff := rho_sq_sub_expect_noiseOp_mul_noiseOp (ρ := ρ) (f₂ := f₂) hf₁
    have hsub_nn {S : Finset ι} (hS : S ≠ ∅) : 0 ≤ ρ ^ 2 - (ρ ^ 2) ^ #S :=
      sub_nonneg.2 (by
        simpa only [pow_one] using
          pow_le_pow_of_le_one hρ2_0.le hρ2_1.le (card_pos.2 (ne_empty_iff_nonempty.1 hS)))
    have hterm_nn (S : Finset ι) (hS : S ∈ (univ : Finset (Finset ι)).erase ∅) :
        0 ≤ (ρ ^ 2 - (ρ ^ 2) ^ #S) * (fourierCoeff F₁ S ^ 2 + fourierCoeff F₂ S ^ 2) / 2 +
          (ρ ^ 2) ^ #S * (fourierCoeff F₁ S - fourierCoeff F₂ S) ^ 2 / 2 := by
      have := hsub_nn (ne_of_mem_erase hS); positivity
    have h0_nn : 0 ≤ ρ ^ 2 * fourierCoeff F₂ ∅ ^ 2 / 2 := by positivity
    have hsum0 : ∑ S ∈ univ.erase ∅,
        ((ρ ^ 2 - (ρ ^ 2) ^ #S) * (fourierCoeff F₁ S ^ 2 + fourierCoeff F₂ S ^ 2) / 2 +
          (ρ ^ 2) ^ #S * (fourierCoeff F₁ S - fourierCoeff F₂ S) ^ 2 / 2) = 0 := by
      linarith [sum_nonneg hterm_nn]
    have hfc0 : fourierCoeff F₂ ∅ = 0 := by
      have hmul : ρ ^ 2 * fourierCoeff F₂ ∅ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hmul).resolve_left hρ2_0.ne')
    have hfc (S : Finset ι) : fourierCoeff F₁ S = fourierCoeff F₂ S := by
      by_cases hS : S = ∅
      · rw [hS, fourierCoeff_empty, hf₁, hfc0]
      · have hterm := (sum_eq_zero_iff_of_nonneg hterm_nn).1 hsum0 S (mem_erase.2 ⟨hS, mem_univ S⟩)
        have h1 : 0 ≤ (ρ ^ 2 - (ρ ^ 2) ^ #S) *
            (fourierCoeff F₁ S ^ 2 + fourierCoeff F₂ S ^ 2) / 2 := by
          have := hsub_nn hS; positivity
        have h2 : 0 ≤ (ρ ^ 2) ^ #S * (fourierCoeff F₁ S - fourierCoeff F₂ S) ^ 2 / 2 := by
          positivity
        have hsq0 : (ρ ^ 2) ^ #S * (fourierCoeff F₁ S - fourierCoeff F₂ S) ^ 2 = 0 := by linarith
        exact sub_eq_zero.1 <| sq_eq_zero_iff.1 <|
          (mul_eq_zero.1 hsq0).resolve_left (pow_pos hρ2_0 _).ne'
    have hfeq : f₁ = f₂ := funext fun x => by
      have hx := congrFun (fourierCoeff_injective (funext hfc)) x
      cases h1 : f₁ x <;> cases h2 : f₂ x <;>
        simp only [F₁, F₂, h1, h2, signVal_true, signVal_false] at hx <;>
        first | rfl | norm_num at hx
    have hstab1 : noiseStability (ρ ^ 2) F₁ = ρ ^ 2 := by
      calc noiseStability (ρ ^ 2) F₁ = 𝔼 x, noiseOp ρ F₁ x * noiseOp ρ F₂ x := by
            rw [noiseStability_eq_sum, expect_noiseOp_mul_noiseOp_eq_sum]
            exact sum_congr rfl fun S _ => by rw [hfc S]; ring
        _ = ρ ^ 2 := heq
    obtain ⟨i, b, hib⟩ := (noiseStability_signVal_eq_iff_of_expect_eq_zero hρ2_0 hρ2_1 hf₁).1 hstab1
    exact ⟨i, b, hib, hfeq.symm.trans hib⟩
  · rintro ⟨i, b, rfl, rfl⟩
    have hstab := (noiseStability_signVal_eq_iff_of_expect_eq_zero hρ2_0 hρ2_1 hf₁).2 ⟨i, b, rfl⟩
    rw [expect_noiseOp_mul_noiseOp_eq_sum]
    simpa only [sq] using
      (noiseStability_eq_sum (ρ ^ 2) (fun y => signVal (b ^^ y i))).symm.trans hstab

/-- **Exercise 2.56(a) (upper bound)**: for `|ρ| ≤ 1`, unbiased `f₁`, and arbitrary `f₂`, the
2-party correlation-distillation agreement probability is at most `(1 + ρ²) / 2`
[O'Donnell, Exercise 2.56(a)][ODonnell2014]. -/
theorem twoPartyAgreeProb_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (ι → Bool) → Bool}
    (hf₁ : 𝔼 x, signVal (f₁ x) = 0) :
    twoPartyAgreeProb ρ f₁ f₂ ≤ (1 + ρ ^ 2) / 2 := by
  rw [twoPartyAgreeProb_eq]
  linarith [expect_noiseOp_mul_noiseOp_le (f₂ := f₂) hρ hf₁]

/-- **Exercise 2.56(a) (equality characterization)**: for `ρ ≠ 0`, `|ρ| < 1`, unbiased `f₁`, and
arbitrary `f₂`, the optimal agreement probability `(1 + ρ²) / 2` is attained iff `f₁ = f₂ = ±χ_i`
for some `i : ι` [O'Donnell, Exercise 2.56(a)][ODonnell2014]. -/
theorem twoPartyAgreeProb_eq_iff {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) {f₁ f₂ : (ι → Bool) → Bool}
    (hf₁ : 𝔼 x, signVal (f₁ x) = 0) :
    twoPartyAgreeProb ρ f₁ f₂ = (1 + ρ ^ 2) / 2 ↔
      ∃ (i : ι) (b : Bool), f₁ = (fun x => b ^^ x i) ∧ f₂ = (fun x => b ^^ x i) := by
  rw [twoPartyAgreeProb_eq, ← expect_noiseOp_mul_noiseOp_eq_iff hρ0 hρ1 hf₁]
  constructor <;> intro h <;> linarith

/-- **Three-party agreement probability via `T_ρ`**: `threePartyAgreeProb ρ f₁ f₂ f₃` equals
`(1 + ⟨T_ρ F₁, T_ρ F₂⟩ + ⟨T_ρ F₂, T_ρ F₃⟩ + ⟨T_ρ F₁, T_ρ F₃⟩) / 4`
[O'Donnell, Exercise 2.56(b)][ODonnell2014]. -/
theorem threePartyAgreeProb_eq (ρ : ℝ) (f₁ f₂ f₃ : (ι → Bool) → Bool) :
    threePartyAgreeProb ρ f₁ f₂ f₃ =
      (1 + (𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x * noiseOp ρ (fun y => signVal (f₂ y)) x) +
        (𝔼 x, noiseOp ρ (fun y => signVal (f₂ y)) x * noiseOp ρ (fun y => signVal (f₃ y)) x) +
        (𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x *
          noiseOp ρ (fun y => signVal (f₃ y)) x)) / 4 := by
  have hind (a b c : Bool) :
      (if a = b ∧ b = c then (1 : ℝ) else 0) =
        1 / 4 + 1 / 4 * (signVal a * signVal b) + 1 / 4 * (signVal b * signVal c) +
          1 / 4 * (signVal a * signVal c) := by
    cases a <;> cases b <;> cases c <;> norm_num
  have hinner (x : ι → Bool) :
      (bernoulliAverage ((1 - ρ) / 2) fun P₁ =>
          bernoulliAverage ((1 - ρ) / 2) fun P₂ =>
            bernoulliAverage ((1 - ρ) / 2) fun P₃ =>
              if f₁ (x + P₁) = f₂ (x + P₂) ∧ f₂ (x + P₂) = f₃ (x + P₃) then (1 : ℝ) else 0) =
        1 / 4 +
          1 / 4 * (noiseOp ρ (fun y => signVal (f₁ y)) x * noiseOp ρ (fun y => signVal (f₂ y)) x) +
          1 / 4 * (noiseOp ρ (fun y => signVal (f₂ y)) x * noiseOp ρ (fun y => signVal (f₃ y)) x) +
          1 / 4 * (noiseOp ρ (fun y => signVal (f₁ y)) x *
            noiseOp ρ (fun y => signVal (f₃ y)) x) := by
    simp only [hind, bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const]
    rw [bernoulliAverage_mul_noiseOp ρ (fun y => signVal (f₁ y)) (fun y => signVal (f₂ y)),
      bernoulliAverage_mul_noiseOp ρ (fun y => signVal (f₂ y)) (fun y => signVal (f₃ y)),
      bernoulliAverage_mul_noiseOp ρ (fun y => signVal (f₁ y)) (fun y => signVal (f₃ y))]
  rw [threePartyAgreeProb, expect_congr rfl fun x _ => hinner x, expect_add_distrib,
    expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, ← mul_expect,
    Fintype.expect_const]
  ring

/-- **Exercise 2.56(b) (upper bound)**: for `|ρ| ≤ 1`, unbiased `f₁, f₂`, and arbitrary `f₃`, the
3-party correlation-distillation agreement probability is at most `(1 + 3 ρ²) / 4`
[O'Donnell, Exercise 2.56(b)][ODonnell2014]. -/
theorem threePartyAgreeProb_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ f₃ : (ι → Bool) → Bool}
    (hf₁ : 𝔼 x, signVal (f₁ x) = 0) (hf₂ : 𝔼 x, signVal (f₂ x) = 0) :
    threePartyAgreeProb ρ f₁ f₂ f₃ ≤ (1 + 3 * ρ ^ 2) / 4 := by
  rw [threePartyAgreeProb_eq]
  linarith [expect_noiseOp_mul_noiseOp_le (f₂ := f₂) hρ hf₁,
    expect_noiseOp_mul_noiseOp_le (f₂ := f₃) hρ hf₂,
    expect_noiseOp_mul_noiseOp_le (f₂ := f₃) hρ hf₁]

/-- **Exercise 2.56(b) (equality characterization)**: for `ρ ≠ 0`, `|ρ| < 1`, unbiased `f₁, f₂`,
and arbitrary `f₃`, the optimal 3-party agreement probability `(1 + 3 ρ²) / 4` is attained iff
`f₁ = f₂ = f₃ = ±χ_i` for some `i : ι` [O'Donnell, Exercise 2.56(b)][ODonnell2014]. -/
theorem threePartyAgreeProb_eq_iff {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1)
    {f₁ f₂ f₃ : (ι → Bool) → Bool}
    (hf₁ : 𝔼 x, signVal (f₁ x) = 0) (hf₂ : 𝔼 x, signVal (f₂ x) = 0) :
    threePartyAgreeProb ρ f₁ f₂ f₃ = (1 + 3 * ρ ^ 2) / 4 ↔
      ∃ (i : ι) (b : Bool),
        f₁ = (fun x => b ^^ x i) ∧ f₂ = (fun x => b ^^ x i) ∧ f₃ = (fun x => b ^^ x i) := by
  have hρ : |ρ| ≤ 1 := hρ1.le
  have h12 := expect_noiseOp_mul_noiseOp_le (f₂ := f₂) hρ hf₁
  have h23 := expect_noiseOp_mul_noiseOp_le (f₂ := f₃) hρ hf₂
  have h13 := expect_noiseOp_mul_noiseOp_le (f₂ := f₃) hρ hf₁
  rw [threePartyAgreeProb_eq]
  constructor
  · intro heq
    have he12 : 𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x *
        noiseOp ρ (fun y => signVal (f₂ y)) x = ρ ^ 2 := by linarith
    have he13 : 𝔼 x, noiseOp ρ (fun y => signVal (f₁ y)) x *
        noiseOp ρ (fun y => signVal (f₃ y)) x = ρ ^ 2 := by linarith
    obtain ⟨i, b, rfl, rfl⟩ := (expect_noiseOp_mul_noiseOp_eq_iff hρ0 hρ1 hf₁).1 he12
    obtain ⟨j, c, hij, rfl⟩ := (expect_noiseOp_mul_noiseOp_eq_iff hρ0 hρ1 hf₁).1 he13
    exact ⟨i, b, rfl, rfl, hij.symm⟩
  · rintro ⟨i, b, rfl, rfl, rfl⟩
    have he := (expect_noiseOp_mul_noiseOp_eq_iff (f₂ := fun x => b ^^ x i) hρ0 hρ1 hf₁).2
      ⟨i, b, rfl, rfl⟩
    rw [he]
    ring

end NoisyChannel

section ErasureChannel

/-- Apply an erasure mask `m` to `x`: coordinate `i` is kept (`some (x i)`) when `m i = true` and
erased (`none`) when `m i = false` [O'Donnell, Exercise 2.56(c)–(d)][ODonnell2014]. -/
@[expose] def eraseBits {ι : Type*} (m x : ι → Bool) : ι → Option Bool :=
  fun i => if m i then some (x i) else none

/-- Defining equation for `eraseBits`. -/
@[simp] theorem eraseBits_apply {ι : Type*} (m x : ι → Bool) (i : ι) :
    eraseBits m x i = if m i then some (x i) else none :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Randomized 2-party agreement probability on the erasure channel (each bit kept independently
with probability `ρ`), where party 1 outputs `f₁ x ∈ Bool` and party 2 outputs a randomized `±1`
bit with conditional mean `g₂ y ∈ [-1, 1]` [O'Donnell, Exercise 2.56(c)–(d)][ODonnell2014]. -/
@[expose] noncomputable def erasureAgreeProbReal (ρ : ℝ) (f₁ : (ι → Bool) → Bool)
    (g₂ : (ι → Option Bool) → ℝ) : ℝ :=
  (1 + 𝔼 x, bernoulliAverage ρ fun m => signVal (f₁ x) * g₂ (eraseBits m x)) / 2

/-- Deterministic 2-party agreement probability `Pr[f₁(x) = f₂(y⁽²⁾)]` on the erasure channel
[O'Donnell, Exercise 2.56(c)–(d)][ODonnell2014]. -/
@[expose] noncomputable def erasureAgreeProb (ρ : ℝ) (f₁ : (ι → Bool) → Bool)
    (f₂ : (ι → Option Bool) → Bool) : ℝ :=
  𝔼 x, bernoulliAverage ρ fun m => if f₁ x = f₂ (eraseBits m x) then (1 : ℝ) else 0

/-- Deterministic erasure agreement probability is the `signVal ∘ f₂` specialization of
`erasureAgreeProbReal`. -/
theorem erasureAgreeProb_eq_real (ρ : ℝ) (f₁ : (ι → Bool) → Bool)
    (f₂ : (ι → Option Bool) → Bool) :
    erasureAgreeProb ρ f₁ f₂ = erasureAgreeProbReal ρ f₁ (fun y => signVal (f₂ y)) := by
  simp only [erasureAgreeProb, erasureAgreeProbReal, ite_eq_one_zero_eq_signVal,
    bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const, expect_add_distrib,
    ← mul_expect, Fintype.expect_const]
  ring

/-- **Exercise 2.56(c) (upper bound, randomized party 2)**: for `1 / 2 ≤ ρ ≤ 1`, any unbiased
`f₁ : (ι → Bool) → Bool`, and any `g₂ : (ι → Option Bool) → ℝ` with `|g₂ y| ≤ 1`, the erasure
agreement probability is at most `1 / 2 + ρ / 2` [O'Donnell, Exercise 2.56(c)][ODonnell2014].

Proof via the fictitious party `1'` receiving `x + !m`: `eraseBits m (x + !m) = eraseBits m x`,
so `(x, eraseBits m x)` and `(x + !m, eraseBits m x)` have identical joint distribution, while
`x + !m ~ N_{2ρ - 1}(x)` and `(1 - a b) ≤ (1 - a c) + (1 - b c)` for `a, b ∈ {±1}`,
`c ∈ [-1, 1]`. -/
theorem erasureAgreeProbReal_le {ρ : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f₁ : (ι → Bool) → Bool} (hf₁ : 𝔼 x, signVal (f₁ x) = 0)
    {g₂ : (ι → Option Bool) → ℝ} (hg₂ : ∀ y, |g₂ y| ≤ 1) :
    erasureAgreeProbReal ρ f₁ g₂ ≤ 1 / 2 + ρ / 2 := by
  have herase (m x : ι → Bool) : eraseBits m (x + fun i => !m i) = eraseBits m x := by
    funext i
    simp only [eraseBits_apply, Pi.add_apply, Bool.add_eq_xor]
    cases m i <;> simp
  have hpt (a b : Bool) {c : ℝ} (hc : |c| ≤ 1) :
      1 - signVal a * signVal b ≤ (1 - signVal a * c) + (1 - signVal b * c) := by
    have ⟨hlo, hhi⟩ := abs_le.1 hc
    cases a <;> cases b <;> norm_num <;> linarith
  have h1 :
      𝔼 x, bernoulliAverage ρ (fun m => 1 - signVal (f₁ x) * signVal (f₁ (x + fun i => !m i))) ≤
        𝔼 x, bernoulliAverage ρ (fun m =>
          (1 - signVal (f₁ x) * g₂ (eraseBits m x)) +
            (1 - signVal (f₁ (x + fun i => !m i)) * g₂ (eraseBits m x))) :=
    expect_le_expect fun x _ =>
      bernoulliAverage_mono (by linarith) hρ1 fun m => hpt _ _ (hg₂ _)
  have hsym :
      (𝔼 x, bernoulliAverage ρ fun m =>
          signVal (f₁ (x + fun i => !m i)) * g₂ (eraseBits m x)) =
        𝔼 x, bernoulliAverage ρ fun m => signVal (f₁ x) * g₂ (eraseBits m x) := by
    rw [← bernoulliAverage_expect_comm, ← bernoulliAverage_expect_comm]
    refine congrArg (bernoulliAverage ρ) (funext fun m => ?_)
    refine Fintype.expect_equiv (Equiv.addRight (fun i => !m i)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, herase]
  have hstab_eq :
      (𝔼 x, bernoulliAverage ρ fun m => signVal (f₁ x) * signVal (f₁ (x + fun i => !m i))) =
        noiseStability (2 * ρ - 1) (fun x => signVal (f₁ x)) := by
    have h1sub :
        ∀ x : ι → Bool,
          bernoulliAverage ρ (fun m => signVal (f₁ x) * signVal (f₁ (x + fun i => !m i))) =
            signVal (f₁ x) * noiseOp (2 * ρ - 1) (fun y => signVal (f₁ y)) x := fun x => by
      have hp : (1 - (2 * ρ - 1)) / 2 = 1 - ρ := by ring
      rw [noiseOp, ← bernoulliAverage_const_mul, hp]
      exact (bernoulliAverage_one_sub ρ (fun m => signVal (f₁ x) * signVal (f₁ (x + m)))).symm
    exact expect_congr rfl fun x _ => h1sub x
  have hrhs :
      (𝔼 x, bernoulliAverage ρ fun m =>
          (1 - signVal (f₁ x) * g₂ (eraseBits m x)) +
            (1 - signVal (f₁ (x + fun i => !m i)) * g₂ (eraseBits m x))) =
        2 - 2 * 𝔼 x, bernoulliAverage ρ fun m => signVal (f₁ x) * g₂ (eraseBits m x) := by
    simp only [bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const,
      expect_add_distrib, expect_sub_distrib, Fintype.expect_const, hsym]
    ring
  have hlhs :
      (𝔼 x, bernoulliAverage ρ fun m =>
          1 - signVal (f₁ x) * signVal (f₁ (x + fun i => !m i))) =
        1 - noiseStability (2 * ρ - 1) (fun x => signVal (f₁ x)) := by
    simp only [bernoulliAverage_sub, bernoulliAverage_const, expect_sub_distrib,
      Fintype.expect_const, hstab_eq]
  rw [hlhs, hrhs] at h1
  have hstab := noiseStability_signVal_le_of_expect_eq_zero (ρ := 2 * ρ - 1)
    (by linarith) (by linarith) hf₁
  rw [erasureAgreeProbReal]
  linarith

/-- **Exercise 2.56(c) (upper bound, deterministic party 2)**: for `1 / 2 ≤ ρ ≤ 1`, any unbiased
`f₁`, and any deterministic `f₂ : (ι → Option Bool) → Bool`, `Pr[f₁(x) = f₂(y⁽²⁾)] ≤ 1 / 2 + ρ / 2`
[O'Donnell, Exercise 2.56(c)][ODonnell2014]. -/
theorem erasureAgreeProb_le {ρ : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f₁ : (ι → Bool) → Bool} (hf₁ : 𝔼 x, signVal (f₁ x) = 0)
    (f₂ : (ι → Option Bool) → Bool) :
    erasureAgreeProb ρ f₁ f₂ ≤ 1 / 2 + ρ / 2 := by
  rw [erasureAgreeProb_eq_real]
  exact erasureAgreeProbReal_le hρ0 hρ1 hf₁ fun y => by rw [abs_signVal]

/-- **Dictator upper bound on the erasure channel for ALL `0 ≤ ρ ≤ 1`**: if `f₁ = ±χ_i`, then
every randomized strategy `g₂` with `|g₂ y| ≤ 1` achieves agreement probability at most
`1 / 2 + ρ / 2` [O'Donnell, Exercise 2.56(d)][ODonnell2014]. -/
theorem erasureAgreeProbReal_xor_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : ι) (b : Bool) {g₂ : (ι → Option Bool) → ℝ} (hg₂ : ∀ y, |g₂ y| ≤ 1) :
    erasureAgreeProbReal ρ (fun x => b ^^ x i) g₂ ≤ 1 / 2 + ρ / 2 := by
  rw [erasureAgreeProbReal, ← bernoulliAverage_expect_comm]
  have hbound :
      bernoulliAverage ρ (fun m => 𝔼 x, signVal (b ^^ x i) * g₂ (eraseBits m x)) ≤
        bernoulliAverage ρ (fun m => if m i then (1 : ℝ) else 0) := by
    refine bernoulliAverage_mono hρ0 hρ1 fun m => ?_
    by_cases hmi : m i = true
    · simp only [hmi, ↓reduceIte]
      refine (expect_le_expect fun x _ =>
        (signVal_mul_le_abs _ _).trans (hg₂ _)).trans_eq (Fintype.expect_const (1 : ℝ))
    · have hmif : m i = false := Bool.eq_false_iff.2 hmi
      simp only [hmi]
      have hzero : 𝔼 x, signVal (b ^^ x i) * g₂ (eraseBits m x) = 0 := by
        have hflip :
            (𝔼 x, signVal (b ^^ x i) * g₂ (eraseBits m x)) =
              -(𝔼 x, signVal (b ^^ x i) * g₂ (eraseBits m x)) := by
          rw [← expect_neg_distrib]
          refine Fintype.expect_equiv (Equiv.addRight (update (fun _ => false) i true)) _ _
            fun x => ?_
          have her : eraseBits m (x + update (fun _ => false) i true) = eraseBits m x := by
            funext k
            by_cases hk : k = i
            · subst hk; simp [eraseBits_apply, hmif]
            · simp [eraseBits_apply, hk, Bool.add_eq_xor]
          simp only [Equiv.coe_addRight, her, Pi.add_apply, update_self, Bool.add_eq_xor,
            Bool.xor_true, Bool.xor_not, signVal_not, neg_mul, neg_neg]
        linarith
      exact hzero.le
  rw [bernoulliAverage_coordinate] at hbound
  linarith

/-- **Dictator upper bound on the erasure channel (deterministic party 2) for ALL `0 ≤ ρ ≤ 1`**:
if `f₁ = ±χ_i`, then every deterministic `f₂ : (ι → Option Bool) → Bool` achieves agreement
probability at most `1 / 2 + ρ / 2` [O'Donnell, Exercise 2.56(d)][ODonnell2014]. -/
theorem erasureAgreeProb_xor_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : ι) (b : Bool) (f₂ : (ι → Option Bool) → Bool) :
    erasureAgreeProb ρ (fun x => b ^^ x i) f₂ ≤ 1 / 2 + ρ / 2 := by
  rw [erasureAgreeProb_eq_real]
  exact erasureAgreeProbReal_xor_le hρ0 hρ1 i b fun y => by rw [abs_signVal]

/-- **Exercise 2.56(c) (achievability, unbiased randomized party 2)**: for any coordinate `i : ι`
and sign `b : Bool`, `f₁ x = b ^^ x i` paired with `g₂ y = match y i with`
`| some c => signVal (b ^^ c) | none => 0` is unbiased for both parties, satisfies `|g₂ y| ≤ 1`,
and attains `1 / 2 + ρ / 2` [O'Donnell, Exercise 2.56(c)][ODonnell2014]. -/
theorem erasureAgreeProbReal_xor_eq (ρ : ℝ) (i : ι) (b : Bool) :
    let g₂ : (ι → Option Bool) → ℝ := fun y =>
      match y i with | some c => signVal (b ^^ c) | none => 0
    (∀ y, |g₂ y| ≤ 1) ∧
      (𝔼 x, bernoulliAverage ρ fun m => g₂ (eraseBits m x)) = 0 ∧
      erasureAgreeProbReal ρ (fun x => b ^^ x i) g₂ = 1 / 2 + ρ / 2 := by
  intro g₂
  have h1 : ∀ y, |g₂ y| ≤ 1 := fun y => by
    simp only [g₂]
    cases y i <;> simp [abs_signVal]
  have h2 : (𝔼 x, bernoulliAverage ρ fun m => g₂ (eraseBits m x)) = 0 := by
    rw [← bernoulliAverage_expect_comm]
    have hzero (m : ι → Bool) : 𝔼 x, g₂ (eraseBits m x) = 0 := by
      cases hm : m i
      · simp [g₂, eraseBits_apply, hm]
      · simpa [g₂, eraseBits_apply, hm, fourierCoeff_empty] using fourierCoeff_signVal_xor b i ∅
    simp [hzero, bernoulliAverage_const]
  have h3 : erasureAgreeProbReal ρ (fun x => b ^^ x i) g₂ = 1 / 2 + ρ / 2 := by
    rw [erasureAgreeProbReal, ← bernoulliAverage_expect_comm]
    have hterm (m : ι → Bool) :
        (𝔼 x, signVal (b ^^ x i) * g₂ (eraseBits m x)) = if m i then (1 : ℝ) else 0 := by
      cases hm : m i
      · simp [g₂, eraseBits_apply, hm]
      · simp only [g₂, eraseBits_apply, hm, ↓reduceIte, signVal_mul_self, Fintype.expect_const]
    simp only [hterm, bernoulliAverage_coordinate]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Exercise 2.56(c) (achievability, deterministic party 2)**: `f₁ x = b ^^ x i` paired with the
deterministic strategy returning `b ^^ c` when `y i = some c` and `false` otherwise attains
`1 / 2 + ρ / 2` [O'Donnell, Exercise 2.56(c)][ODonnell2014]. -/
theorem erasureAgreeProb_xor_eq (ρ : ℝ) (i : ι) (b : Bool) :
    erasureAgreeProb ρ (fun x => b ^^ x i)
      (fun y => match y i with | some c => b ^^ c | none => false) = 1 / 2 + ρ / 2 := by
  rw [erasureAgreeProb_eq_real, erasureAgreeProbReal, ← bernoulliAverage_expect_comm]
  have hterm (m : ι → Bool) :
      (𝔼 x, signVal (b ^^ x i) *
        signVal (match eraseBits m x i with | some c => b ^^ c | none => false)) =
        if m i then (1 : ℝ) else 0 := by
    cases hm : m i
    · simpa [eraseBits_apply, hm, fourierCoeff_empty] using fourierCoeff_signVal_xor b i ∅
    · simp only [eraseBits_apply, hm, ↓reduceIte, signVal_mul_self, Fintype.expect_const]
  simp only [hterm, bernoulliAverage_coordinate]
  ring

/-! ### Counterexample for `ρ ∈ (0, 1/2)` (Exercise 2.56(d)) -/

/-- Sum of revealed signs among the first three bits (`some false ↦ +1`, `some true ↦ -1`,
`none ↦ 0`). -/
private def revealedSignSum3 (y : Fin 3 → Option Bool) : ℤ :=
  ∑ k : Fin 3, match y k with | some false => 1 | some true => -1 | none => 0

/-- Integer-valued unbiased randomized party-2 sign for 3-bit majority on the erasure channel. -/
private def maj3ErasureInt (y : Fin 3 → Option Bool) : ℤ :=
  if 0 < revealedSignSum3 y then 1 else if revealedSignSum3 y < 0 then -1 else 0

/-- Unbiased randomized party-2 strategy for 3-bit majority on the erasure channel. -/
private def maj3ErasureReal (y : Fin 3 → Option Bool) : ℝ :=
  maj3ErasureInt y

/-- Deterministic party-2 strategy for 3-bit majority on the erasure channel. -/
private def maj3ErasureBool (y : Fin 3 → Option Bool) : Bool :=
  decide (revealedSignSum3 y < 0)

private theorem signVal_eq_intCast (b : Bool) :
    signVal b = ((if b then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
  cases b <;> norm_num

private theorem erasureAgreeProbReal_maj3 (ρ : ℝ) :
    erasureAgreeProbReal ρ (majority 3) maj3ErasureReal =
      1 / 2 + 3 / 4 * ρ - 3 / 4 * ρ ^ 2 + 1 / 2 * ρ ^ 3 := by
  have hfin : ∀ m : Fin 3 → Bool,
      (∑ x : BitString 3,
        (if majority 3 x then (-1 : ℤ) else 1) * maj3ErasureInt (eraseBits m x)) =
      if m = fun _ => false then 0 else if m = fun _ => true then 8 else 4 := by decide
  have hcorr (m : Fin 3 → Bool) :
      (𝔼 x : BitString 3, signVal (majority 3 x) * maj3ErasureReal (eraseBits m x)) =
        (1 / 2 : ℝ) - (if m = fun _ => false then 1 / 2 else 0) +
          (if m = fun _ => true then 1 / 2 else 0) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (BitString 3) : ℝ) = 8 := by norm_num
    have hsum :
        (∑ x : BitString 3, signVal (majority 3 x) * maj3ErasureReal (eraseBits m x)) =
          ((∑ x : BitString 3,
            (if majority 3 x then (-1 : ℤ) else 1) * maj3ErasureInt (eraseBits m x) : ℤ) : ℝ) := by
      simp only [maj3ErasureReal, signVal_eq_intCast, ← Int.cast_mul, Int.cast_sum]
    rw [hcard, hsum, hfin m]
    split_ifs with h0 h1
    · exact absurd (congrFun (h0.symm.trans h1) 0) (by decide)
    · norm_num
    · norm_num
    · norm_num
  rw [erasureAgreeProbReal, ← bernoulliAverage_expect_comm]
  simp only [hcorr, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const]
  have h0 :
      bernoulliAverage ρ (fun m : Fin 3 → Bool => if m = fun _ => false then (1 / 2 : ℝ) else 0) =
        (1 - ρ) ^ 3 * (1 / 2) := by
    simp [bernoulliAverage, bernoulliWeight, Fin.prod_univ_three]
    ring
  have h1 :
      bernoulliAverage ρ (fun m : Fin 3 → Bool => if m = fun _ => true then (1 / 2 : ℝ) else 0) =
        ρ ^ 3 * (1 / 2) := by
    simp [bernoulliAverage, bernoulliWeight, Fin.prod_univ_three]
    ring
  rw [h0, h1]
  ring

private theorem expect_maj3ErasureReal_eq_zero (ρ : ℝ) :
    𝔼 x : BitString 3, bernoulliAverage ρ (fun m => maj3ErasureReal (eraseBits m x)) = 0 := by
  rw [← bernoulliAverage_expect_comm]
  have hfin : ∀ m : Fin 3 → Bool,
      (∑ x : BitString 3, maj3ErasureInt (eraseBits m x)) = 0 := by decide
  have hzero (m : Fin 3 → Bool) : 𝔼 x : BitString 3, maj3ErasureReal (eraseBits m x) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [maj3ErasureReal, ← Int.cast_sum, hfin m, Int.cast_zero, zero_div]
  simp [hzero, bernoulliAverage_const]

private theorem expect_signVal_maj3_proj {n : ℕ} (hn : 3 ≤ n) :
    𝔼 x : BitString n, signVal (majority 3 (x ∘ Fin.castLEEmb hn)) = 0 := by
  rw [Fintype.expect_comp_embedding (Fin.castLEEmb hn)
    (fun y : BitString 3 => signVal (majority 3 y)), ← fourierCoeff_empty]
  exact (isOdd_majority 1).fourierCoeff_empty

private theorem erasureAgreeProbReal_maj3_gt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    1 / 2 + ρ / 2 < erasureAgreeProbReal ρ (majority 3) maj3ErasureReal := by
  rw [erasureAgreeProbReal_maj3]
  have hdiff :
      (1 / 2 + 3 / 4 * ρ - 3 / 4 * ρ ^ 2 + 1 / 2 * ρ ^ 3) - (1 / 2 + ρ / 2) =
        ρ * (1 - ρ) * (1 - 2 * ρ) / 4 := by ring
  have hpos : 0 < ρ * (1 - ρ) * (1 - 2 * ρ) / 4 := by
    have : 0 < 1 - ρ := by linarith
    have : 0 < 1 - 2 * ρ := by linarith
    positivity
  linarith

private theorem erasureAgreeProbReal_comp_proj {n : ℕ} (hn : 3 ≤ n) (ρ : ℝ)
    (f₁ : BitString 3 → Bool) (g₂ : (Fin 3 → Option Bool) → ℝ) :
    erasureAgreeProbReal ρ
      (fun x : BitString n => f₁ (x ∘ Fin.castLEEmb hn))
      (fun y : Fin n → Option Bool => g₂ (y ∘ Fin.castLEEmb hn)) =
      erasureAgreeProbReal ρ f₁ g₂ := by
  have hber (x : BitString n) :
      (bernoulliAverage ρ fun m : BitString n =>
          signVal (f₁ (x ∘ Fin.castLEEmb hn)) *
            g₂ (eraseBits m x ∘ Fin.castLEEmb hn)) =
        bernoulliAverage ρ fun m : BitString 3 =>
          signVal (f₁ (x ∘ Fin.castLEEmb hn)) *
            g₂ (eraseBits m (x ∘ Fin.castLEEmb hn)) :=
    bernoulliAverage_comp_embedding (Fin.castLEEmb hn) ρ
      (fun m : BitString 3 =>
        signVal (f₁ (x ∘ Fin.castLEEmb hn)) * g₂ (eraseBits m (x ∘ Fin.castLEEmb hn)))
  rw [erasureAgreeProbReal, erasureAgreeProbReal, expect_congr rfl fun x _ => hber x,
    Fintype.expect_comp_embedding (Fin.castLEEmb hn)
      (fun y : BitString 3 =>
        bernoulliAverage ρ fun m : BitString 3 => signVal (f₁ y) * g₂ (eraseBits m y))]

/-- **Exercise 2.56(d) (randomized unbiased counterexample)**: for every `n ≥ 3` and every
`ρ ∈ (0, 1/2)`, there exist unbiased `f₁ : BooleanFunction n` and unbiased randomized
`g₂ : (Fin n → Option Bool) → ℝ` (`|g₂ y| ≤ 1`) whose erasure agreement probability strictly
exceeds `1 / 2 + ρ / 2` (and hence strictly beats every literal `f₁ = ±χ_i` by
`BitString.erasureAgreeProbReal_xor_le`) [O'Donnell, Exercise 2.56(d)][ODonnell2014]. -/
theorem exists_erasureAgreeProbReal_gt_dictator {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ (f₁ : BooleanFunction n) (g₂ : (Fin n → Option Bool) → ℝ),
      (𝔼 x, signVal (f₁ x) = 0) ∧
      (∀ y, |g₂ y| ≤ 1) ∧
      (𝔼 x, bernoulliAverage ρ fun m => g₂ (eraseBits m x)) = 0 ∧
      1 / 2 + ρ / 2 < erasureAgreeProbReal ρ f₁ g₂ := by
  let f₁ : BooleanFunction n := fun x => majority 3 (x ∘ Fin.castLEEmb hn)
  let g₂ : (Fin n → Option Bool) → ℝ := fun y => maj3ErasureReal (y ∘ Fin.castLEEmb hn)
  have hg₂_abs : ∀ y, |g₂ y| ≤ 1 := fun y => by
    simp only [g₂, maj3ErasureReal, maj3ErasureInt]
    split_ifs <;> norm_num
  have hg₂_zero : (𝔼 x, bernoulliAverage ρ fun m => g₂ (eraseBits m x)) = 0 := by
    have hber (x : BitString n) :
        (bernoulliAverage ρ fun m : BitString n => g₂ (eraseBits m x)) =
          bernoulliAverage ρ fun m : BitString 3 =>
            maj3ErasureReal (eraseBits m (x ∘ Fin.castLEEmb hn)) :=
      bernoulliAverage_comp_embedding (Fin.castLEEmb hn) ρ
        (fun m : BitString 3 => maj3ErasureReal (eraseBits m (x ∘ Fin.castLEEmb hn)))
    rw [expect_congr rfl fun x _ => hber x,
      Fintype.expect_comp_embedding (Fin.castLEEmb hn)
        (fun y : BitString 3 =>
          bernoulliAverage ρ fun m : BitString 3 => maj3ErasureReal (eraseBits m y))]
    exact expect_maj3ErasureReal_eq_zero ρ
  refine ⟨f₁, g₂, expect_signVal_maj3_proj hn, hg₂_abs, hg₂_zero, ?_⟩
  rw [erasureAgreeProbReal_comp_proj hn ρ (majority 3) maj3ErasureReal]
  exact erasureAgreeProbReal_maj3_gt hρ0 hρ1

/-- **Exercise 2.56(d) (deterministic party-2 counterexample)**: for every `n ≥ 3` and every
`ρ ∈ (0, 1/2)`, 3-bit majority on the first three coordinates paired with deterministic tie-broken
majority strictly beats `1 / 2 + ρ / 2` (and hence every literal `f₁ = ±χ_i` by
`BitString.erasureAgreeProb_xor_le`) [O'Donnell, Exercise 2.56(d)][ODonnell2014]. -/
theorem exists_erasureAgreeProb_gt_dictator {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ (f₁ : BooleanFunction n) (f₂ : (Fin n → Option Bool) → Bool),
      (𝔼 x, signVal (f₁ x) = 0) ∧
      1 / 2 + ρ / 2 < erasureAgreeProb ρ f₁ f₂ := by
  refine ⟨fun x => majority 3 (x ∘ Fin.castLEEmb hn),
    fun y => maj3ErasureBool (y ∘ Fin.castLEEmb hn), expect_signVal_maj3_proj hn, ?_⟩
  rw [erasureAgreeProb_eq_real, erasureAgreeProbReal_comp_proj hn ρ (majority 3)
    (fun y => signVal (maj3ErasureBool y))]
  have heq :
      erasureAgreeProbReal ρ (majority 3) (fun y => signVal (maj3ErasureBool y)) =
        erasureAgreeProbReal ρ (majority 3) maj3ErasureReal := by
    rw [erasureAgreeProbReal, erasureAgreeProbReal, ← bernoulliAverage_expect_comm,
      ← bernoulliAverage_expect_comm]
    congr 1; congr 1; refine congrArg (bernoulliAverage ρ) (funext fun m => ?_)
    have hfin : ∀ m : Fin 3 → Bool,
        (∑ x : BitString 3,
          (if majority 3 x then (-1 : ℤ) else 1) *
            (if maj3ErasureBool (eraseBits m x) then (-1 : ℤ) else 1)) =
        (∑ x : BitString 3,
          (if majority 3 x then (-1 : ℤ) else 1) * maj3ErasureInt (eraseBits m x)) := by decide
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    simp only [maj3ErasureReal, signVal_eq_intCast, ← Int.cast_mul, ← Int.cast_sum, hfin m]
  rw [heq]
  exact erasureAgreeProbReal_maj3_gt hρ0 hρ1

end ErasureChannel

end Cslib.BitString
