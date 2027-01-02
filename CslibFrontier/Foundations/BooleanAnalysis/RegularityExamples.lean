/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Foundations.BooleanAnalysis.StandardExpansions
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import CslibFrontier.Foundations.Data.Nat.Choose.Real

/-!
# Examples of `ε`-regular functions

Packages the concrete families of `ε`-regular functions from [O'Donnell, Example 6.4][ODonnell2014]
that complement the constant and parity cases in
`CslibFrontier.Foundations.BooleanAnalysis.Regularity`:

* **Affine subspace indicators** (`BitString.isFourierRegular_ite_add_mem`): for a subspace
  `H ≤ (ι → Bool)` of codimension `k = finrank Bool (orthogonal H)` and any shift `a`, the
  indicator `1_{H + a}` is `2⁻ᵏ`-regular (from `BitString.isGreatest_abs_fourierCoeff_ite_add_mem`,
  Proposition 3.12).
* **Inner product mod 2 and complete quadratic `{0, 1}` indicators**
  (`BitString.isFourierRegular_bitVal_dotProduct_fstBits_sndBits`,
  `BitString.isFourierRegular_bitVal_completeQuadratic`): for even arity `2 m`, the `{0, 1}`-valued
  functions `IP_{2m}` and `CQ_{2m}` are `2⁻ᵐ⁻¹`-regular (since their `{±1}`-valued counterparts are
  bent with all Fourier coefficients of magnitude `2⁻ᵐ`).
* **Majority** (`BitString.isFourierRegular_signVal_majority`): for odd arity `n = 2 m + 1`,
  `Maj_n` is `(1 / √n)`-regular (combining
  `BitString.abs_fourierCoeff_signVal_majority_le_singleton` with `Nat.centralBinom_sq_mul_le`).

## Main results

* `Cslib.BitString.isFourierRegular_ite_add_mem`: affine subspace indicator `1_{H + a}` is
  `2⁻ᵏ`-regular.
* `Cslib.BitString.isFourierRegular_bitVal_dotProduct_fstBits_sndBits`: `{0, 1}`-valued `IP_{2m}`
  is `2⁻ᵐ⁻¹`-regular.
* `Cslib.BitString.isFourierRegular_bitVal_completeQuadratic`: `{0, 1}`-valued `CQ_{2m}` is
  `2⁻ᵐ⁻¹`-regular.
* `Cslib.BitString.isFourierRegular_signVal_majority`: `Maj_{2m + 1}` is `(1 / √(2m + 1))`-regular.

## Usage

Open `Cslib.BitString`. For an affine subspace `H + a`, `isFourierRegular_ite_add_mem H a`
expresses the codimension as `Module.finrank Bool (orthogonal H)` (which equals
`Fintype.card ι - Module.finrank Bool H` by `finrank_orthogonal_add_finrank_bool`). For even arity,
`isFourierRegular_bitVal_dotProduct_fstBits_sndBits m` uses `BitString (m + m)` matching
`InnerProduct.lean`, and `isFourierRegular_bitVal_completeQuadratic m` uses `BitString (2 * m)`
matching `StandardExpansions.lean`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.1, Example 6.4.
-/

public section

namespace Cslib.BitString

open Finset Module

/-- **Affine subspace indicators are `2⁻ᵏ`-regular** [O'Donnell, Example 6.4][ODonnell2014]: if
`H ≤ (ι → Bool)` has codimension `k = finrank Bool (orthogonal H)`, then the indicator of any coset
`H + a` is `2⁻ᵏ`-regular. -/
theorem isFourierRegular_ite_add_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Submodule Bool (ι → Bool)) [DecidablePred (· ∈ H)] (a : ι → Bool) :
    IsFourierRegular (1 / (2 : ℝ) ^ finrank Bool (orthogonal H))
      (fun x => if x + a ∈ H then (1 : ℝ) else 0) :=
  fun S _ => (isGreatest_abs_fourierCoeff_ite_add_mem H a).right ⟨S, rfl⟩

/-- **Inner product mod 2 is `2⁻ᵐ⁻¹`-regular as a `{0, 1}` function**
[O'Donnell, Example 6.4][ODonnell2014]: for even arity `2 m`, `IP_{2m} : BitString (m + m) → {0, 1}`
has every nonempty Fourier coefficient of magnitude `2⁻ᵐ⁻¹`. -/
theorem isFourierRegular_bitVal_dotProduct_fstBits_sndBits (m : ℕ) :
    IsFourierRegular (1 / (2 : ℝ) ^ (m + 1))
      (fun z : BitString (m + m) => bitVal ℝ (fstBits z ⬝ᵥ sndBits z)) := by
  intro S hS
  rw [fourierCoeff_bitVal_of_nonempty _ hS, abs_div, abs_neg,
    abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, abs_of_pos two_pos, div_div, pow_succ]

/-- **Complete quadratic is `2⁻ᵐ⁻¹`-regular as a `{0, 1}` function**
[O'Donnell, Example 6.4][ODonnell2014]: for even arity `2 m`, `CQ_{2m} : BitString (2 * m) → {0, 1}`
has every nonempty Fourier coefficient of magnitude `2⁻ᵐ⁻¹`. -/
theorem isFourierRegular_bitVal_completeQuadratic (m : ℕ) :
    IsFourierRegular (1 / (2 : ℝ) ^ (m + 1))
      (fun x : BitString (2 * m) => bitVal ℝ (completeQuadratic (2 * m) x)) := by
  intro S hS
  rw [fourierCoeff_bitVal_of_nonempty _ hS, abs_div, abs_neg,
    abs_fourierCoeff_signVal_completeQuadratic_even, abs_of_pos two_pos, div_div, pow_succ]

/-- **Majority is `(1 / √n)`-regular** [O'Donnell, Example 6.4][ODonnell2014]: for odd arity
`n = 2 m + 1`, every Fourier coefficient of `Maj_n` has magnitude at most `1 / √n`. -/
theorem isFourierRegular_signVal_majority (m : ℕ) :
    IsFourierRegular (1 / Real.sqrt (2 * (m : ℝ) + 1))
      (fun x => signVal (majority (2 * m + 1) x)) := by
  intro S _
  have hle := abs_fourierCoeff_signVal_majority_le_singleton m S ⟨0, Nat.succ_pos _⟩
  rw [fourierCoeff_signVal_majority_singleton] at hle
  exact hle.trans (Cslib.choose_two_mul_div_four_pow_le_inv_sqrt m)

end Cslib.BitString
