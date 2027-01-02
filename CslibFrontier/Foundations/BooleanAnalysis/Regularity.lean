/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.List.TFAE
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Algebra.Order.Chebyshev

/-!
# Regular functions

A real function `f` on the cube is *`ε`-regular* if `|f̂(S)| ≤ ε` for every nonempty `S`
(`BitString.IsFourierRegular`) [O'Donnell, Definition 6.2][ODonnell2014]. Every Fourier
coefficient is at most `𝔼 |f|` in absolute value (`BitString.abs_fourierCoeff_le_expect_abs`)
[O'Donnell, Exercise 3.9][ODonnell2014], so every function is `‖f‖₁`-regular
(`BitString.isFourierRegular_expect_abs`)
[O'Donnell, Remark 6.3][ODonnell2014]. A function is `0`-regular exactly when it is constant
(`BitString.isFourierRegular_zero_iff`), and a character of a nonempty set is not `ε`-regular for
any `ε < 1` (`BitString.not_isFourierRegular_chi`) [O'Donnell, Example 6.4][ODonnell2014].

Regularity is detected by the fourth moment of the spectrum: an `ε`-regular `f` has
`∑_S f̂(S) ^ 4 - (𝔼 f) ^ 4 ≤ ε ^ 2 Var[f]`, while a function that is not `ε`-regular has
`∑_S f̂(S) ^ 4 - (𝔼 f) ^ 4 ≥ ε ^ 4`
(`BitString.sum_fourierCoeff_pow_four_sub_le_of_isFourierRegular`,
`BitString.pow_four_le_sum_fourierCoeff_pow_four_sub_of_not_isFourierRegular`)
[O'Donnell, Proposition 6.7][ODonnell2014].

Restricting the condition to nonempty sets of size at most `k` defines *`(ε, k)`-regularity*
(`BitString.IsKWiseFourierRegular`), which coincides with `ε`-regularity when `k = n`
(`BitString.isKWiseFourierRegular_card_iff`) [O'Donnell, Definition 6.11][ODonnell2014].
Fixing a set `J` of coordinates to a uniformly random assignment gives a restricted mean whose
variance equals the Fourier weight of `f` on the nonempty subsets of `J`
(`BitString.expect_expect_piecewise_sub_expect_sq`) [O'Donnell, Exercise 6.6(a)][ODonnell2014].
This characterizes `(ε, k)`-regularity up to a `2 ^ k` factor via restricted means
(`BitString.abs_expect_piecewise_sub_expect_le_of_isKWiseFourierRegular`,
`BitString.exists_lt_abs_expect_piecewise_sub_expect_of_not_isKWiseFourierRegular`)
[O'Donnell, Proposition 6.12 and Exercise 6.6(b)][ODonnell2014], and via covariance with
degree-`k` functions and Boolean `k`-juntas
(`BitString.abs_expect_sub_expect_mul_sub_expect_le_of_isKWiseFourierRegular`,
`BitString.abs_expect_sub_expect_mul_sub_expect_signVal_le_of_isKWiseFourierRegular`,
`BitString.exists_lt_expect_sub_expect_mul_sub_expect_of_not_isKWiseFourierRegular`)
[O'Donnell, Proposition 6.13][ODonnell2014]. Setting `ε = 0` yields the three-way equivalence for
`(0, k)`-regularity (`BitString.isKWiseFourierRegular_zero_tfae`)
[O'Donnell, Corollary 6.14][ODonnell2014]; the probability-density (`PMF`) counterparts live in
`CslibFrontier.Probability.SmallBias.Regularity`.

## Main definitions

* `Cslib.BitString.IsFourierRegular`: `ε`-regular functions.
* `Cslib.BitString.IsKWiseFourierRegular`: `(ε, k)`-regular functions.

## Main results

* `Cslib.BitString.isFourierRegular_expect_abs`, `Cslib.BitString.isFourierRegular_zero_iff`,
  `Cslib.BitString.not_isFourierRegular_chi`: every function is `‖f‖₁`-regular, the `0`-regular
  functions are the constants, and characters are not `ε`-regular below `1`.
* `Cslib.BitString.sum_fourierCoeff_pow_four_sub_le_of_isFourierRegular`,
  `Cslib.BitString.pow_four_le_sum_fourierCoeff_pow_four_sub_of_not_isFourierRegular`:
  Proposition 6.7.
* `Cslib.BitString.isKWiseFourierRegular_card_iff`: `(ε, n)`-regularity coincides with
  `ε`-regularity.
* `Cslib.BitString.expect_expect_piecewise_sub_expect_sq`: Exercise 6.6(a).
* `Cslib.BitString.abs_expect_piecewise_sub_expect_le_of_isKWiseFourierRegular`,
  `Cslib.BitString.exists_lt_abs_expect_piecewise_sub_expect_of_not_isKWiseFourierRegular`:
  Proposition 6.12 and Exercise 6.6(b).
* `Cslib.BitString.abs_expect_sub_expect_mul_sub_expect_le_of_isKWiseFourierRegular`,
  `Cslib.BitString.abs_expect_sub_expect_mul_sub_expect_signVal_le_of_isKWiseFourierRegular`,
  `Cslib.BitString.exists_lt_expect_sub_expect_mul_sub_expect_of_not_isKWiseFourierRegular`:
  Proposition 6.13.
* `Cslib.BitString.isKWiseFourierRegular_zero_tfae`: Corollary 6.14 for real functions.

## Usage

Open `Cslib.BitString`. `IsFourierRegular ε f` and `IsKWiseFourierRegular ε k f` are stated for
any real `f : (ι → Bool) → ℝ`; a Boolean function enters as `fun x => signVal (f x)`. Both
definitions are exposed, so a client proves them by `fun S hS => …` or `fun S hS hk => …` from a
bound on each relevant coefficient. A restriction fixing the coordinates in `J` to `x` and
averaging over the rest is written `𝔼 z, f (J.piecewise x z)`, and a Boolean `k`-junta is
expressed via Mathlib's `DependsOn h (J : Set ι)` with `#J ≤ k`. In `isFourierRegular_expect_abs f`
the regularity parameter is `𝔼 x, |f x|`, which is `Cslib.lpNorm 1 f` by `Cslib.lpNorm_one`.
Proposition 6.7 writes the variance as `𝔼 x, (f x - 𝔼 y, f y) ^ 2`, the form of
`expect_sub_expect_sq_eq_sum_fourierCoeff_sq`; its second half needs `0 ≤ ε`: for negative `ε` and
nonempty `ι` no function is `ε`-regular, and a constant then violates the bound. Likewise,
Propositions 6.12(1) and 6.13(1) require `0 ≤ ε` (otherwise `J = ∅` or a constant `h` fails when
`k = 0`), whereas Propositions 6.12(2) and 6.13(2) hold for all real `ε`. The checked clients in
[CslibFrontierTests/BooleanAnalysis.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/BooleanAnalysis.lean)
show that constants are `0`-regular and that `χ_{0}` on three bits is not constant and is
`1`-regular. The random-function case of [O'Donnell, Example 6.4][ODonnell2014] lives in
`CslibFrontier.Probability.BitString.RandomRegularity`; the other cases (indicators of affine
subspaces, inner product and complete quadratic, majority) are not formalized here.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real function on the cube is *`ε`-regular* if its Fourier coefficients on the nonempty sets
are at most `ε` in absolute value. -/
@[expose] def IsFourierRegular (ε : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → |fourierCoeff f S| ≤ ε

/-- A real function on the cube is *`(ε, k)`-regular* if its Fourier coefficients on the nonempty
sets of at most `k` coordinates are at most `ε` in absolute value
[O'Donnell, Definition 6.11][ODonnell2014]. -/
@[expose] def IsKWiseFourierRegular (ε : ℝ) (k : ℕ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S ≤ k → |fourierCoeff f S| ≤ ε

/-- **Every function is `‖f‖₁`-regular** [O'Donnell, Remark 6.3][ODonnell2014]. -/
theorem isFourierRegular_expect_abs (f : (ι → Bool) → ℝ) :
    IsFourierRegular (𝔼 x, |f x|) f :=
  fun S _ => abs_fourierCoeff_le_expect_abs f S

/-- **The `0`-regular functions are the constants** [O'Donnell, Example 6.4][ODonnell2014]. -/
theorem isFourierRegular_zero_iff {f : (ι → Bool) → ℝ} :
    IsFourierRegular 0 f ↔ ∃ c, f = fun _ => c := by
  constructor
  · intro h
    refine ⟨𝔼 x, f x, fourierCoeff_injective (funext fun S => ?_)⟩
    rw [fourierCoeff_const]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · rw [ite_eq_right hS.ne_empty]
      exact abs_nonpos_iff.1 (h S hS)
  · rintro ⟨c, rfl⟩ S hS
    rw [fourierCoeff_const, ite_eq_right hS.ne_empty, abs_zero]

/-- **A character is not `ε`-regular below `1`** [O'Donnell, Example 6.4][ODonnell2014]: a
character of a nonempty set has coefficient `1` on that set, so it is not `ε`-regular for any
`ε < 1`. -/
theorem not_isFourierRegular_chi {S : Finset ι} (hS : S.Nonempty) {ε : ℝ} (hε : ε < 1) :
    ¬ IsFourierRegular ε (chi ℝ S) := fun h => by
  have := h S hS
  rw [fourierCoeff_chi, ite_eq_left rfl, abs_one] at this
  linarith

/-- The fourth moment of the spectrum above the mean is the sum of the fourth powers of the
coefficients on the nonempty sets. -/
private theorem sum_fourierCoeff_pow_four_sub (f : (ι → Bool) → ℝ) :
    ∑ S, fourierCoeff f S ^ 4 - (𝔼 x, f x) ^ 4 = ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 4 := by
  rw [sum_erase_eq_sub (mem_univ _), fourierCoeff_empty]

/-- **Regular functions have small fourth spectral moment**
[O'Donnell, Proposition 6.7][ODonnell2014]: if `f` is `ε`-regular, then
`∑_S f̂(S) ^ 4 - (𝔼 f) ^ 4 ≤ ε ^ 2 Var[f]`. -/
theorem sum_fourierCoeff_pow_four_sub_le_of_isFourierRegular {ε : ℝ} {f : (ι → Bool) → ℝ}
    (h : IsFourierRegular ε f) :
    ∑ S, fourierCoeff f S ^ 4 - (𝔼 x, f x) ^ 4 ≤ ε ^ 2 * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [sum_fourierCoeff_pow_four_sub, expect_sub_expect_sq_eq_sum_fourierCoeff_sq, ← filter_ne',
    mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hS' : S.Nonempty := ne_empty_iff_nonempty.1 (mem_filter.1 hS).2
  have hsq : fourierCoeff f S ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h S hS') 2
  calc fourierCoeff f S ^ 4 = fourierCoeff f S ^ 2 * fourierCoeff f S ^ 2 := by ring
    _ ≤ ε ^ 2 * fourierCoeff f S ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Irregular functions have large fourth spectral moment**
[O'Donnell, Proposition 6.7][ODonnell2014]: for `ε ≥ 0`, if `f` is not `ε`-regular, then
`∑_S f̂(S) ^ 4 - (𝔼 f) ^ 4 ≥ ε ^ 4`. -/
theorem pow_four_le_sum_fourierCoeff_pow_four_sub_of_not_isFourierRegular {ε : ℝ} (hε : 0 ≤ ε)
    {f : (ι → Bool) → ℝ} (h : ¬ IsFourierRegular ε f) :
    ε ^ 4 ≤ ∑ S, fourierCoeff f S ^ 4 - (𝔼 x, f x) ^ 4 := by
  simp only [IsFourierRegular, not_forall, not_le] at h
  obtain ⟨S, hS, hlt⟩ := h
  rw [sum_fourierCoeff_pow_four_sub]
  calc ε ^ 4 ≤ fourierCoeff f S ^ 4 :=
        (pow_le_pow_left₀ hε hlt.le 4).trans_eq (Even.pow_abs (by decide) _)
    _ ≤ ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 4 :=
        single_le_sum (f := fun S => fourierCoeff f S ^ 4) (fun _ _ => by positivity)
          (mem_erase.2 ⟨hS.ne_empty, mem_univ S⟩)

/-- **`(ε, n)`-regularity coincides with `ε`-regularity**
[O'Donnell, Definition 6.11][ODonnell2014]. -/
theorem isKWiseFourierRegular_card_iff {ε : ℝ} {f : (ι → Bool) → ℝ} :
    IsKWiseFourierRegular ε (Fintype.card ι) f ↔ IsFourierRegular ε f :=
  ⟨fun h S hS => h S hS (card_le_univ S), fun h S hS _ => h S hS⟩

/-- **Variance of a restricted mean** [O'Donnell, Exercise 6.6(a)][ODonnell2014]: fixing the
coordinates in `J` to a uniformly random `x` and averaging over the remaining coordinates gives a
restricted mean whose variance is the Fourier weight of `f` on the nonempty subsets of `J`. -/
theorem expect_expect_piecewise_sub_expect_sq (f : (ι → Bool) → ℝ) (J : Finset ι) :
    𝔼 x, ((𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y) ^ 2 =
      ∑ S with S.Nonempty ∧ S ⊆ J, fourierCoeff f S ^ 2 := by
  have hmean : (𝔼 y, 𝔼 z, f (J.piecewise y z)) = 𝔼 y, f y :=
    Fintype.expect_expect_piecewise J f
  rw [← hmean, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_expect_piecewise, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : S.Nonempty
  · by_cases hSJ : S ⊆ J <;> simp [hS, hS.ne_empty, hSJ]
  · simp [not_nonempty_iff_eq_empty.1 hS]

/-- **Restrictions of `(ε, k)`-regular functions barely move the mean**
[O'Donnell, Proposition 6.12(1)][ODonnell2014]: for `ε ≥ 0`, if `f` is `(ε, k)`-regular, then
fixing any set `J` of at most `k` coordinates changes the mean of `f` by at most `2 ^ k * ε`. -/
theorem abs_expect_piecewise_sub_expect_le_of_isKWiseFourierRegular {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} {f : (ι → Bool) → ℝ} (hf : IsKWiseFourierRegular ε k f) {J : Finset ι}
    (hJ : #J ≤ k) (x : ι → Bool) :
    |(𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y| ≤ 2 ^ k * ε := by
  have hsub : (𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y =
      ∑ S ∈ J.powerset.erase ∅, fourierCoeff f S * chi ℝ S x := by
    rw [expect_piecewise_eq_sum, filter_subset_univ,
      ← add_sum_erase _ _ (mem_powerset.2 (empty_subset J)), chi_empty, mul_one,
      fourierCoeff_empty, add_sub_cancel_left]
  rw [hsub]
  calc |∑ S ∈ J.powerset.erase ∅, fourierCoeff f S * chi ℝ S x|
      ≤ ∑ S ∈ J.powerset.erase ∅, |fourierCoeff f S * chi ℝ S x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ J.powerset.erase ∅, ε := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul, abs_chi, mul_one]
        exact hf S (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS))
          ((card_le_card (mem_powerset.1 (mem_of_mem_erase hS))).trans hJ)
    _ = (#(J.powerset.erase ∅) : ℝ) * ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (#J.powerset : ℝ) * ε := by gcongr; exact erase_subset _ _
    _ = 2 ^ #J * ε := by rw [card_powerset]; norm_cast
    _ ≤ 2 ^ k * ε := by gcongr; norm_num

/-- **Non-regular functions have a restriction that moves the mean**
[O'Donnell, Proposition 6.12(2) and Exercise 6.6(b)][ODonnell2014]: if `f` is not
`(ε, k)`-regular, then some restriction of at most `k` coordinates changes its mean by more than
`ε`. -/
theorem exists_lt_abs_expect_piecewise_sub_expect_of_not_isKWiseFourierRegular {ε : ℝ} {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : ¬ IsKWiseFourierRegular ε k f) :
    ∃ (J : Finset ι) (x : ι → Bool), #J ≤ k ∧
      ε < |(𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y| := by
  simp only [IsKWiseFourierRegular, not_forall, not_le] at hf
  obtain ⟨J, hJne, hJk, hlt⟩ := hf
  have hle : fourierCoeff f J ^ 2 ≤ 𝔼 x, ((𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y) ^ 2 := by
    rw [expect_expect_piecewise_sub_expect_sq]
    exact single_le_sum (f := fun S => fourierCoeff f S ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.2 ⟨mem_univ J, hJne, Subset.rfl⟩)
  have hex : ∃ x : ι → Bool,
      fourierCoeff f J ^ 2 ≤ ((𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y) ^ 2 := by
    by_contra! h
    have hlt_exp : 𝔼 x, ((𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y) ^ 2 < fourierCoeff f J ^ 2 := by
      have hcard : (0 : ℝ) < #(univ : Finset (ι → Bool)) := by positivity
      rw [expect_eq_sum_div_card, div_lt_iff₀ hcard]
      calc ∑ x : ι → Bool, ((𝔼 z, f (J.piecewise x z)) - 𝔼 y, f y) ^ 2
          < ∑ _x : ι → Bool, fourierCoeff f J ^ 2 :=
            sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
        _ = fourierCoeff f J ^ 2 * #(univ : Finset (ι → Bool)) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
    linarith
  obtain ⟨x, hx⟩ := hex
  exact ⟨J, x, hJk, hlt.trans_le (sq_le_sq.1 hx)⟩

/-- If `h` depends only on the coordinates in `J`, its Fourier coefficients vanish on all sets not
contained in `J`. -/
theorem fourierCoeff_eq_zero_of_dependsOn {h : (ι → Bool) → ℝ} {J : Finset ι}
    (hh : DependsOn h (J : Set ι)) {S : Finset ι} (hS : ¬ S ⊆ J) :
    fourierCoeff h S = 0 := by
  have heq : (fun x => 𝔼 z, h (J.piecewise x z)) = h := by
    funext x
    have hconst : ∀ z, h (J.piecewise x z) = h x := fun z =>
      hh fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi]
    simp only [hconst, expect_const univ_nonempty]
  rw [← heq, fourierCoeff_expect_piecewise, ite_eq_right hS]

/-- A Boolean function depending on `J` has spectral 1-norm at most `√(2 ^ #J)`. -/
private theorem sum_abs_fourierCoeff_signVal_le_sqrt_of_dependsOn {J : Finset ι}
    {h : (ι → Bool) → Bool} (hh : DependsOn h (J : Set ι)) :
    ∑ S, |fourierCoeff (fun x => signVal (h x)) S| ≤ Real.sqrt (2 ^ #J) := by
  let H : (ι → Bool) → ℝ := fun x => signVal (h x)
  have hH : DependsOn H (J : Set ι) := fun _ _ hxy => congrArg signVal (hh hxy)
  have hsupp : ∑ S, |fourierCoeff H S| = ∑ S ∈ J.powerset, |fourierCoeff H S| := by
    symm
    refine sum_subset (subset_univ _) fun S _ hSJ => ?_
    rw [fourierCoeff_eq_zero_of_dependsOn hH (by simpa [mem_powerset] using hSJ), abs_zero]
  have hpar : ∑ S ∈ J.powerset, |fourierCoeff H S| ^ 2 ≤ 1 := by
    calc ∑ S ∈ J.powerset, |fourierCoeff H S| ^ 2
        = ∑ S ∈ J.powerset, fourierCoeff H S ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ S, fourierCoeff H S ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 𝔼 x, H x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq H).symm
      _ = 1 := by simp [H, sq, signVal_mul_self, expect_const univ_nonempty]
  rw [hsupp]
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ S ∈ J.powerset, |fourierCoeff H S|) ^ 2
      ≤ (#J.powerset : ℝ) * ∑ S ∈ J.powerset, |fourierCoeff H S| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (#J.powerset : ℝ) * 1 := by gcongr
    _ = 2 ^ #J := by rw [mul_one, card_powerset]; norm_cast

/-- **Covariance of an `(ε, k)`-regular function with a degree-`k` function**
[O'Donnell, Proposition 6.13(1)][ODonnell2014]: for `ε ≥ 0`, if `f` is `(ε, k)`-regular and `h`
has degree at most `k`, then `|Cov[f, h]| ≤ ‖ĥ‖₁ * ε`. -/
theorem abs_expect_sub_expect_mul_sub_expect_le_of_isKWiseFourierRegular {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} {f h : (ι → Bool) → ℝ} (hf : IsKWiseFourierRegular ε k f)
    (hh : h ∈ lowDegree ℝ ι k) :
    |𝔼 x, (f x - 𝔼 y, f y) * (h x - 𝔼 y, h y)| ≤ (∑ S, |fourierCoeff h S|) * ε := by
  rw [expect_sub_expect_mul_sub_expect_eq_sum]
  calc |∑ S with S ≠ ∅, fourierCoeff f S * fourierCoeff h S|
      ≤ ∑ S with S ≠ ∅, |fourierCoeff f S * fourierCoeff h S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S with S ≠ ∅, |fourierCoeff h S| * ε := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul, mul_comm]
        by_cases hk : #S ≤ k
        · exact mul_le_mul_of_nonneg_left
            (hf S (ne_empty_iff_nonempty.1 (mem_filter.1 hS).2) hk) (abs_nonneg _)
        · rw [mem_lowDegree_iff_fourierCoeff_eq_zero.1 hh S (not_le.1 hk), abs_zero, zero_mul,
            zero_mul]
    _ ≤ ∑ S, |fourierCoeff h S| * ε :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ S, |fourierCoeff h S|) * ε := (sum_mul _ _ _).symm

/-- **Covariance of an `(ε, k)`-regular function with a Boolean `k`-junta**
[O'Donnell, Proposition 6.13(1)][ODonnell2014]: for `ε ≥ 0`, if `f` is `(ε, k)`-regular and `h`
is a Boolean function depending on a set `J` of at most `k` coordinates, then
`|Cov[f, signVal ∘ h]| ≤ √(2 ^ k) * ε`. -/
theorem abs_expect_sub_expect_mul_sub_expect_signVal_le_of_isKWiseFourierRegular {ε : ℝ}
    (hε : 0 ≤ ε) {k : ℕ} {f : (ι → Bool) → ℝ} (hf : IsKWiseFourierRegular ε k f)
    {J : Finset ι} (hJ : #J ≤ k) {h : (ι → Bool) → Bool} (hh : DependsOn h (J : Set ι)) :
    |𝔼 x, (f x - 𝔼 y, f y) * (signVal (h x) - 𝔼 y, signVal (h y))| ≤
      Real.sqrt (2 ^ k) * ε := by
  have hH : DependsOn (fun x => signVal (h x)) (J : Set ι) :=
    fun _ _ hxy => congrArg signVal (hh hxy)
  have hdeg : (fun x => signVal (h x)) ∈ lowDegree ℝ ι k :=
    mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun S hSk =>
      fourierCoeff_eq_zero_of_dependsOn hH fun hSJ =>
        not_le_of_gt hSk ((card_le_card hSJ).trans hJ)
  refine (abs_expect_sub_expect_mul_sub_expect_le_of_isKWiseFourierRegular hε hf hdeg).trans ?_
  have hpow : (2 : ℝ) ^ #J ≤ 2 ^ k := by gcongr; norm_num
  exact mul_le_mul_of_nonneg_right
    ((sum_abs_fourierCoeff_signVal_le_sqrt_of_dependsOn hh).trans (Real.sqrt_le_sqrt hpow)) hε

/-- **Non-regular functions correlate with a Boolean `k`-junta**
[O'Donnell, Proposition 6.13(2)][ODonnell2014]: if `f` is not `(ε, k)`-regular, then
`Cov[f, signVal ∘ h] > ε` for some Boolean `k`-junta `h`. -/
theorem exists_lt_expect_sub_expect_mul_sub_expect_of_not_isKWiseFourierRegular
    {ε : ℝ} {k : ℕ} {f : (ι → Bool) → ℝ} (hf : ¬ IsKWiseFourierRegular ε k f) :
    ∃ (J : Finset ι) (h : (ι → Bool) → Bool), #J ≤ k ∧ DependsOn h (J : Set ι) ∧
      ε < 𝔼 x, (f x - 𝔼 y, f y) * (signVal (h x) - 𝔼 y, signVal (h y)) := by
  simp only [IsKWiseFourierRegular, not_forall, not_le] at hf
  obtain ⟨S, hS, hSk, hlt⟩ := hf
  have hdep_par : DependsOn (parityOn S) (S : Set ι) := fun x y hxy => by
    have hchi : chi ℝ S x = chi ℝ S y :=
      prod_congr rfl fun i hi => by rw [hxy i hi]
    rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn] at hchi
    cases hx : parityOn S x <;> cases hy : parityOn S y <;> simp [hx, hy] at hchi ⊢ <;>
      norm_num at hchi
  have hcov_chi : 𝔼 x, (f x - 𝔼 y, f y) * (chi ℝ S x - 𝔼 y, chi ℝ S y) = fourierCoeff f S := by
    rw [expect_sub_expect_mul_sub_expect_eq_sum]
    simp_rw [fourierCoeff_chi]
    rw [sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS.symm]
    · intro h; exact absurd (mem_filter.2 ⟨mem_univ S, hS.ne_empty⟩) h
  by_cases hnonneg : 0 ≤ fourierCoeff f S
  · refine ⟨S, parityOn S, hSk, hdep_par, ?_⟩
    have hsign : ∀ x, signVal (parityOn S x) = chi ℝ S x := fun x =>
      (chi_eq_signVal_parityOn S x).symm
    simp_rw [hsign]
    rw [hcov_chi, ← abs_of_nonneg hnonneg]
    exact hlt
  · refine ⟨S, fun x => !parityOn S x, hSk, fun x y hxy => congrArg (!·) (hdep_par hxy), ?_⟩
    have hsign : ∀ x, signVal (!parityOn S x) = -chi ℝ S x := fun x => by
      rw [signVal_not, chi_eq_signVal_parityOn]
    have hcov_neg :
        𝔼 x, (f x - 𝔼 y, f y) * (signVal (!parityOn S x) - 𝔼 y, signVal (!parityOn S y)) =
          -fourierCoeff f S := by
      calc 𝔼 x, (f x - 𝔼 y, f y) * (signVal (!parityOn S x) - 𝔼 y, signVal (!parityOn S y))
          = 𝔼 x, -((f x - 𝔼 y, f y) * (chi ℝ S x - 𝔼 y, chi ℝ S y)) := by
              refine expect_congr rfl fun x _ => ?_
              simp only [hsign, expect_neg_distrib]
              ring
        _ = -fourierCoeff f S := by rw [expect_neg_distrib, hcov_chi]
    rw [hcov_neg, ← abs_of_neg (lt_of_not_ge hnonneg)]
    exact hlt

/-- **Characterizations of `(0, k)`-regularity** [O'Donnell, Corollary 6.14][ODonnell2014]:
a real function `f` is `(0, k)`-regular if and only if every restriction of at most `k` coordinates
leaves its mean unchanged, if and only if it has zero covariance with every Boolean `k`-junta. -/
theorem isKWiseFourierRegular_zero_tfae (k : ℕ) (f : (ι → Bool) → ℝ) :
    List.TFAE [
      IsKWiseFourierRegular 0 k f,
      ∀ (J : Finset ι), #J ≤ k → ∀ x, 𝔼 z, f (J.piecewise x z) = 𝔼 y, f y,
      ∀ (J : Finset ι), #J ≤ k → ∀ h : (ι → Bool) → Bool, DependsOn h (J : Set ι) →
        𝔼 x, (f x - 𝔼 y, f y) * (signVal (h x) - 𝔼 y, signVal (h y)) = 0
    ] := by
  tfae_have 1 → 2 := fun hf J hJ x => by
    have h := abs_expect_piecewise_sub_expect_le_of_isKWiseFourierRegular le_rfl hf hJ x
    rw [mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  tfae_have 2 → 1 := fun h => by
    by_contra hf
    obtain ⟨J, x, hJ, hlt⟩ :=
      exists_lt_abs_expect_piecewise_sub_expect_of_not_isKWiseFourierRegular hf
    rw [h J hJ x, sub_self, abs_zero] at hlt
    exact lt_irrefl 0 hlt
  tfae_have 1 → 3 := fun hf J hJ h hh => by
    have h' := abs_expect_sub_expect_mul_sub_expect_signVal_le_of_isKWiseFourierRegular
      le_rfl hf hJ hh
    rw [mul_zero] at h'
    exact abs_nonpos_iff.1 h'
  tfae_have 3 → 1 := fun h => by
    by_contra hf
    obtain ⟨J, g, hJ, hg, hlt⟩ :=
      exists_lt_expect_sub_expect_mul_sub_expect_of_not_isKWiseFourierRegular hf
    rw [h J hJ g hg] at hlt
    exact lt_irrefl 0 hlt
  tfae_finish

/-! ### Boundary witnesses -/

/-- The nonnegativity hypothesis `0 ≤ ε` in Propositions 6.12(1) and 6.13(1) is necessary:
at `k = 0`, the constant `1` is `(-1, 0)`-regular vacuously, yet `|𝔼[1] - 𝔼[1]| = 0 > -1`
and `|Cov[1, 1]| = 0 > -1`. -/
private example :
    IsKWiseFourierRegular (-1) 0 (fun _ : Fin 1 → Bool => (1 : ℝ)) ∧
      ¬ (|(𝔼 _z : Fin 1 → Bool, (1 : ℝ)) - 𝔼 _y : Fin 1 → Bool, (1 : ℝ)| ≤ 2 ^ 0 * (-1 : ℝ)) ∧
      ¬ (|𝔼 _x : Fin 1 → Bool,
          ((1 : ℝ) - 𝔼 _y : Fin 1 → Bool, 1) * ((1 : ℝ) - 𝔼 _y : Fin 1 → Bool, 1)| ≤
        Real.sqrt (2 ^ 0) * (-1 : ℝ)) := by
  refine ⟨fun S hS hk => absurd (Nat.le_zero.1 hk) (card_pos.2 hS).ne', ?_, ?_⟩
  · norm_num [expect_const univ_nonempty]
  · norm_num [expect_const univ_nonempty]

/-- Non-degenerate witness: the 2-bit parity `χ_{0, 1}` is `(0, 1)`-regular without being
`0`-regular (hence non-constant), and every `1`-coordinate restriction preserves its mean `0`. -/
private example :
    IsKWiseFourierRegular 0 1 (chi ℝ ({0, 1} : Finset (Fin 2))) ∧
      ¬ IsFourierRegular 0 (chi ℝ ({0, 1} : Finset (Fin 2))) := by
  refine ⟨fun S _ hk => ?_, not_isFourierRegular_chi (by decide) (by norm_num)⟩
  have hne : ({0, 1} : Finset (Fin 2)) ≠ S := by
    intro h; rw [← h] at hk; norm_num at hk
  rw [fourierCoeff_chi, ite_eq_right hne, abs_zero]

end Cslib.BitString
