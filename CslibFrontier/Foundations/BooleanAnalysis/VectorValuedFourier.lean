/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.InnerProductSpace.Basic
import CslibFrontier.Foundations.BooleanAnalysis.NoiseContraction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector-valued Fourier analysis on the Boolean cube

This module extends the Fourier-analytic framework of Chapters 1–2 from scalar functions
`f : (ι → Bool) → ℝ` to vector-valued functions `f : (ι → Bool) → V`
[O'Donnell, Exercise 2.58][ODonnell2014], distinguishing precisely which results hold in general
real vector spaces, general normed spaces, and inner-product spaces:

* **General real vector spaces (`[AddCommGroup V] [Module ℝ V]`)**: all linear and algebraic
  identities extend verbatim without a norm or inner product:
  * Fourier coefficients `BitString.fourierCoeffV f S = 2⁻ⁿ ∑_x χ_S(x) • f(x)`, Fourier expansion
    `∑_S χ_S(x) • f̂(S) = f(x)` (`BitString.sum_fourierCoeffV_smul_chi`), and uniqueness
    (`BitString.fourierCoeffV_sum_smul_chi`, `BitString.fourierCoeffV_injective`).
  * Coordinate derivatives `BitString.derivativeV`, coordinate expectations
    `BitString.coordExpectV`, coordinate Laplacians `BitString.coordLaplacianV`, and total
    Laplacian `BitString.laplacianV`, together with their Fourier formulas
    (`BitString.fourierCoeffV_derivativeV`, `BitString.fourierCoeffV_coordExpectV`,
    `BitString.fourierCoeffV_coordLaplacianV`, `BitString.fourierCoeffV_laplacianV`).
  * The noise operator `BitString.noiseOpV ρ f x = ∑_P w_ρ(P) • f(x + P)`, its Fourier formula
    `BitString.fourierCoeffV_noiseOpV`, expansion `BitString.noiseOpV_eq_sum`, and semigroup
    property `BitString.noiseOpV_noiseOpV`.
  * Exact agreement with the scalar definitions when `V = ℝ`
    (`BitString.fourierCoeffV_eq_fourierCoeff`, `BitString.derivativeV_eq_derivative`,
    `BitString.coordExpectV_eq_coordExpect`, `BitString.coordLaplacianV_eq_coordLaplacian`,
    `BitString.laplacianV_eq_laplacian`, `BitString.noiseOpV_eq_noiseOp`).
* **General real seminormed spaces (`[SeminormedAddCommGroup V] [NormedSpace ℝ V]`)**: using
  `Cslib.lpNorm p (fun x => ‖f x‖)` for the vector `L^p` norm `(𝔼_x ‖f(x)‖^p)^{1/p}` (which
  inherits monotonicity in `p` and `‖f‖_p ≤ ‖f‖_∞` directly from `Foundations.Analysis.LpNorm`),
  triangle-inequality bounds and `L^p` contraction of `T_ρ` extend:
  * `‖f̂(S)‖ ≤ ‖f‖_1` (`BitString.norm_fourierCoeffV_le_lpNorm_one`) and
    `‖f(x)‖ ≤ ∑_S ‖f̂(S)‖` (`BitString.norm_le_sum_norm_fourierCoeffV`).
  * `‖T_ρ f(x)‖ ≤ T_ρ (‖f‖)(x)` (`BitString.norm_noiseOpV_le`) and `L^p` contraction
    `‖T_ρ f‖_p ≤ ‖f‖_p` for `1 ≤ p` and `|ρ| ≤ 1` (`BitString.lpNorm_noiseOpV_le`).
  * **Obstruction**: Parseval's identity does *not* extend to general normed spaces: on
    `ℝ × ℝ` with the `ℓ^∞` product norm, `f(x) = (1, signVal (x 0))` has `𝔼 ‖f‖² = 1 ≠ 2 = ∑ ‖f̂‖²`
    (`BitString.exists_expect_norm_sq_ne_sum_norm_fourierCoeffV_sq`).
* **Real inner-product spaces (`[SeminormedAddCommGroup V] [InnerProductSpace ℝ V]`)**: all
  `L²` and inner-product identities extend verbatim:
  * **Plancherel & Parseval**: `𝔼 ⟨f(x), g(x)⟩ = ∑_S ⟨f̂(S), ĝ(S)⟩`
    (`BitString.expect_inner_eq_sum_inner_fourierCoeffV`) and `𝔼 ‖f(x)‖² = ∑_S ‖f̂(S)‖²`
    (`BitString.expect_norm_sq_eq_sum_norm_fourierCoeffV_sq`).
  * **Variance**: `𝔼 ‖f(x) - f̂(∅)‖² = ∑_{S ≠ ∅} ‖f̂(S)‖²`
    (`BitString.expect_norm_sub_fourierCoeffV_empty_sq`).
  * **Influences & Poincaré**: `BitString.influenceV i f = ∑_{S ∋ i} ‖f̂(S)‖²`
    (`BitString.influenceV_eq_sum_norm_fourierCoeffV_sq`),
    `BitString.totalInfluenceV f = ∑_S |S| ‖f̂(S)‖² = 𝔼 ⟨f(x), L f(x)⟩`
    (`BitString.totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq`,
    `BitString.expect_inner_laplacianV`), and `Var[f] ≤ I[f]`
    (`BitString.expect_norm_sub_fourierCoeffV_empty_sq_le_totalInfluenceV`).
  * **Noise stability & self-adjointness**: `𝔼 ⟨f, T_ρ g⟩ = 𝔼 ⟨T_ρ f, g⟩`
    (`BitString.expect_inner_noiseOpV_comm`) and
    `BitString.noiseStabilityV ρ f = ∑_S ρ ^ |S| ‖f̂(S)‖²` (`BitString.noiseStabilityV_eq_sum`).

## Main definitions

* `Cslib.BitString.fourierCoeffV`: vector-valued Fourier coefficient `f̂(S) ∈ V`.
* `Cslib.BitString.derivativeV`, `Cslib.BitString.coordExpectV`,
  `Cslib.BitString.coordLaplacianV`, `Cslib.BitString.laplacianV`: coordinate operators on
  `(ι → Bool) → V`.
* `Cslib.BitString.noiseOpV`: noise operator `T_ρ` on `(ι → Bool) → V`.
* `Cslib.BitString.influenceV`, `Cslib.BitString.totalInfluenceV`: coordinate and total influences
  for seminormed-space-valued functions.
* `Cslib.BitString.noiseStabilityV`: noise stability for inner-product-valued functions.

## Main results

* `Cslib.BitString.sum_fourierCoeffV_smul_chi`, `Cslib.BitString.fourierCoeffV_sum_smul_chi`,
  `Cslib.BitString.fourierCoeffV_injective`: Fourier expansion and uniqueness in any real vector
  space.
* `Cslib.BitString.fourierCoeffV_derivativeV`, `Cslib.BitString.fourierCoeffV_coordExpectV`,
  `Cslib.BitString.fourierCoeffV_coordLaplacianV`, `Cslib.BitString.fourierCoeffV_laplacianV`,
  `Cslib.BitString.fourierCoeffV_noiseOpV`, `Cslib.BitString.noiseOpV_noiseOpV`: Fourier action of
  operators in any real vector space.
* `Cslib.BitString.norm_fourierCoeffV_le_lpNorm_one`,
  `Cslib.BitString.norm_le_sum_norm_fourierCoeffV`, `Cslib.BitString.norm_noiseOpV_le`,
  `Cslib.BitString.lpNorm_noiseOpV_le`,
  `Cslib.BitString.exists_expect_norm_sq_ne_sum_norm_fourierCoeffV_sq`: normed-space bounds,
  `L^p` noise contraction, and Parseval counterexample in `ℓ^∞(ℝ²)`.
* `Cslib.BitString.expect_inner_eq_sum_inner_fourierCoeffV`,
  `Cslib.BitString.expect_norm_sq_eq_sum_norm_fourierCoeffV_sq`,
  `Cslib.BitString.expect_norm_sub_fourierCoeffV_empty_sq`,
  `Cslib.BitString.influenceV_eq_sum_norm_fourierCoeffV_sq`,
  `Cslib.BitString.totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq`,
  `Cslib.BitString.expect_inner_laplacianV`,
  `Cslib.BitString.expect_norm_sub_fourierCoeffV_empty_sq_le_totalInfluenceV`,
  `Cslib.BitString.expect_inner_noiseOpV_comm`, `Cslib.BitString.noiseStabilityV_eq_sum`:
  Plancherel, Parseval, variance, influences, Poincaré inequality, and noise stability in any
  real inner-product space.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.6, Exercise 2.58, p. 67.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section PointwiseOperators

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- The vector-valued coordinate derivative `D_i f(x) = (f(x^{i↦0}) - f(x^{i↦1})) / 2`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def derivativeV (i : ι) (f : (ι → Bool) → V) (x : ι → Bool) : V :=
  (2 : ℝ)⁻¹ • (f (update x i false) - f (update x i true))

/-- The vector-valued coordinate expectation `E_i f(x) = (f(x^{i↦0}) + f(x^{i↦1})) / 2`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def coordExpectV (i : ι) (f : (ι → Bool) → V) (x : ι → Bool) : V :=
  (2 : ℝ)⁻¹ • (f (update x i false) + f (update x i true))

/-- The vector-valued coordinate Laplacian `L_i f(x) = f(x) - E_i f(x)`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def coordLaplacianV (i : ι) (f : (ι → Bool) → V) (x : ι → Bool) : V :=
  f x - coordExpectV i f x

/-- Coordinate derivative of a vector-valued character `x ↦ χ_S(x) • v`. -/
theorem derivativeV_smul_chi (i : ι) (S : Finset ι) (v : V) (x : ι → Bool) :
    derivativeV i (fun y => chi ℝ S y • v) x =
      if i ∈ S then chi ℝ (S.erase i) x • v else 0 := by
  simp only [derivativeV, ← sub_smul, smul_smul]
  have h := derivative_chi (ι := ι) i S x
  simp only [derivative, div_eq_inv_mul] at h
  rw [h]
  split_ifs <;> simp

/-- **The vector-valued coordinate Laplacian is `χ_{i}` times the derivative**:
`L_i f(x) = χ_{i}(x) • D_i f(x)` [O'Donnell, Proposition 2.26 and Exercise 2.58][ODonnell2014]. -/
theorem coordLaplacianV_eq_chi_smul_derivativeV (i : ι) (f : (ι → Bool) → V) (x : ι → Bool) :
    coordLaplacianV i f x = chi ℝ {i} x • derivativeV i f x := by
  simp only [coordLaplacianV, coordExpectV, derivativeV, chi_singleton]
  cases hx : x i
  · rw [show update x i false = x from update_eq_self_iff.2 hx.symm, signVal_false, one_smul]
    module
  · rw [show update x i true = x from update_eq_self_iff.2 hx.symm, signVal_true]
    module

/-- When `V = ℝ`, `derivativeV` agrees with `derivative`. -/
theorem derivativeV_eq_derivative (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    derivativeV i f x = derivative i f x := by
  simp [derivativeV, derivative, div_eq_inv_mul]

/-- When `V = ℝ`, `coordExpectV` agrees with `coordExpect`. -/
theorem coordExpectV_eq_coordExpect (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordExpectV i f x = coordExpect i f x := by
  simp [coordExpectV, coordExpect, div_eq_inv_mul]

/-- When `V = ℝ`, `coordLaplacianV` agrees with `coordLaplacian`. -/
theorem coordLaplacianV_eq_coordLaplacian (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordLaplacianV i f x = coordLaplacian i f x := by
  simp [coordLaplacianV, coordLaplacian, coordExpectV_eq_coordExpect]

end PointwiseOperators

section VectorSpace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- The **vector-valued Fourier coefficient** `f̂(S) = 𝔼_x [χ_S(x) • f(x)] ∈ V` of
`f : (ι → Bool) → V` [O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def fourierCoeffV (f : (ι → Bool) → V) (S : Finset ι) : V :=
  ((Fintype.card (ι → Bool) : ℝ)⁻¹) • ∑ x : ι → Bool, chi ℝ S x • f x

/-- The vector-valued total Laplacian `L f(x) = ∑_i L_i f(x)`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def laplacianV (f : (ι → Bool) → V) (x : ι → Bool) : V :=
  ∑ i : ι, coordLaplacianV i f x

/-- The vector-valued noise operator `T_ρ f(x) = ∑_P w_{(1 - ρ)/2}(P) • f(x + P)`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def noiseOpV (ρ : ℝ) (f : (ι → Bool) → V) (x : ι → Bool) : V :=
  ∑ P : ι → Bool, bernoulliWeight ((1 - ρ) / 2) P • f (x + P)

/-- `fourierCoeffV` at `∅` is the uniform average of `f`. -/
theorem fourierCoeffV_empty (f : (ι → Bool) → V) :
    fourierCoeffV f ∅ = ((Fintype.card (ι → Bool) : ℝ)⁻¹) • ∑ x : ι → Bool, f x := by
  simp [fourierCoeffV]

/-- `fourierCoeffV` is additive in `f`. -/
theorem fourierCoeffV_add (f g : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (fun x => f x + g x) S = fourierCoeffV f S + fourierCoeffV g S := by
  simp only [fourierCoeffV, smul_add, sum_add_distrib]

/-- `fourierCoeffV` respects subtraction in `f`. -/
theorem fourierCoeffV_sub (f g : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (fun x => f x - g x) S = fourierCoeffV f S - fourierCoeffV g S := by
  simp only [fourierCoeffV, smul_sub, sum_sub_distrib]

/-- `fourierCoeffV` is homogeneous in real scalars. -/
theorem fourierCoeffV_smul (c : ℝ) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (fun x => c • f x) S = c • fourierCoeffV f S := by
  rw [fourierCoeffV, fourierCoeffV, smul_comm]
  congr 1
  rw [smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

/-- `fourierCoeffV` commutes with finite sums of functions. -/
theorem fourierCoeffV_sum {α : Type*} (s : Finset α) (f : α → (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (fun x => ∑ a ∈ s, f a x) S = ∑ a ∈ s, fourierCoeffV (f a) S := by
  simp only [fourierCoeffV, smul_sum]
  rw [sum_comm]

/-- Multiplying by `χ_T` shifts Fourier coefficients by symmetric difference with `T`. -/
theorem fourierCoeffV_chi_smul (T : Finset ι) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (fun x => chi ℝ T x • f x) S = fourierCoeffV f (symmDiff T S) := by
  simp only [fourierCoeffV, smul_smul, mul_comm (chi ℝ S _), chi_mul_chi]

/-- The Fourier coefficient of `x ↦ χ_S(x) • v` is `v` at `S` and `0` elsewhere. -/
@[simp]
theorem fourierCoeffV_smul_chi (S T : Finset ι) (v : V) :
    fourierCoeffV (fun x => chi ℝ S x • v) T = if S = T then v else 0 := by
  simp only [fourierCoeffV, smul_smul, ← sum_smul, mul_comm (chi ℝ T _), chi_mul_chi, sum_chi,
    ← bot_eq_empty, symmDiff_eq_bot, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  split_ifs
  · rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · simp

/-- **Vector-valued Fourier expansion** [O'Donnell, Exercise 2.58][ODonnell2014]: every
`f : (ι → Bool) → V` equals `∑_S χ_S(x) • f̂(S)`. -/
theorem sum_fourierCoeffV_smul_chi (f : (ι → Bool) → V) (x : ι → Bool) :
    ∑ S : Finset ι, chi ℝ S x • fourierCoeffV f S = f x := by
  simp only [fourierCoeffV, smul_comm (chi ℝ _ x)]
  rw [← smul_sum]
  have hswap : (∑ S : Finset ι, chi ℝ S x • ∑ y : ι → Bool, chi ℝ S y • f y) =
      ∑ y : ι → Bool, ∑ S : Finset ι, (chi ℝ S x * chi ℝ S y) • f y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [smul_sum, smul_smul]
  rw [hswap]
  have hinner (y : ι → Bool) :
      ∑ S : Finset ι, (chi ℝ S x * chi ℝ S y) • f y =
        if x = y then ((2 : ℝ) ^ Fintype.card ι) • f y else 0 := by
    rw [← sum_smul, sum_chi_mul_chi]
    split_ifs <;> simp
  simp_rw [hinner]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, inv_smul_smul₀ (pow_ne_zero _ (two_ne_zero (α := ℝ)))]

/-- **Uniqueness of vector-valued Fourier coefficients**: the Fourier coefficients of
`x ↦ ∑_S χ_S(x) • c(S)` recover `c`. -/
theorem fourierCoeffV_sum_smul_chi (c : Finset ι → V) (T : Finset ι) :
    fourierCoeffV (fun x => ∑ S : Finset ι, chi ℝ S x • c S) T = c T := by
  rw [fourierCoeffV_sum]
  simp

/-- A vector-valued function on the Boolean cube is uniquely determined by its Fourier
coefficients. -/
theorem fourierCoeffV_injective : Function.Injective (fourierCoeffV (ι := ι) (V := V)) := by
  intro f g h
  funext x
  rw [← sum_fourierCoeffV_smul_chi f x, ← sum_fourierCoeffV_smul_chi g x, h]

/-- `fourierCoeffV` of a constant function `x ↦ v` is `v` at `∅` and `0` elsewhere. -/
theorem fourierCoeffV_const (v : V) (S : Finset ι) :
    fourierCoeffV (fun _ => v) S = if S = ∅ then v else 0 := by
  simpa [eq_comm] using fourierCoeffV_smul_chi (ι := ι) ∅ S v

/-- **Fourier coefficients of a vector-valued derivative**: `D_i f` removes `i` from sets
containing `i` and kills sets avoiding `i` [O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem fourierCoeffV_derivativeV (i : ι) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (derivativeV i f) S = if i ∈ S then 0 else fourierCoeffV f (insert i S) := by
  have hexp : derivativeV i f = fun x =>
      ∑ T : Finset ι, chi ℝ T x • (if i ∈ T then 0 else fourierCoeffV f (insert i T)) := by
    funext x
    conv_lhs => rw [show f = fun y => ∑ T : Finset ι, chi ℝ T y • fourierCoeffV f T from
      funext fun y => (sum_fourierCoeffV_smul_chi f y).symm]
    simp only [derivativeV, ← sum_sub_distrib, smul_sum]
    have hstep :
        (∑ T : Finset ι, (2 : ℝ)⁻¹ • (chi ℝ T (update x i false) • fourierCoeffV f T -
            chi ℝ T (update x i true) • fourierCoeffV f T)) =
          ∑ T : Finset ι with i ∈ T, chi ℝ (T.erase i) x • fourierCoeffV f T := by
      rw [sum_filter]
      refine sum_congr rfl fun T _ => ?_
      simpa [derivativeV] using derivativeV_smul_chi i T (fourierCoeffV f T) x
    rw [hstep, sum_filter_mem_eq_sum_filter_notMem, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : i ∈ T <;> simp [hT]
  rw [hexp, fourierCoeffV_sum_smul_chi]

/-- **Fourier coefficients of `L_i f`**: keeps sets containing `i` and kills sets avoiding `i`. -/
theorem fourierCoeffV_coordLaplacianV (i : ι) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (coordLaplacianV i f) S = if i ∈ S then fourierCoeffV f S else 0 := by
  rw [show coordLaplacianV i f = fun x => chi ℝ {i} x • derivativeV i f x from
      funext (coordLaplacianV_eq_chi_smul_derivativeV i f),
    fourierCoeffV_chi_smul, fourierCoeffV_derivativeV]
  by_cases hi : i ∈ S
  · have hmem : i ∉ symmDiff {i} S := by simp [mem_symmDiff, hi]
    have hins : insert i (symmDiff {i} S) = S := by
      ext j
      by_cases hji : j = i <;> simp [hji, hi, mem_symmDiff]
    simp [hi, hmem, hins]
  · have hmem : i ∈ symmDiff {i} S := by simp [mem_symmDiff, hi]
    simp [hi, hmem]

/-- **Fourier coefficients of `E_i f`**: keeps sets avoiding `i` and kills sets containing `i`. -/
theorem fourierCoeffV_coordExpectV (i : ι) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (coordExpectV i f) S = if i ∈ S then 0 else fourierCoeffV f S := by
  have h : coordExpectV i f = fun x => f x - coordLaplacianV i f x := funext fun x => by
    simp [coordLaplacianV]
  rw [h, fourierCoeffV_sub, fourierCoeffV_coordLaplacianV]
  split_ifs <;> simp

/-- **Fourier coefficients of the total Laplacian**: `(L f)^(S) = |S| • f̂(S)`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem fourierCoeffV_laplacianV (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (laplacianV f) S = (#S : ℝ) • fourierCoeffV f S := by
  rw [show laplacianV f = fun x => ∑ i : ι, coordLaplacianV i f x from rfl, fourierCoeffV_sum]
  simp only [fourierCoeffV_coordLaplacianV, sum_ite_mem, univ_inter, sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ]

/-- **Fourier coefficients of `T_ρ f`**: `(T_ρ f)^(S) = ρ ^ |S| • f̂(S)`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem fourierCoeffV_noiseOpV (ρ : ℝ) (f : (ι → Bool) → V) (S : Finset ι) :
    fourierCoeffV (noiseOpV ρ f) S = ρ ^ #S • fourierCoeffV f S := by
  have hchi (T : Finset ι) (x : ι → Bool) :
      noiseOpV ρ (fun y => chi ℝ T y • fourierCoeffV f T) x =
        (ρ ^ #T * chi ℝ T x) • fourierCoeffV f T := by
    simp only [noiseOpV, smul_smul, ← sum_smul]
    rw [show ∑ P : ι → Bool, bernoulliWeight ((1 - ρ) / 2) P * chi ℝ T (x + P) =
        ρ ^ #T * chi ℝ T x from by simpa [noiseOp, bernoulliAverage] using noiseOp_chi ρ T x]
  have hexp : noiseOpV ρ f = fun x =>
      ∑ T : Finset ι, chi ℝ T x • (ρ ^ #T • fourierCoeffV f T) := by
    funext x
    conv_lhs => rw [show f = fun y => ∑ T : Finset ι, chi ℝ T y • fourierCoeffV f T from
      funext fun y => (sum_fourierCoeffV_smul_chi f y).symm]
    simp only [noiseOpV, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    simpa [noiseOpV, smul_smul, mul_comm] using hchi T x
  rw [hexp, fourierCoeffV_sum_smul_chi]

/-- **Fourier expansion of `T_ρ f`**: `T_ρ f(x) = ∑_S (ρ ^ |S| * χ_S(x)) • f̂(S)`. -/
theorem noiseOpV_eq_sum (ρ : ℝ) (f : (ι → Bool) → V) (x : ι → Bool) :
    noiseOpV ρ f x = ∑ S : Finset ι, (ρ ^ #S * chi ℝ S x) • fourierCoeffV f S := by
  rw [← sum_fourierCoeffV_smul_chi (noiseOpV ρ f) x]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffV_noiseOpV, smul_smul, mul_comm]

/-- **Semigroup property of `T_ρ`**: `T_ρ (T_σ f) = T_{ρ σ} f` in any real vector space. -/
theorem noiseOpV_noiseOpV (ρ σ : ℝ) (f : (ι → Bool) → V) :
    noiseOpV ρ (noiseOpV σ f) = noiseOpV (ρ * σ) f := by
  apply fourierCoeffV_injective
  funext S
  rw [fourierCoeffV_noiseOpV, fourierCoeffV_noiseOpV, fourierCoeffV_noiseOpV, smul_smul, mul_pow]

/-! ### Agreement with the scalar `V = ℝ` definitions -/

/-- When `V = ℝ`, `fourierCoeffV` agrees with `fourierCoeff`. -/
theorem fourierCoeffV_eq_fourierCoeff (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeffV f S = fourierCoeff f S := by
  simp only [fourierCoeffV, fourierCoeff, Fintype.expect_eq_sum_div_card, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- When `V = ℝ`, `laplacianV` agrees with `laplacian`. -/
theorem laplacianV_eq_laplacian (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    laplacianV f x = laplacian f x := by
  simp [laplacianV, laplacian, coordLaplacianV_eq_coordLaplacian]

/-- When `V = ℝ`, `noiseOpV` agrees with `noiseOp`. -/
theorem noiseOpV_eq_noiseOp (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    noiseOpV ρ f x = noiseOp ρ f x := by
  simp [noiseOpV, noiseOp, bernoulliAverage]

end VectorSpace

section NormedSpace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Vector-valued `L^∞`–`L^1` Fourier bound**: `‖f̂(S)‖_V ≤ ‖f‖_1 = 𝔼_x ‖f(x)‖_V`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem norm_fourierCoeffV_le_lpNorm_one (f : (ι → Bool) → V) (S : Finset ι) :
    ‖fourierCoeffV f S‖ ≤ lpNorm 1 (fun x => ‖f x‖) := by
  rw [lpNorm_one, fourierCoeffV, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_chi, one_mul, abs_norm]

/-- **Spectral norm upper bound**: `‖f(x)‖_V ≤ ∑_S ‖f̂(S)‖_V` in any seminormed real space
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem norm_le_sum_norm_fourierCoeffV (f : (ι → Bool) → V) (x : ι → Bool) :
    ‖f x‖ ≤ ∑ S : Finset ι, ‖fourierCoeffV f S‖ := by
  rw [← sum_fourierCoeffV_smul_chi f x]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_chi, one_mul]

/-- **Pointwise triangle inequality for `T_ρ`**: `‖T_ρ f(x)‖_V ≤ T_ρ (‖f‖_V)(x)` for `|ρ| ≤ 1`
[O'Donnell, Exercises 2.34 and 2.58][ODonnell2014]. -/
theorem norm_noiseOpV_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → V)
    (x : ι → Bool) : ‖noiseOpV ρ f x‖ ≤ noiseOp ρ (fun y => ‖f y‖) x := by
  rw [noiseOpV, noiseOp, bernoulliAverage]
  refine (norm_sum_le _ _).trans (sum_le_sum fun P _ => ?_)
  have hw : 0 ≤ bernoulliWeight ((1 - ρ) / 2) P :=
    prod_nonneg fun i _ => by split_ifs <;> linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]

/-- **Vector-valued `L^p` contraction of `T_ρ`**: for `1 ≤ p` and `|ρ| ≤ 1`,
`‖T_ρ f‖_p ≤ ‖f‖_p` in any seminormed real space [O'Donnell, Exercises 2.33 and 2.58][ODonnell2014].
-/
theorem lpNorm_noiseOpV_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → V) :
    lpNorm p (fun x => ‖noiseOpV ρ f x‖) ≤ lpNorm p (fun x => ‖f x‖) := by
  have hp0 : 0 < p := by linarith
  have h1 : lpNorm p (fun x => ‖noiseOpV ρ f x‖) ≤ lpNorm p (noiseOp ρ (fun y => ‖f y‖)) := by
    refine Real.rpow_le_rpow (expect_abs_rpow_nonneg _ _) ?_ (inv_nonneg.2 hp0.le)
    refine expect_le_expect fun x _ => ?_
    rw [abs_norm, abs_of_nonneg (noiseOp_nonneg hρ0 hρ1 (fun y => norm_nonneg (f y)) x)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_noiseOpV_le hρ0 hρ1 f x) hp0.le
  exact h1.trans (lpNorm_noiseOp_le hp hρ0 hρ1 (fun y => ‖f y‖))

/-- **Obstruction to Parseval in general normed spaces** [O'Donnell, Exercise 2.58][ODonnell2014]:
on `ℝ × ℝ` equipped with the `ℓ^∞` product norm `‖(a, b)‖ = max |a| |b|`, the 1-bit function
`f(x) = (1, signVal (x 0))` satisfies `𝔼_x ‖f(x)‖² = 1 ≠ 2 = ∑_S ‖f̂(S)‖²`. -/
theorem exists_expect_norm_sq_ne_sum_norm_fourierCoeffV_sq :
    ∃ f : BitString 1 → ℝ × ℝ,
      (𝔼 x : BitString 1, ‖f x‖ ^ 2) ≠ ∑ S : Finset (Fin 1), ‖fourierCoeffV f S‖ ^ 2 := by
  let f : BitString 1 → ℝ × ℝ := fun x => (1, signVal (x 0))
  refine ⟨f, ?_⟩
  have hlhs : (𝔼 x : BitString 1, ‖f x‖ ^ 2) = 1 := by
    have hnorm (x : BitString 1) : ‖f x‖ = 1 := by
      simp [f, Prod.norm_def, abs_signVal]
    simp [hnorm]
  have hf_eq : f = fun x => chi ℝ (∅ : Finset (Fin 1)) x • ((1, 0) : ℝ × ℝ) +
      chi ℝ ({0} : Finset (Fin 1)) x • ((0, 1) : ℝ × ℝ) := by
    funext x
    ext <;> simp [f, chi_singleton]
  have hfc (S : Finset (Fin 1)) :
      fourierCoeffV f S = (if ∅ = S then ((1, 0) : ℝ × ℝ) else 0) +
        (if {0} = S then ((0, 1) : ℝ × ℝ) else 0) := by
    rw [hf_eq, fourierCoeffV_add, fourierCoeffV_smul_chi, fourierCoeffV_smul_chi]
  have hrhs : ∑ S : Finset (Fin 1), ‖fourierCoeffV f S‖ ^ 2 = 2 := by
    have huniv : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
    rw [huniv, sum_pair hne, hfc ∅, hfc {0}]
    simp only [↓reduceIte, hne, hne.symm, add_zero, zero_add, Prod.norm_def, Real.norm_eq_abs,
      abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- Vector-valued coordinate influence `Inf_i[f] = 𝔼_x ‖D_i f(x)‖_V²` in any seminormed real
vector space [O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def influenceV (i : ι) (f : (ι → Bool) → V) : ℝ :=
  𝔼 x : ι → Bool, ‖derivativeV i f x‖ ^ 2

/-- Vector-valued total influence `I[f] = ∑_i Inf_i[f]` in any seminormed real vector space
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def totalInfluenceV (f : (ι → Bool) → V) : ℝ :=
  ∑ i : ι, influenceV i f

/-- When `V = ℝ`, `influenceV` agrees with `influence`. -/
theorem influenceV_eq_influence (i : ι) (f : (ι → Bool) → ℝ) :
    influenceV i f = influence i f := by
  simp [influenceV, influence, derivativeV_eq_derivative, Real.norm_eq_abs, sq_abs]

/-- When `V = ℝ`, `totalInfluenceV` agrees with `totalInfluence`. -/
theorem totalInfluenceV_eq_totalInfluence (f : (ι → Bool) → ℝ) :
    totalInfluenceV f = totalInfluence f := by
  simp [totalInfluenceV, totalInfluence, influenceV_eq_influence]

end NormedSpace

section InnerProductSpace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- Vector-valued noise stability `Stab_ρ[f] = 𝔼_x ⟨f(x), T_ρ f(x)⟩_V`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
@[expose] noncomputable def noiseStabilityV (ρ : ℝ) (f : (ι → Bool) → V) : ℝ :=
  𝔼 x : ι → Bool, inner ℝ (f x) (noiseOpV ρ f x)

/-- **Vector-valued Plancherel identity** [O'Donnell, Exercise 2.58][ODonnell2014]:
`𝔼_x ⟨f(x), g(x)⟩_V = ∑_S ⟨f̂(S), ĝ(S)⟩_V`. -/
theorem expect_inner_eq_sum_inner_fourierCoeffV (f g : (ι → Bool) → V) :
    𝔼 x : ι → Bool, inner ℝ (f x) (g x) =
      ∑ S : Finset ι, inner ℝ (fourierCoeffV f S) (fourierCoeffV g S) := by
  have hexp (x : ι → Bool) :
      inner ℝ (f x) (g x) =
        ∑ S : Finset ι, ∑ T : Finset ι,
          (chi ℝ S x * chi ℝ T x) * inner ℝ (fourierCoeffV f S) (fourierCoeffV g T) := by
    conv_lhs => rw [← sum_fourierCoeffV_smul_chi f x, ← sum_fourierCoeffV_smul_chi g x]
    rw [sum_inner]
    refine sum_congr rfl fun S _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hexp, expect_sum_comm, ← expect_mul, expect_chi_mul_chi]
  simp

/-- **Vector-valued Parseval identity** [O'Donnell, Exercise 2.58][ODonnell2014]:
`𝔼_x ‖f(x)‖_V² = ∑_S ‖f̂(S)‖_V²`. -/
theorem expect_norm_sq_eq_sum_norm_fourierCoeffV_sq (f : (ι → Bool) → V) :
    𝔼 x : ι → Bool, ‖f x‖ ^ 2 = ∑ S : Finset ι, ‖fourierCoeffV f S‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using expect_inner_eq_sum_inner_fourierCoeffV f f

/-- **Vector-valued variance formula** [O'Donnell, Exercise 2.58][ODonnell2014]:
`𝔼_x ‖f(x) - f̂(∅)‖_V² = ∑_{S ≠ ∅} ‖f̂(S)‖_V²`. -/
theorem expect_norm_sub_fourierCoeffV_empty_sq (f : (ι → Bool) → V) :
    𝔼 x : ι → Bool, ‖f x - fourierCoeffV f ∅‖ ^ 2 =
      ∑ S : Finset ι with S ≠ ∅, ‖fourierCoeffV f S‖ ^ 2 := by
  rw [expect_norm_sq_eq_sum_norm_fourierCoeffV_sq (fun x => f x - fourierCoeffV f ∅), sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffV_sub, fourierCoeffV_const]
  by_cases h : S = ∅ <;> simp [h]

/-- **Spectral formula for vector-valued influence** [O'Donnell, Exercise 2.58][ODonnell2014]:
`Inf_i[f] = ∑_{S ∋ i} ‖f̂(S)‖_V²`. -/
theorem influenceV_eq_sum_norm_fourierCoeffV_sq (i : ι) (f : (ι → Bool) → V) :
    influenceV i f = ∑ S : Finset ι with i ∈ S, ‖fourierCoeffV f S‖ ^ 2 := by
  rw [influenceV, expect_norm_sq_eq_sum_norm_fourierCoeffV_sq,
    sum_filter_mem_eq_sum_filter_notMem, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [fourierCoeffV_derivativeV]
  split_ifs <;> simp

/-- **Spectral formula for vector-valued total influence** [O'Donnell, Exercise 2.58][ODonnell2014]:
`I[f] = ∑_S |S| · ‖f̂(S)‖_V²`. -/
theorem totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq (f : (ι → Bool) → V) :
    totalInfluenceV f = ∑ S : Finset ι, (#S : ℝ) * ‖fourierCoeffV f S‖ ^ 2 := by
  simp only [totalInfluenceV, influenceV_eq_sum_norm_fourierCoeffV_sq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp [sum_ite_mem]

/-- **Vector-valued Laplacian–influence identity**: `𝔼_x ⟨f(x), L f(x)⟩_V = I[f]`
[O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem expect_inner_laplacianV (f : (ι → Bool) → V) :
    𝔼 x : ι → Bool, inner ℝ (f x) (laplacianV f x) = totalInfluenceV f := by
  rw [expect_inner_eq_sum_inner_fourierCoeffV,
    totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffV_laplacianV, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **Vector-valued Poincaré inequality** [O'Donnell, Exercise 2.58][ODonnell2014]:
`Var[f] = 𝔼_x ‖f(x) - f̂(∅)‖_V² ≤ I[f]`. -/
theorem expect_norm_sub_fourierCoeffV_empty_sq_le_totalInfluenceV (f : (ι → Bool) → V) :
    𝔼 x : ι → Bool, ‖f x - fourierCoeffV f ∅‖ ^ 2 ≤ totalInfluenceV f := by
  rw [expect_norm_sub_fourierCoeffV_empty_sq, totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq,
    sum_filter]
  refine sum_le_sum fun S _ => ?_
  split_ifs with h
  · exact le_mul_of_one_le_left (sq_nonneg _)
      (Nat.one_le_cast.2 (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 h)))
  · positivity

/-- **Self-adjointness of `T_ρ`** in a real inner-product space:
`𝔼_x ⟨f(x), T_ρ g(x)⟩_V = 𝔼_x ⟨T_ρ f(x), g(x)⟩_V` [O'Donnell, Exercise 2.58][ODonnell2014]. -/
theorem expect_inner_noiseOpV_comm (ρ : ℝ) (f g : (ι → Bool) → V) :
    𝔼 x : ι → Bool, inner ℝ (f x) (noiseOpV ρ g x) =
      𝔼 x : ι → Bool, inner ℝ (noiseOpV ρ f x) (g x) := by
  rw [expect_inner_eq_sum_inner_fourierCoeffV, expect_inner_eq_sum_inner_fourierCoeffV]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffV_noiseOpV, fourierCoeffV_noiseOpV, real_inner_smul_left, real_inner_smul_right]

/-- **Spectral formula for vector-valued noise stability** [O'Donnell, Exercise 2.58][ODonnell2014]:
`Stab_ρ[f] = ∑_S ρ ^ |S| · ‖f̂(S)‖_V²`. -/
theorem noiseStabilityV_eq_sum (ρ : ℝ) (f : (ι → Bool) → V) :
    noiseStabilityV ρ f = ∑ S : Finset ι, ρ ^ #S * ‖fourierCoeffV f S‖ ^ 2 := by
  rw [noiseStabilityV, expect_inner_eq_sum_inner_fourierCoeffV]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffV_noiseOpV, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- When `V = ℝ`, `noiseStabilityV` agrees with `noiseStability`. -/
theorem noiseStabilityV_eq_noiseStability (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStabilityV ρ f = noiseStability ρ f := by
  simp only [noiseStabilityV, noiseStability, RCLike.inner_apply, conj_trivial, noiseOpV_eq_noiseOp]
  exact expect_congr rfl fun x _ => mul_comm _ _

end InnerProductSpace

end Cslib.BitString
