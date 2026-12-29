/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Probability.BitString.Density
public import CslibFrontier.Probability.Fooling
public import Cslib.Probability.PMF

/-!
# Regularity of probability densities and `k`-wise independence

For a probability distribution `X` on the cube `ι → Bool`, the Fourier coefficients of its density
`BitString.density X` are its biases `BitString.bias X` (`BitString.fourierCoeff_density`). Thus
`X` is `ε`-biased exactly when its density is `ε`-regular
(`BitString.isSmallBias_iff_isFourierRegular_density`) [O'Donnell, Definition 6.5][ODonnell2014],
and `k`-wise `ε`-biased exactly when its density is `(ε, k)`-regular
(`BitString.isKWiseSmallBias_iff_isKWiseFourierRegular_density`)
[O'Donnell, Definition 6.11][ODonnell2014]. In particular, the uniform distribution is the unique
`0`-biased distribution on the cube (`BitString.isSmallBias_zero_iff`)
[O'Donnell, Example 6.6][ODonnell2014].

Specializing the `(0, k)`-regularity equivalence (`BitString.isKWiseFourierRegular_zero_tfae`) to
`density X` yields the probability-density form of [O'Donnell, Corollary 6.14][ODonnell2014]: `X`
is `k`-wise independent if and only if every restriction of `density X` to at most `k` coordinates
retains mean `1`, if and only if `X` matches the uniform expectation of every Boolean `k`-junta
(`BitString.isKWiseIndependent_tfae`).

## Main results

* `Cslib.BitString.isSmallBias_iff_isFourierRegular_density`: `ε`-bias as `ε`-regularity of the
  density (Definition 6.5).
* `Cslib.BitString.isKWiseSmallBias_iff_isKWiseFourierRegular_density`: `(ε, k)`-wise bias as
  `(ε, k)`-regularity of the density (Definition 6.11).
* `Cslib.BitString.isSmallBias_zero_iff`: the uniform distribution is the unique `0`-biased
  distribution (Example 6.6).
* `Cslib.BitString.isKWiseIndependent_tfae`: three-way characterization of `k`-wise independent
  distributions (Corollary 6.14).

## Usage

Open `Cslib.BitString`. Given `X : PMF (ι → Bool)`, its density is `density X` from
`CslibFrontier.Probability.BitString.Density`, with uniform expectation `1` (`expect_density`).
Apply `isKWiseIndependent_tfae` via `.out i j` to pass between `IsKWiseIndependent k X`,
restricted-density mean invariance, and exact fooling of Boolean `k`-juntas
(`DependsOn h (J : Set ι)` with `#J ≤ k`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Small bias as Fourier regularity of the density** [O'Donnell, Definition 6.5][ODonnell2014]:
a distribution `X` on the cube is `ε`-biased if and only if its density is `ε`-regular. -/
theorem isSmallBias_iff_isFourierRegular_density {ε : ℝ} {X : PMF (ι → Bool)} :
    IsSmallBias ε X ↔ IsFourierRegular ε (density X) := by
  simp only [IsSmallBias, IsFourierRegular, fourierCoeff_density]

/-- **`k`-wise small bias as `(ε, k)`-regularity of the density**
[O'Donnell, Definition 6.11][ODonnell2014]: a distribution `X` on the cube is `k`-wise `ε`-biased
if and only if its density is `(ε, k)`-regular. -/
theorem isKWiseSmallBias_iff_isKWiseFourierRegular_density {k : ℕ} {ε : ℝ} {X : PMF (ι → Bool)} :
    IsKWiseSmallBias k ε X ↔ IsKWiseFourierRegular ε k (density X) := by
  simp only [IsKWiseSmallBias, IsKWiseFourierRegular, fourierCoeff_density]

/-- **The uniform distribution is the unique `0`-biased distribution**
[O'Donnell, Example 6.6][ODonnell2014]. -/
theorem isSmallBias_zero_iff {X : PMF (ι → Bool)} :
    IsSmallBias 0 X ↔ X = PMF.uniformOfFintype (ι → Bool) := by
  constructor
  · intro hX
    rw [isSmallBias_iff_isFourierRegular_density, isFourierRegular_zero_iff] at hX
    obtain ⟨c, hc⟩ := hX
    have hc1 : c = 1 := by
      have h1 := expect_density X
      rw [hc, expect_const univ_nonempty] at h1
      exact h1
    refine density_injective (funext fun x => ?_)
    rw [hc, hc1, density_apply, PMF.uniformOfFintype_apply]
    simp
  · rintro rfl
    exact isSmallBias_uniformOfFintype

/-- The covariance of `density X` with `g` is the expectation difference `𝔼_{x ∼ X}[g x] - 𝔼[g]`. -/
private theorem expect_density_sub_mul_sub_expect (X : PMF (ι → Bool)) (g : (ι → Bool) → ℝ) :
    𝔼 x, (density X x - 𝔼 y, density X y) * (g x - 𝔼 y, g y) =
      (∑ x, (X x).toReal * g x) - 𝔼 x, g x := by
  rw [expect_density, sum_toReal_mul_eq_expect_density_mul]
  have h1 : ∀ x, (density X x - 1) * (g x - 𝔼 y, g y) =
      density X x * g x - density X x * (𝔼 y, g y) - g x + 𝔼 y, g y := fun x => by ring
  simp_rw [h1]
  rw [expect_add_distrib, expect_sub_distrib, expect_sub_distrib, ← expect_mul, expect_density,
    one_mul, expect_const univ_nonempty]
  ring

/-- **Characterizations of `k`-wise independence** [O'Donnell, Corollary 6.14][ODonnell2014]:
a distribution `X` on the cube is `k`-wise independent if and only if every restriction of its
density to at most `k` coordinates has mean `1`, if and only if `X` gives every Boolean `k`-junta
its uniform expectation. -/
theorem isKWiseIndependent_tfae (k : ℕ) (X : PMF (ι → Bool)) :
    List.TFAE [
      IsKWiseIndependent k X,
      ∀ (J : Finset ι), #J ≤ k → ∀ x, 𝔼 z, density X (J.piecewise x z) = 1,
      ∀ (J : Finset ι), #J ≤ k → ∀ h : (ι → Bool) → Bool, DependsOn h (J : Set ι) →
        ∑ x, (X x).toReal * signVal (h x) = 𝔼 x, signVal (h x)
    ] := by
  have h := isKWiseFourierRegular_zero_tfae k (density X)
  have h12 : IsKWiseIndependent k X ↔ IsKWiseFourierRegular 0 k (density X) :=
    isKWiseSmallBias_iff_isKWiseFourierRegular_density
  have h_12 : IsKWiseFourierRegular 0 k (density X) ↔
      ∀ (J : Finset ι), #J ≤ k → ∀ x, 𝔼 z, density X (J.piecewise x z) = 𝔼 y, density X y :=
    h.out 1 2
  have h_13 : IsKWiseFourierRegular 0 k (density X) ↔
      ∀ (J : Finset ι), #J ≤ k → ∀ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) →
        𝔼 x, (density X x - 𝔼 y, density X y) * (signVal (g x) - 𝔼 y, signVal (g y)) = 0 :=
    h.out 1 3
  have hmean : ∀ (J : Finset ι), #J ≤ k → ∀ x,
      (𝔼 z, density X (J.piecewise x z) = 𝔼 y, density X y) ↔
        (𝔼 z, density X (J.piecewise x z) = 1) := by
    intro _ _ _; rw [expect_density]
  have hcov : ∀ (J : Finset ι), #J ≤ k → ∀ (g : (ι → Bool) → Bool), DependsOn g (J : Set ι) →
      ((𝔼 x, (density X x - 𝔼 y, density X y) * (signVal (g x) - 𝔼 y, signVal (g y)) = 0) ↔
        (∑ x, (X x).toReal * signVal (g x) = 𝔼 x, signVal (g x))) := by
    intro _ _ g _
    rw [expect_density_sub_mul_sub_expect, sub_eq_zero]
  tfae_have 1 ↔ 2 := by
    rw [h12, h_12]
    exact forall_congr' fun J => imp_congr_right fun hJ => forall_congr' fun x => hmean J hJ x
  tfae_have 1 ↔ 3 := by
    rw [h12, h_13]
    exact forall_congr' fun J => imp_congr_right fun hJ =>
      forall_congr' fun g => imp_congr_right fun hg => hcov J hJ g hg
  tfae_finish

/-! ### Boundary witness -/

/-- The point mass at `0` on `Fin 1 → Bool` is `0`-wise independent (vacuously) without being
uniform (`0`-biased), showing `k ≥ 1` is required to force uniformity. -/
private example :
    IsKWiseIndependent 0 (PMF.pure (0 : Fin 1 → Bool)) ∧
      ¬ IsSmallBias 0 (PMF.pure (0 : Fin 1 → Bool)) := by
  refine ⟨fun S hS hk => absurd (Nat.le_zero.1 hk) (card_pos.2 hS).ne', fun h => ?_⟩
  have h0 := h {0} (singleton_nonempty 0)
  rw [bias_pure, chi_zero, abs_one] at h0
  linarith

end Cslib.BitString
