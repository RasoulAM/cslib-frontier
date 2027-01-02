/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.BitString.Density
public import CslibFrontier.Probability.Fooling
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regularity of probability densities and `k`-wise independence

For a probability distribution `X` on the cube `ι → Bool`, the Fourier coefficients of its density
`BitString.density X` are its biases `BitString.bias X` (`BitString.fourierCoeff_density`). Thus
`X` is `ε`-biased exactly when its density is `ε`-regular
(`BitString.isSmallBias_iff_isFourierRegular_density`) [O'Donnell, Definition 6.5][ODonnell2014],
and `k`-wise `ε`-biased exactly when its density is `(ε, k)`-regular
(`BitString.isKWiseSmallBias_iff_isKWiseFourierRegular_density`)
[O'Donnell, Definition 6.11][ODonnell2014].

This module also formalizes the remaining examples of [O'Donnell, Example 6.6][ODonnell2014]:

* The uniform distribution is the unique `0`-biased distribution on the cube
  (`BitString.isSmallBias_zero_iff`).
* For any subspace `H ≤ (ι → Bool)` and shift `a`, the uniform distribution on the coset `H + a`
  has bias `χ_S(a)` when `supportEquiv.symm S ∈ orthogonal H` and `0` otherwise
  (`BitString.bias_uniformOfFinset_add_mem`), so any proper affine subspace (`finrank Bool H < |ι|`)
  is not `ε`-biased for any `ε < 1` (`BitString.not_isSmallBias_uniformOfFinset_add_mem`).
* For `E = {0, (1, …, 1)}`, the uniform distribution on `E` has bias `1` on even-sized sets and `0`
  on odd-sized sets (`BitString.bias_uniformOfFinset_zero_constTrue`). Thus `E` is `0`-biased when
  `|ι| ≤ 1` (`BitString.isSmallBias_zero_uniformOfFinset_zero_constTrue`), whereas for every
  `|ι| ≥ 2` it is not `ε`-biased for any `ε < 1` — refuting the final sentence of Example 6.6, which
  erroneously claims `E` is `1/2`-biased
  (`BitString.not_isSmallBias_uniformOfFinset_zero_constTrue`).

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
* `Cslib.BitString.bias_uniformOfFinset_add_mem`,
  `Cslib.BitString.not_isSmallBias_uniformOfFinset_add_mem`: exact bias and maximal-bias theorem for
  proper affine subspaces (Example 6.6).
* `Cslib.BitString.bias_uniformOfFinset_zero_constTrue`,
  `Cslib.BitString.isSmallBias_zero_uniformOfFinset_zero_constTrue`,
  `Cslib.BitString.not_isSmallBias_uniformOfFinset_zero_constTrue`: exact bias of
  `E = {0, (1, …, 1)}` and refutation of its `1/2`-bias claim for `|ι| ≥ 2` (Example 6.6).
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

open Finset Module Probability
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

/-- **Bias of the uniform distribution on an affine subspace**
[O'Donnell, Proposition 3.12 and Example 6.6][ODonnell2014]: on a coset `H + a`, the bias at `S` is
`χ_S(a)` when `supportEquiv.symm S ∈ orthogonal H` and `0` otherwise. -/
theorem bias_uniformOfFinset_add_mem (H : Submodule Bool (ι → Bool)) [DecidablePred (· ∈ H)]
    [DecidablePred (· ∈ orthogonal H)] (a : ι → Bool)
    (hA : (univ.filter fun x : ι → Bool => x + a ∈ H).Nonempty) (S : Finset ι) :
    bias (PMF.uniformOfFinset (univ.filter fun x : ι → Bool => x + a ∈ H) hA) S =
      if supportEquiv.symm S ∈ orthogonal H then chi ℝ S a else 0 := by
  set A : Finset (ι → Bool) := univ.filter fun x => x + a ∈ H
  have haa : a + a = 0 := funext fun i => BooleanRing.add_self (a i)
  have hcard : #A = 2 ^ finrank Bool H := by
    have heq : #A = Fintype.card H := by
      refine Finset.card_bij (fun x hx => ⟨x + a, (mem_filter.mp hx).right⟩)
        (fun _ _ => mem_univ _)
        (fun x₁ _ x₂ _ h => add_right_cancel (congrArg Subtype.val h))
        (fun y _ => ⟨y.val + a, mem_filter.mpr ⟨mem_univ _,
          by simpa only [add_assoc, haa, add_zero] using y.property⟩,
          Subtype.ext (by simp only [add_assoc, haa, add_zero])⟩)
    rw [heq, ← Nat.card_eq_fintype_card, natCard_submodule_bool]
  have hdens : density (PMF.uniformOfFinset A hA) =
      fun x => (2 : ℝ) ^ finrank Bool (orthogonal H) * (if x + a ∈ H then 1 else 0) := by
    funext x
    simp only [density_uniformOfFinset, uniformDensity, uniformMass, hcard, A, mem_filter,
      mem_univ, true_and]
    have hdim := finrank_orthogonal_add_finrank_bool H
    have hpow : (2 : ℝ) ^ Fintype.card ι =
        (2 : ℝ) ^ finrank Bool (orthogonal H) * (2 : ℝ) ^ finrank Bool H := by
      rw [← pow_add, hdim]
    split_ifs <;> simp [hpow]
  rw [← fourierCoeff_density, hdens, fourierCoeff_const_mul, fourierCoeff_ite_add_mem]
  split_ifs
  · exact mul_div_cancel₀ _ (by positivity)
  · rw [mul_zero]

/-- **Proper affine subspaces are maximally biased** [O'Donnell, Example 6.6][ODonnell2014]: if `H`
is a subspace of dimension strictly less than `|ι|`, then the uniform distribution on any coset
`H + a` is not `ε`-biased for any `ε < 1`. -/
theorem not_isSmallBias_uniformOfFinset_add_mem (H : Submodule Bool (ι → Bool))
    [DecidablePred (· ∈ H)] (a : ι → Bool)
    (hA : (univ.filter fun x : ι → Bool => x + a ∈ H).Nonempty)
    (hH : finrank Bool H < Fintype.card ι) {ε : ℝ} (hε : ε < 1) :
    ¬ IsSmallBias ε (PMF.uniformOfFinset (univ.filter fun x : ι → Bool => x + a ∈ H) hA) := by
  classical
  have horth_pos : 0 < finrank Bool (orthogonal H) := by
    have hdim := finrank_orthogonal_add_finrank_bool H
    omega
  have hcard_gt : 1 < Nat.card (orthogonal H) := by
    rw [natCard_submodule_bool]
    exact one_lt_pow₀ one_lt_two horth_pos.ne'
  obtain ⟨w, hw0⟩ : ∃ w : orthogonal H, w ≠ 0 := by
    have : Nontrivial (orthogonal H) := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
    exact exists_ne 0
  have hw_ne : w.val ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hSne : (supportEquiv w.val).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hw_ne (supportEquiv.injective (h.trans (by simp [supportEquiv])))
  intro hsb
  have hle := hsb (supportEquiv w.val) hSne
  rw [bias_uniformOfFinset_add_mem, Equiv.symm_apply_apply, ite_eq_left w.property, abs_chi] at hle
  linarith

/-- The bias of the uniform distribution on `E = {0, (1, …, 1)}` at `S` is `1` when `#S` is even
and `0` when `#S` is odd. -/
theorem bias_uniformOfFinset_zero_constTrue
    {hE : ({(0 : ι → Bool), fun _ => true} : Finset (ι → Bool)).Nonempty} (S : Finset ι) :
    bias (PMF.uniformOfFinset {(0 : ι → Bool), fun _ => true} hE) S =
      if Even #S then 1 else 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp
  · have hne : (0 : ι → Bool) ≠ fun _ => true := fun h =>
      Bool.false_ne_true (congrFun h i₀)
    have hcard : #({(0 : ι → Bool), fun _ => true} : Finset (ι → Bool)) = 2 := card_pair hne
    have hsum : bias (PMF.uniformOfFinset {(0 : ι → Bool), fun _ => true} hE) S =
        (chi ℝ S 0 + chi ℝ S (fun _ => true)) / 2 := by
      rw [bias, ← sum_subset (subset_univ ({(0 : ι → Bool), fun _ => true} : Finset (ι → Bool)))]
      · rw [sum_pair hne]
        simp only [PMF.uniformOfFinset_apply, mem_insert, mem_singleton, true_or, or_true,
          ↓reduceIte, hcard, ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat]
        ring
      · intro x _ hx
        simp [PMF.uniformOfFinset_apply, hx]
    rw [hsum, chi_zero, chi_const_true]
    split_ifs with hev
    · rw [hev.neg_one_pow]
      norm_num
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
      norm_num

/-- When `|ι| ≤ 1`, `{0, (1, …, 1)}` is the entire cube, so its uniform distribution is
`0`-biased. -/
theorem isSmallBias_zero_uniformOfFinset_zero_constTrue (hι : Fintype.card ι ≤ 1)
    {hE : ({(0 : ι → Bool), fun _ => true} : Finset (ι → Bool)).Nonempty} :
    IsSmallBias 0 (PMF.uniformOfFinset {(0 : ι → Bool), fun _ => true} hE) := by
  intro S hS
  have hcard : #S = 1 := le_antisymm ((card_le_univ S).trans hι) (card_pos.mpr hS)
  rw [bias_uniformOfFinset_zero_constTrue, hcard]
  simp

/-- **Refutation of the `1/2`-bias claim for `E = {0, (1, …, 1)}` when `|ι| ≥ 2`**
[O'Donnell, Example 6.6][ODonnell2014]: contrary to the book's final sentence in Example 6.6,
whenever `|ι| ≥ 2` the set `E = {0, (1, …, 1)}` is not `ε`-biased for any `ε < 1` (in particular,
not `1/2`-biased), since every `2`-element subset `S` has `bias = 1`. -/
theorem not_isSmallBias_uniformOfFinset_zero_constTrue (hι : 2 ≤ Fintype.card ι)
    {hE : ({(0 : ι → Bool), fun _ => true} : Finset (ι → Bool)).Nonempty}
    {ε : ℝ} (hε : ε < 1) :
    ¬ IsSmallBias ε (PMF.uniformOfFinset {(0 : ι → Bool), fun _ => true} hE) := by
  intro hsb
  obtain ⟨S, _, hS2⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hι)
  have hle := hsb S (card_pos.mp (by omega))
  rw [bias_uniformOfFinset_zero_constTrue, hS2] at hle
  norm_num at hle
  linarith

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

/-! ### Boundary witnesses -/

/-- The point mass at `0` on `Fin 1 → Bool` is `0`-wise independent (vacuously) without being
uniform (`0`-biased), showing `k ≥ 1` is required to force uniformity. -/
private example :
    IsKWiseIndependent 0 (PMF.pure (0 : Fin 1 → Bool)) ∧
      ¬ IsSmallBias 0 (PMF.pure (0 : Fin 1 → Bool)) := by
  refine ⟨fun S hS hk => absurd (Nat.le_zero.1 hk) (card_pos.2 hS).ne', fun h => ?_⟩
  have h0 := h {0} (singleton_nonempty 0)
  rw [bias_pure, chi_zero, abs_one] at h0
  linarith

/-- On `Fin 2 → Bool`, `E = {0, (1, 1)}` is not `1/2`-biased, directly refuting the final sentence
of [O'Donnell, Example 6.6][ODonnell2014]. -/
private example :
    ¬ IsSmallBias (1 / 2)
      (PMF.uniformOfFinset ({(0 : Fin 2 → Bool), fun _ => true} : Finset (Fin 2 → Bool))
        (insert_nonempty _ _)) :=
  not_isSmallBias_uniformOfFinset_zero_constTrue (by simp) (by norm_num)

end Cslib.BitString
