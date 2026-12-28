/-
Copyright (c) 2026 Vincent Liew, Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Algebra.CharP.Defs
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import Mathlib.Algebra.CharP.Two

/-!
# The `𝔽₂`-degree of a Boolean function

Reading the values of a Boolean function `f` as `0` and `1` in `𝔽₂ = ZMod 2`, its multilinear
representation `∑_S c_S x^S` is its `𝔽₂`-polynomial representation, and its total degree
`totalDegree (fun x => bitVal (ZMod 2) (f x))` is its `𝔽₂`-degree `deg_{𝔽₂}(f)`
[O'Donnell, Definition 6.20][ODonnell2014]. The coefficient `c_S` is the subset Möbius transform
`subsetMobius` of the values at the indicators of subsets
(`Cslib.BitString.eq_sum_subsetMobius_smul_monomial`). In characteristic two its signs disappear,
so `c_S` is the sum of `f` over the points whose support lies in `S`
(`Cslib.BitString.subsetMobius_eq_sum_of_charTwo`) [O'Donnell, Proposition 6.21][ODonnell2014].
For a Boolean function this is the parity of the number of its true points in that subcube
(`Cslib.BitString.subsetMobius_bitVal_eq_zero_iff`); at `S = univ`, `f` has full `𝔽₂`-degree
exactly when it has an odd number of true points (`Cslib.BitString.totalDegree_bitVal_eq_card_iff`)
[O'Donnell, Corollary 6.22][ODonnell2014].

The coefficients of `f` read as `0`/`1` over `ℝ` and over `𝔽₂` are both images of its integer
coefficients, so the `𝔽₂`-degree is at most the degree of the Fourier expansion of `f` read as
signs (`Cslib.BitString.totalDegree_bitVal_le_totalDegree_signVal`)
[O'Donnell, Proposition 6.23][ODonnell2014].

The statements hold over every commutative ring `R` of characteristic two (`[CharP R 2]`), of which
`ZMod 2` is the instance in the source, and Proposition 6.23 over every commutative ring.

## Main results

* `Cslib.BitString.subsetMobius_eq_sum_of_charTwo`: Proposition 6.21.
* `Cslib.BitString.subsetMobius_bitVal_eq_zero_iff`: an `𝔽₂`-coefficient of a Boolean function
  vanishes exactly when it has an even number of true points with support in the set.
* `Cslib.BitString.totalDegree_bitVal_eq_card_iff`: Corollary 6.22.
* `Cslib.BitString.totalDegree_bitVal_le_totalDegree_signVal`: Proposition 6.23.
* `Cslib.BitString.totalDegree_bitVal_xor_le`: over characteristic two, XOR preserves the maximum
  of the total degrees.

## Usage

Open `Cslib.BitString`. A Boolean function is `f : (ι → Bool) → Bool` over a finite coordinate
type; its `𝔽₂`-degree is `totalDegree (fun x => bitVal (ZMod 2) (f x))` and its Fourier degree is
`totalDegree (fun x => signVal (f x))`. "The support of `x` lies in `S`" is written
`∀ i ∈ Sᶜ, x i = false`. Corollary 6.22 assumes `Nonempty ι`: with no coordinates the constant
`false` has total degree `0`, the number of coordinates, but no true points, while the source gives
the zero polynomial a degree below `0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- In characteristic two the signs of the subset Möbius transform disappear. -/
private theorem neg_one_pow_zsmul_of_charTwo [CharP R 2] (m : ℕ) (a : R) :
    (-1 : ℤ) ^ m • a = a := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, one_pow,
    one_mul]

/-- **The coefficients of the `𝔽₂`-polynomial** [O'Donnell, Proposition 6.21][ODonnell2014]: over
a commutative ring of characteristic two, such as `𝔽₂ = ZMod 2`, the coefficient of the monomial of
`S` in `g`, its subset Möbius transform at `S`
(`Cslib.BitString.eq_sum_subsetMobius_smul_monomial`), is the sum of `g` over the points whose
support lies in `S`. -/
theorem subsetMobius_eq_sum_of_charTwo [CharP R 2] (g : (ι → Bool) → R) (S : Finset ι) :
    subsetMobius (fun T => g fun i => decide (i ∈ T)) S =
      ∑ x with ∀ i ∈ Sᶜ, x i = false, g x := by
  simp only [subsetMobius, neg_one_pow_zsmul_of_charTwo]
  refine sum_equiv supportEquiv.symm (fun T => ?_) fun _ _ => rfl
  simp [subset_iff, not_imp_not]

/-- **An `𝔽₂`-coefficient of a Boolean function is a parity**: the coefficient of the monomial of
`S` in the `𝔽₂`-polynomial of `f` vanishes exactly when `f` is true at an even number of the
points whose support lies in `S` [O'Donnell, Proposition 6.21][ODonnell2014]. -/
theorem subsetMobius_bitVal_eq_zero_iff [CharP R 2] (f : (ι → Bool) → Bool) (S : Finset ι) :
    subsetMobius (fun T => bitVal R (f fun i => decide (i ∈ T))) S = 0 ↔
      Even #{x | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} := by
  rw [subsetMobius_eq_sum_of_charTwo fun x => bitVal R (f x), even_iff_two_dvd,
    ← CharP.cast_eq_zero_iff R 2]
  simp only [bitVal, sum_boole, filter_filter]

/-- **Full `𝔽₂`-degree** [O'Donnell, Corollary 6.22][ODonnell2014]: a Boolean function on a
nonempty set of `n` coordinates has `𝔽₂`-degree `n` exactly when it is true at an odd number of
points. Without coordinates the constant `false` has degree `0 = n` and no true points; the source
gives the zero polynomial a negative degree. -/
theorem totalDegree_bitVal_eq_card_iff [CharP R 2] [Nonempty ι] (f : (ι → Bool) → Bool) :
    totalDegree (fun x => bitVal R (f x)) = Fintype.card ι ↔ Odd #{x | f x = true} := by
  have hpos := Fintype.card_pos (α := ι)
  have hle := totalDegree_le_card fun x => bitVal R (f x)
  have key : totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι - 1 ↔
      Even #{x | f x = true} := by
    rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
    refine ⟨fun h => ?_, fun h S hS => ?_⟩
    · simpa using (subsetMobius_bitVal_eq_zero_iff (R := R) f univ).1
        (h univ (by rw [card_univ]; omega))
    · rw [eq_univ_of_card S (by have := card_le_univ S; omega), subsetMobius_bitVal_eq_zero_iff]
      simpa using h
  rw [← Nat.not_even_iff_odd, ← key]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- The subset Möbius transform of a function with values `bitVal R` is the cast of the transform
of the same function with values `bitVal ℤ`. -/
private theorem cast_subsetMobius_bitVal (R : Type*) [CommRing R] (g : Finset ι → Bool)
    (S : Finset ι) :
    ((subsetMobius (fun T => bitVal ℤ (g T)) S : ℤ) : R) =
      subsetMobius (fun T => bitVal R (g T)) S :=
  (map_subsetMobius (Int.castRingHom R).toAddMonoidHom (fun T => bitVal ℤ (g T)) S).trans
    (congrArg (subsetMobius · S) (funext fun T => map_bitVal (Int.castRingHom R) (g T)))

omit [Fintype ι] [DecidableEq ι] in
/-- **The `𝔽₂`-degree is at most the Fourier degree** [O'Donnell, Proposition 6.23][ODonnell2014]:
the coefficients of `f` read as `0`/`1` over `ℝ` and over `𝔽₂` are images of the same integer
coefficients, so every coefficient that vanishes over `ℝ` vanishes over `𝔽₂`, and likewise over
every commutative ring `R`. Reading `f` as `0`/`1` or as signs gives the same degree over `ℝ`
(`Cslib.BitString.totalDegree_signVal_comp`). -/
theorem totalDegree_bitVal_le_totalDegree_signVal [Finite ι] (f : (ι → Bool) → Bool) :
    totalDegree (fun x => bitVal R (f x)) ≤ totalDegree (fun x => signVal (f x)) := by
  classical
  rw [totalDegree_signVal_comp, totalDegree_le_iff_mem_lowDegree,
    mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hR := mem_lowDegree_iff_subsetMobius_eq_zero.1
    (mem_lowDegree_totalDegree fun x => bitVal ℝ (f x)) S hS
  rw [← cast_subsetMobius_bitVal ℝ (fun T => f fun i => decide (i ∈ T))] at hR
  rw [← cast_subsetMobius_bitVal R (fun T => f fun i => decide (i ∈ T)),
    Int.cast_eq_zero.1 hR, Int.cast_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Over a commutative ring of characteristic two, the XOR of two Boolean functions has total
degree at most the maximum of their total degrees. -/
theorem totalDegree_bitVal_xor_le [Finite ι] [CharP R 2] {f g : (ι → Bool) → Bool} {df dg : ℕ}
    (hf : totalDegree (fun x => bitVal R (f x)) ≤ df)
    (hg : totalDegree (fun x => bitVal R (g x)) ≤ dg) :
    totalDegree (fun x => bitVal R (xor (f x) (g x))) ≤ max df dg := by
  rw [totalDegree_le_iff_mem_lowDegree] at hf hg ⊢
  have hsum : (fun x => bitVal R (xor (f x) (g x))) =
      (fun x => bitVal R (f x)) + (fun x => bitVal R (g x)) :=
    funext fun x => bitVal_xor_of_char_two (f x) (g x)
  rw [hsum]
  exact Submodule.add_mem _ (lowDegree_mono (le_max_left _ _) hf)
    (lowDegree_mono (le_max_right _ _) hg)

end Cslib.BitString
