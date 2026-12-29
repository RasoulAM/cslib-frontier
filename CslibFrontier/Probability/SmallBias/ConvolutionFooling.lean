/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.FourierFooling
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Probability.PMF.Expect

/-!
# Convolution preserves fooling of translation-closed function classes

If a distribution `X` on the Boolean cube `ε`-fools every translate `x ↦ f (x + y)` of a real
function `f`, then its independent XOR convolution `xorPMF X Y` with any distribution `Y` also
`ε`-fools `f` (`BitString.fools_xorPMF_of_forall_fools_translate`). In particular, if `C` is a
translation-closed class of functions and `X` `ε`-fools `C`, then `xorPMF X Y` `ε`-fools `C`
(`BitString.fools_xorPMF_of_translation_closed`) [O'Donnell, Exercise 6.29][ODonnell2014]. Since
the class of `𝔽₂`-polynomials of degree at most `d` is closed under translation
(`BitString.comp_add_mem_lowDegree`), convolution preserves fooling of degree-`d` `𝔽₂`-polynomials
under any real-valued readout (`BitString.fools_xorPMF_of_lowDegree`).

## Main results

* `Cslib.BitString.fools_xorPMF_of_forall_fools_translate`: pointwise translation-fooling closure.
* `Cslib.BitString.fools_xorPMF_of_translation_closed`: Exercise 6.29, convolution preserves
  `ε`-fooling for any translation-closed class `C`.
* `Cslib.BitString.fools_xorPMF_of_lowDegree`: specialization to `lowDegree R ι d` in
  characteristic two (including `ZMod 2`).

## Usage

Open `Cslib.BitString`. Independent convolution of two `PMF (ι → Bool)` distributions is
`Cslib.Probability.xorPMF` from `CslibFrontier.Foundations.Probability.FourierFooling`. Because
`xorPMF` is commutative (`xorPMF_comm`), `fools_xorPMF_of_translation_closed` applies regardless of
which factor fools `C`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.29, p. 167.
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of `f` under `xorPMF X Y` equals the `Y`-expectation of the `X`-expectation of
the translates `x ↦ f (x + y)`. -/
private theorem sum_xorPMF_toReal_mul (X Y : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    ∑ w, ((xorPMF X Y) w).toReal * f w =
      ∑ y, (Y y).toReal * ∑ x, (X x).toReal * f (x + y) := by
  rw [xorPMF_eq, Probability.PMF.sum_bind_mul]
  simp_rw [Probability.PMF.sum_map_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  ring

/-- If `X` `ε`-fools every translate `x ↦ f (x + y)` of `f`, then `xorPMF X Y` `ε`-fools `f` for
every distribution `Y`. -/
theorem fools_xorPMF_of_forall_fools_translate {X : PMF (ι → Bool)} {ε : ℝ} {f : (ι → Bool) → ℝ}
    (hf : ∀ y : ι → Bool, Fools X ε fun x => f (x + y)) (Y : PMF (ι → Bool)) :
    Fools (xorPMF X Y) ε f := by
  rw [Fools, sum_xorPMF_toReal_mul]
  have hshift (y : ι → Bool) : (𝔼 x : ι → Bool, f (x + y)) = 𝔼 x : ι → Bool, f x :=
    Fintype.expect_equiv (Equiv.addRight y) _ _ fun _ => rfl
  have hsub : (∑ y, (Y y).toReal * ∑ x, (X x).toReal * f (x + y)) - 𝔼 x, f x =
      ∑ y, (Y y).toReal * ((∑ x, (X x).toReal * f (x + y)) - 𝔼 x, f (x + y)) := by
    simp_rw [hshift, mul_sub, sum_sub_distrib, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [hsub]
  calc |∑ y, (Y y).toReal * ((∑ x, (X x).toReal * f (x + y)) - 𝔼 x, f (x + y))|
      ≤ ∑ y, |(Y y).toReal * ((∑ x, (X x).toReal * f (x + y)) - 𝔼 x, f (x + y))| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ y, (Y y).toReal * |(∑ x, (X x).toReal * f (x + y)) - 𝔼 x, f (x + y)| := by
        refine sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ y, (Y y).toReal * ε :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) ENNReal.toReal_nonneg
    _ = ε := by rw [← sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Convolution preserves fooling of translation-closed classes**
[O'Donnell, Exercise 6.29][ODonnell2014]: if `C` is closed under input translation and `X`
`ε`-fools every function in `C`, then `xorPMF X Y` `ε`-fools every function in `C` for any
distribution `Y`. -/
theorem fools_xorPMF_of_translation_closed {C : Set ((ι → Bool) → ℝ)}
    (hC : ∀ f ∈ C, ∀ z : ι → Bool, (fun x => f (x + z)) ∈ C)
    {X : PMF (ι → Bool)} {ε : ℝ} (hX : ∀ f ∈ C, Fools X ε f)
    (Y : PMF (ι → Bool)) :
    ∀ f ∈ C, Fools (xorPMF X Y) ε f :=
  fun f hf => fools_xorPMF_of_forall_fools_translate (fun z => hX _ (hC f hf z)) Y

/-- **Application to low-degree `𝔽₂`-polynomials** [O'Donnell, Exercise 6.29][ODonnell2014]: for
every commutative ring `R` of characteristic two (such as `ZMod 2`) and any real readout
`g : R → ℝ`, if `X` `ε`-fools `{g ∘ p | p ∈ lowDegree R ι d}`, then so does `xorPMF X Y` for any
`Y`. -/
theorem fools_xorPMF_of_lowDegree {R : Type*} [CommRing R] [CharP R 2] (d : ℕ) (g : R → ℝ)
    {X : PMF (ι → Bool)} {ε : ℝ}
    (hX : ∀ p ∈ lowDegree R ι d, Fools X ε fun x => g (p x))
    (Y : PMF (ι → Bool)) :
    ∀ p ∈ lowDegree R ι d, Fools (xorPMF X Y) ε fun x => g (p x) :=
  fun _ hp => fools_xorPMF_of_forall_fools_translate
    (fun z => hX _ (comp_add_mem_lowDegree z hp)) Y

end Cslib.BitString
