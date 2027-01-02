/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.Concatenation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear concatenation with position-dependent encoders

An outer code over an extension field `E` is viewed over the base field `F`, then each symbol
is encoded by an `F`-linear map. Allowing a different map at each position covers both the
constant inner code in the Zyablov construction and the varying codes in Justesen's construction.

The dimension formula in [Roth2006], §12.1, pp. 366–367, uses one inner encoder.
The construction in §12.4, p. 376, allows different encoders. Both are instances of
`Cslib.Code.finrank_linearConcatCode`, which applies to arbitrary field extensions.
`Cslib.Code.le_minDist_linearConcatCode` bounds the minimum distance for one inner encoder.

## References

* [G. D. Forney, *Concatenated Codes*][Forney1966]
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code

open Module

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- Encode each symbol by the inner encoder at its position, in outer-then-inner order. -/
@[expose] def linearConcat (enc : ι → E →ₗ[F] (κ → F)) :
    (ι → E) →ₗ[F] (ι × κ → F) :=
  (LinearEquiv.curry F F ι κ).symm.toLinearMap.comp (LinearMap.piMap enc)

/-- Concatenate the outer code `C` with a family of linear inner encoders. -/
@[expose] def linearConcatCode (enc : ι → E →ₗ[F] (κ → F)) (C : Submodule E (ι → E)) :
    Submodule F (ι × κ → F) :=
  (C.restrictScalars F).map (linearConcat enc)

/-- With injective encoders the dimension over the base field is the extension degree
times the outer dimension [Roth2006, pp. 367, 376]. In infinite dimension the identity
uses Mathlib's convention that `finrank` is zero. -/
theorem finrank_linearConcatCode {enc : ι → E →ₗ[F] (κ → F)}
    (henc : ∀ i, Function.Injective (enc i)) (C : Submodule E (ι → E)) :
    finrank F (linearConcatCode enc C) = finrank F E * finrank E C := by
  have hinj : Function.Injective (linearConcat enc) :=
    (LinearEquiv.curry F F ι κ).symm.injective.comp (Function.Injective.piMap henc)
  rw [finrank_mul_finrank F E C]
  exact (Submodule.equivMapOfInjective _ hinj (C.restrictScalars F)).finrank_eq.symm

/-- The minimum distance of a linear concatenated code is at least the product of the outer distance
and the distance of the inner code [Forney1966]. -/
theorem le_minDist_linearConcatCode [Fintype ι] [Fintype κ] [DecidableEq F] [DecidableEq E]
    {enc : E →ₗ[F] (κ → F)} (henc : Function.Injective enc) {C : Submodule E (ι → E)}
    {dOut dIn : ℕ} (hC : (dOut : ℕ∞) ≤ minDist (C : Set (ι → E)))
    (hInner : (dIn : ℕ∞) ≤ minDist (LinearMap.range enc : Set (κ → F))) :
    ((dOut * dIn : ℕ) : ℕ∞) ≤
      minDist (linearConcatCode (fun _ : ι => enc) C : Set (ι × κ → F)) :=
  le_minDist_image_concat (inner := enc) hC fun a b hab =>
    Nat.cast_le.mp (le_minDist_iff.mp hInner _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (henc.ne hab))

/-- A concatenation with the full-space inner code realizes every block-uniform
Hamming weight if the outer code contains the all-ones word [Roth2006], Problem 5.18.
The weight is the inner weight times the number of outer coordinates. -/
theorem exists_hammingNorm_linearConcatCode_eq [Fintype ι] [Fintype κ] [DecidableEq F]
    (enc : E ≃ₗ[F] (κ → F)) {C : Submodule E (ι → E)} (hC : (1 : ι → E) ∈ C)
    {t : ℕ} (ht : t ≤ Fintype.card κ) :
    ∃ w ∈ linearConcatCode (fun _ : ι => enc.toLinearMap) C,
      hammingNorm w = Fintype.card ι * t := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset κ))
    (by simpa only [Finset.card_univ] using ht)
  let b (i : κ) : F := if i ∈ s then 1 else 0
  have hb : hammingNorm b = t := by
    have hfilter : Finset.univ.filter (fun i => b i ≠ 0) = s := by
      ext i
      by_cases h : i ∈ s <;> simp [b, h]
    rw [hammingNorm, hfilter, hs]
  let u : E := enc.symm b
  have hu : (fun _ : ι => u) ∈ C := by
    have hEq : u • (1 : ι → E) = fun _ => u := funext fun _ => mul_one _
    rw [← hEq]
    exact C.smul_mem u hC
  let w := linearConcat (fun _ : ι => enc.toLinearMap) (fun _ => u)
  refine ⟨w, ⟨_, hu, rfl⟩, ?_⟩
  have hw : w = concat enc (fun _ : ι => u) := rfl
  have hw0 : (0 : ι × κ → F) = concat enc (0 : ι → E) := funext fun i => by
    simp only [Pi.zero_apply, concat, map_zero]
  rw [← hammingDist_zero_right, hw, hw0, hammingDist_concat]
  simp only [Pi.zero_apply, map_zero, hammingDist_zero_right, u, LinearEquiv.apply_symm_apply,
    hb, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Cslib.Code
