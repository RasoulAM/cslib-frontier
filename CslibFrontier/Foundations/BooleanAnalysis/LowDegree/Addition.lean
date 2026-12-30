/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
public import CslibFrontier.Foundations.LinearAlgebra.ImageSparsification
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pulling low-degree functions back along XOR

Over a field of characteristic two, a monomial at `x + y` expands over partitions of its
coordinates between `x` and `y`. If its degree is at most `p + q + 1`, every term has degree at
most `p` in the first input or at most `q` in the second. Thus the pullback lies in a sum of two
slice spaces. The statement uses the existing function-space definition of low degree and the
general image-sparsification API; it does not restrict the degree of the Boolean predicates whose
accepting sets will later be sparsified.

Adding to a low-degree function its translate by any fixed shift `y` lowers the degree in
characteristic two (`add_comp_add_mem_lowDegree`), so translating the input preserves degree
(`comp_add_mem_lowDegree`); negating all bits is adding the all-ones word
(`add_comp_not_mem_lowDegree`).

## Main results

* `Cslib.BitString.monomial_add`: the squarefree expansion of a monomial at a sum.
* `Cslib.BitString.add_comp_add_mem_lowDegree`: the directional discrete derivative lowers the
  degree in characteristic two [O'Donnell, Definition 6.48 and Fact 6.49][ODonnell2014].
* `Cslib.BitString.sub_comp_add_mem_lowDegree`: the difference of two translates lowers the
  degree in characteristic two [O'Donnell, Proposition 6.50][ODonnell2014].
* `Cslib.BitString.comp_add_mem_lowDegree`: translating the input preserves the degree in
  characteristic two.
* `Cslib.BitString.add_comp_not_mem_lowDegree`: adding the value at the negated input lowers the
  degree.
* `Cslib.BitString.hasSliceDecomposition_add`: low-degree spaces satisfy the general pullback
  criterion for image sparsification.

## References

* The degree split is the polynomial-method step in [J. S. Ellenberg, *Sumsets as unions of
  sumsets of subsets*, proof of Theorem 1, pp. 2–3][Ellenberg2017Sumsets]. Here it is expressed
  as containment in fixed slice spaces, rather than only as a bound on each matrix's rank.
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.5, Definition 6.48, Fact 6.49,
  and Proposition 6.50, pp. 161–162.
-/

public section

namespace Cslib.BitString

open Finset ImageSparsification

variable {K ι : Type*}

section CommRing

variable [CommRing K] [CharP K 2]

/-- Expanding a squarefree monomial at a sum partitions its coordinates between the inputs. -/
theorem monomial_add [DecidableEq ι] (S : Finset ι) (x y : ι → Bool) :
    monomial K S (x + y) =
      ∑ T ∈ S.powerset, monomial K T x * monomial K (S \ T) y := by
  simp only [monomial, Pi.add_apply, Bool.add_eq_xor, bitVal_xor_of_char_two]
  exact Finset.prod_add _ _ S

/-- **Directional discrete derivative in characteristic two**: adding to a function of degree at
most `D` its translate by a fixed shift `y` leaves degree at most `D - 1`, as the top-degree
monomials cancel. -/
theorem add_comp_add_mem_lowDegree {D : ℕ} (y : ι → Bool) {f : (ι → Bool) → K}
    (hf : f ∈ lowDegree K ι D) :
    (fun x => f x + f (x + y)) ∈ lowDegree K ι (D - 1) := by
  classical
  refine (Submodule.span_le.2 ?_ : lowDegree K ι D ≤ (lowDegree K ι (D - 1)).comap
    (LinearMap.id + LinearMap.funLeft K K (· + y))) hf
  rintro _ ⟨S, hS, rfl⟩
  have h : (fun x => monomial K S x + monomial K S (x + y)) =
      ∑ T ∈ S.powerset.erase S, monomial K (S \ T) y • monomial K T := by
    funext x
    rw [monomial_add, ← add_sum_erase _ _ (mem_powerset_self S), sdiff_self, Finset.bot_eq_empty,
      monomial_empty, Pi.one_apply, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      Finset.sum_apply]
    exact sum_congr rfl fun T _ => by simp [mul_comm]
  change (fun x => monomial K S x + monomial K S (x + y)) ∈ lowDegree K ι (D - 1)
  rw [h]
  refine sum_mem_lowDegree _ fun T hT => Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
  obtain ⟨hne, hsub⟩ := mem_erase.1 hT
  have := card_lt_card ((mem_powerset.1 hsub).ssubset_of_ne hne)
  have : #S ≤ D := hS
  omega

/-- **Difference of two translates in characteristic two**
[O'Donnell, Proposition 6.50][ODonnell2014]: subtracting two translates `f (x + y) - f (x + y')`
of a function of degree at most `D` leaves degree at most `D - 1`. -/
theorem sub_comp_add_mem_lowDegree {D : ℕ} (y y' : ι → Bool) {f : (ι → Bool) → K}
    (hf : f ∈ lowDegree K ι D) :
    (fun x => f (x + y) - f (x + y')) ∈ lowDegree K ι (D - 1) := by
  have h : (fun x => f (x + y) - f (x + y')) =
      (fun x => (f x + f (x + y)) + (f x + f (x + y'))) := by
    funext x
    rw [sub_eq_add_neg, CharTwo.neg_eq, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  exact h ▸ (lowDegree K ι (D - 1)).add_mem
    (add_comp_add_mem_lowDegree y hf) (add_comp_add_mem_lowDegree y' hf)

/-- Translating the input by `y` preserves `lowDegree K ι D` in characteristic two. -/
theorem comp_add_mem_lowDegree {D : ℕ} (y : ι → Bool) {f : (ι → Bool) → K}
    (hf : f ∈ lowDegree K ι D) :
    (fun x => f (x + y)) ∈ lowDegree K ι D := by
  have h : (fun x => f (x + y)) = f + fun x => f x + f (x + y) :=
    funext fun x => by rw [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact h ▸ (lowDegree K ι D).add_mem hf
    (lowDegree_mono (Nat.sub_le D 1) (add_comp_add_mem_lowDegree y hf))

/-- Adding to a function of degree at most `D` its value at the negated input, the sum with the
all-ones word, leaves degree at most `D - 1`: the monomials of top degree cancel. -/
theorem add_comp_not_mem_lowDegree {D : ℕ} {f : (ι → Bool) → K} (hf : f ∈ lowDegree K ι D) :
    (fun x => f x + f fun i => !x i) ∈ lowDegree K ι (D - 1) := by
  have h : (fun x : ι → Bool => f x + f fun i => !x i) =
      fun x => f x + f (x + fun _ => true) :=
    funext fun x => congrArg (f x + f ·) (funext fun i => by simp [Bool.add_eq_xor])
  exact h ▸ add_comp_add_mem_lowDegree (fun _ => true) hf

end CommRing

variable [Field K] [CharP K 2]

/-- A polynomial of degree at most `p + q + 1` at `x + y` is a sum of slices with first-input
degree at most `p` or second-input degree at most `q`. -/
theorem hasSliceDecomposition_add (p q : ℕ) :
    HasSliceDecomposition (fun x y : ι → Bool => x + y)
      (lowDegree K ι p) (lowDegree K ι q) (lowDegree K ι (p + q + 1)) := by
  classical
  have hrange : Set.range (fun S : {S : Finset ι // #S ≤ p + q + 1} => monomial K S.val) =
      monomial K '' {S | #S ≤ p + q + 1} := by
    ext f
    simp
  change HasSliceDecomposition _ _ _ (Submodule.span K (monomial K '' {S | #S ≤ p + q + 1}))
  rw [← hrange]
  apply hasSliceDecomposition_span
  intro S
  have hexpand : (fun x y : ι → Bool => monomial K S.val (x + y)) =
      ∑ T ∈ S.val.powerset, (fun x y => monomial K T x * monomial K (S.val \ T) y) := by
    funext x y
    simp only [Finset.sum_apply, monomial_add]
  rw [hexpand]
  apply (sliceSpace (lowDegree K ι p) (lowDegree K ι q)).sum_mem
  intro T hT
  by_cases hsmall : #T ≤ p
  · exact mul_mem_sliceSpace_left _ (monomial_mem_lowDegree hsmall) _
  · have hsub : T ⊆ S.val := mem_powerset.mp hT
    have hcard := card_sdiff_add_card_eq_card hsub
    have hdegree := S.property
    exact mul_mem_sliceSpace_right _ _ (monomial_mem_lowDegree (by omega))

end Cslib.BitString
