/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BCHCode
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
public import CslibFrontier.Init
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Generators and duals of cyclic Reed–Solomon codes

Let `α` have multiplicative order `n` in a field `E`. The code `bchCode E n α b δ` over `E` itself
is the Reed–Solomon code of length `n` with the roots `α ^ b, …, α ^ (b + δ - 2)`. Its generator
polynomial has no zero coefficient up to its degree, and its dual is a code of the same kind.

## Main results

* `Cslib.Code.coeff_prod_X_sub_C_pow_ne_zero`: the coefficients of the generator are nonzero.
* `Cslib.Code.orthogonal_bchCode_self`: the dual code.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 8.5, p. 257][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial BerlekampMasseyBCHForney Finset

variable {E : Type*} [Field E] {α : E} {n : ℕ}

/-- The coefficients of the generator polynomial of a Reed–Solomon code are nonzero up to its
degree `r` ([Roth2006], Problem 8.5(1), p. 257). A zero coefficient would give a codeword of weight
at most `r` in a code of minimum distance at least `r + 1`. -/
theorem coeff_prod_X_sub_C_pow_ne_zero (hα : orderOf α = n) (b : ℕ) {r : ℕ} (hr : r < n)
    {i : ℕ} (hi : i ≤ r) :
    (∏ j ∈ range r, (X - C (α ^ (b + j)))).coeff i ≠ 0 := by
  classical
  set g := ∏ j ∈ range r, (X - C (α ^ (b + j)))
  have hm : g.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hd : g.natDegree = r := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (α ^ (b + j))]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  intro h0
  have hgen : rootGenerator E (bchRoots α b (r + 1)) = g :=
    rootGenerator_bchRoots_self_eq_prod hα b (by simpa using hr.le)
  let c := polyToWordF n g
  have hw : wordToPolyF c = g := wordToPolyF_polyToWordF_eq_self (.inr (by omega))
  have hcoeff (k : Fin n) : c k = g.coeff k := by rw [← hw, wordToPolyF_coeff, dite_eq_left k.isLt]
  have hc : c ∈ bchCode E n α b (r + 1) := by
    rw [bchCode, hgen, mem_cyclicCodeOfGen_iff, hw]
  have hne : c ≠ 0 := fun h => hm.ne_zero (by rw [← hw, h]; simp [wordToPolyF])
  have hle : r + 1 ≤ hammingNorm c := by
    have h1 := le_minDist_bchCode E hα b (r + 1)
    have h2 := le_minDist_iff.mp h1 c hc 0 (zero_mem _) hne
    rw [hammingDist_zero_right] at h2
    exact_mod_cast h2
  have hsub : (univ.filter fun k => c k ≠ 0).image Fin.val ⊆ (range (r + 1)).erase i := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    have hj' : g.coeff j ≠ 0 := hcoeff j ▸ (mem_filter.mp hj).2
    refine mem_erase.mpr ⟨fun h => hj' (h ▸ h0), mem_range.mpr ?_⟩
    have := le_natDegree_of_ne_zero hj'
    omega
  have := card_le_card hsub
  rw [card_image_of_injective _ Fin.val_injective, card_erase_of_mem (mem_range.mpr (by omega)),
    card_range] at this
  have h3 : hammingNorm c = (univ.filter fun k => c k ≠ 0).card := rfl
  omega

/-- The dual of the Reed–Solomon code with the `δ - 1` roots `α ^ b, α ^ (b + 1), …` has the `k`
roots `α ^ (1 - b), α ^ (2 - b), …, α ^ (k - b)` ([Roth2006], Problem 8.5(2), p. 257). The exponent
`1 - b` is given by any natural number `b'` with `b + b' ≡ 1` modulo the length. -/
theorem orthogonal_bchCode_self (hα : orderOf α = n)
    {b b' : ℕ} (hb : b + b' ≡ 1 [MOD n]) {δ k : ℕ} (hk : δ - 1 + k = n) :
    Cslib.BitString.orthogonal (bchCode E n α b δ) = bchCode E n α b' (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hint : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hrow (j : ℕ) (hj : j < k) :
      (fun i : Fin n => (α ^ (b' + j)) ^ i.val) ∈ bchCode E n α b δ := by
    rw [mem_bchCode_iff]
    intro l hl
    have hne : α ^ (1 + j + l) ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hmod : α ^ (b + l + (b' + j)) = α ^ (1 + j + l) := by
      rw [show b + l + (b' + j) = b + b' + (j + l) by ring, add_assoc 1]
      exact pow_eq_pow_of_modEq (hb.add_right _) hp.pow_eq_one
    have h : aeval (α ^ (b + l)) (wordToPolyF fun i : Fin n => (α ^ (b' + j)) ^ i.val) =
        ∑ i ∈ range n, (α ^ (1 + j + l)) ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (α ^ (1 + j + l)) ^ i)]
      simp only [wordToPolyF, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_pow, ← pow_add, add_comm (b' + j), hmod]
    rw [h, geom_sum_eq hne, pow_right_comm, hp.pow_eq_one, one_pow, sub_self, zero_div]
  refine Submodule.eq_of_le_of_finrank_eq (fun c hc => ?_) ?_
  · rw [mem_bchCode_iff]
    intro j hj
    have h := Cslib.BitString.mem_orthogonal.mp hc _ (hrow j (by omega))
    simpa [wordToPolyF, aeval_monomial, dotProduct, mul_comm] using h
  · have h := Cslib.BitString.finrank_orthogonal_add_finrank (bchCode E n α b δ)
    rw [Fintype.card_fin, finrank_bchCode E n hint, natDegree_rootGenerator_bchRoots_self hα b
      (by omega)] at h
    rw [finrank_bchCode E n hint, natDegree_rootGenerator_bchRoots_self hα b' (by omega)]
    omega

end Cslib.Code
