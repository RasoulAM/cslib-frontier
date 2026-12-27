/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode

/-!
# Alternant representation of linear codes

The columns of a parity-check matrix for a code of distance at least three
are distinct and nonzero. Reading these columns as elements of an extension
field makes them the locators and multipliers of a designed-distance-two
alternant code.

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.23, p. 174][Roth2006]
-/

public section

namespace Cslib.Code

open Matrix Finset
open Cslib.BitString (orthogonal orthogonal_orthogonal finrank_orthogonal_add_finrank)

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
  [DecidableEq F] [FiniteDimensional F E]

/-- A linear code of minimum distance at least three is a designed-distance-two
alternant code over an extension of degree equal to its redundancy. One can
use the same field elements as locators and check multipliers
[Roth2006], Problem 5.23. -/
theorem exists_alternantCode_eq_of_three_le_minDist (C : Submodule F (ι → F))
    (hd : 3 ≤ minDist (C : Set (ι → F)))
    (hE : Module.finrank F E = Fintype.card ι - Module.finrank F C) :
    ∃ α : ι → E, Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ alternantCode F α α 2 = C := by
  classical
  let W := orthogonal C
  let b := Module.finBasis F W
  let H := Matrix.of fun i j => (b i : ι → F) j
  have hH : parityCheckCode H = C := by
    have hrow : LinearMap.range H.transpose.mulVecLin = W := by
      rw [Matrix.range_mulVecLin, Matrix.col_transpose]
      change Submodule.span F (Set.range (fun i => W.subtype (b i))) = W
      rw [Set.range_comp', ← Submodule.map_span, b.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    rw [← orthogonal_orthogonal (parityCheckCode H), orthogonal_parityCheckCode, hrow,
      orthogonal_orthogonal]
  have hweight := (le_minDist_iff_hammingNorm C).mp hd
  have hshort {x : ι → F} (hx : H *ᵥ x = 0) (hw : hammingNorm x ≤ 2) : x = 0 := by
    by_contra hx0
    have hmem : x ∈ C := hH ▸ mem_parityCheckCode.mpr hx
    have hge : (3 : ℕ∞) ≤ (2 : ℕ) := (hweight x hmem hx0).trans (by exact_mod_cast hw)
    exact (by decide : ¬ (3 : ℕ∞) ≤ (2 : ℕ)) hge
  have hcol (i) : H.col i ≠ 0 := by
    intro hi
    have hs : H *ᵥ Pi.single i 1 = 0 := (mulVec_single_one H i).trans hi
    have hz := hshort hs (by
      rw [hammingNorm]
      calc
        _ ≤ ({i} : Finset ι).card := card_le_card fun j hj => by
          rw [mem_filter_univ] at hj
          simpa only [mem_singleton] using by
            by_contra h
            exact hj (Pi.single_eq_of_ne h _)
        _ ≤ _ := by simp)
    simpa using congrFun hz i
  have hinj : Function.Injective H.col := by
    intro i j hij
    by_contra hne
    have hs : H *ᵥ (Pi.single i 1 - Pi.single j 1) = 0 := by
      rw [mulVec_sub, mulVec_single_one, mulVec_single_one, hij, sub_self]
    have hz := hshort hs (by
      rw [hammingNorm]
      calc
        _ ≤ ({i, j} : Finset ι).card := card_le_card fun k hk => by
          rw [mem_filter_univ] at hk
          by_contra h
          simp only [mem_insert, mem_singleton, not_or] at h
          exact hk (by simp only [Pi.sub_apply, Pi.single_eq_of_ne h.1,
            Pi.single_eq_of_ne h.2, sub_self])
        _ ≤ _ := by simp [hne])
    simpa [hne] using congrFun hz i
  have hW : Module.finrank F W + Module.finrank F C = Fintype.card ι :=
    finrank_orthogonal_add_finrank C
  let e : (Fin (Module.finrank F W) → F) ≃ₗ[F] E :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hE]; omega)
  let α (i : ι) := e (H.col i)
  refine ⟨α, e.injective.comp hinj,
    fun i hi => hcol i (e.injective (hi.trans e.map_zero.symm)), ?_⟩
  ext x
  rw [← hH, mem_parityCheckCode, alternantCode, mem_subfieldSubcode,
    mem_parityCheckCode_grsParityCheck]
  have hsum : ∑ i, algebraMap F E (x i) * α i = e (H *ᵥ x) := by
    rw [Matrix.mulVec_eq_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show MulOpposite.op (x i) • H.transpose i = x i • H.col i by
      ext j
      exact mul_comm _ _, e.map_smul, Algebra.smul_def]
  simp only [show 2 - 1 = 1 by decide, Nat.lt_one_iff, forall_eq, pow_zero, mul_one,
    Pi.mul_apply, hsum]
  exact e.map_eq_zero_iff

end Cslib.Code
