/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Pi
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# First weight moment of a linear code

A coordinate that is nonzero on a linear code has a surjective projection onto
the field. Its fibers therefore contribute the same number of words at each
field value.
-/

public section

namespace Cslib.Code

open Finset

/-- Each active coordinate of a linear code contributes `(q-1)/q` to the mean weight.
This is the first moment count, with the field cardinality cleared. -/
theorem card_mul_sum_hammingNorm_of_fullSupport {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (C : Submodule F (ι → F)) [Fintype C]
    (hC : ∀ i, ∃ c : C, c.val i ≠ 0) :
    Fintype.card F * (∑ c : C, hammingNorm c.val) =
      Fintype.card ι * (Fintype.card F - 1) * Fintype.card C := by
  classical
  let q := Fintype.card F
  have hcoord (i : ι) : q * #{c : C | c.val i ≠ 0} = (q - 1) * Fintype.card C := by
    let f : C →ₗ[F] F := (LinearMap.proj i).comp C.subtype
    obtain ⟨c, hc⟩ := hC i
    have hsurj : Function.Surjective f := by
      intro a
      refine ⟨(a / c.val i) • c, ?_⟩
      change a / c.val i * c.val i = a
      exact div_mul_cancel₀ _ hc
    have hz := AddMonoidHom.card_filter_eq_mul_card_of_surjective f hsurj 0
    change #{c : C | c.val i = 0} * q = Fintype.card C at hz
    have h := card_filter_add_card_filter_not (s := (univ : Finset C)) (fun c => c.val i = 0)
    rw [card_univ] at h
    have h' := congrArg (· * q) h
    rw [add_mul, hz] at h'
    rw [Nat.sub_mul, one_mul, mul_comm q _]
    exact Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans (h'.trans (mul_comm _ _)))
  have hsum : ∑ c : C, hammingNorm c.val = ∑ i : ι, #{c : C | c.val i ≠ 0} := by
    simp only [hammingNorm, card_filter]
    rw [sum_comm]
  rw [hsum, mul_sum, sum_congr rfl (fun i _ => hcoord i), sum_const,
    card_univ, smul_eq_mul, mul_assoc]

end Cslib.Code
