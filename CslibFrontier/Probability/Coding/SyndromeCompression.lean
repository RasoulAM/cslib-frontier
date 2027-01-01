/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Abel
import CslibFrontier.Probability.PMF.Event

/-!
# Compression by a linear code's syndrome

Exercise 6.11 of [GuruswamiRudraSudan2025]. For every additive noise law, the quotient by
a linear code compresses noise to the redundancy of the code. To decompress, lift the
syndrome, add a codeword, decode and subtract the estimated codeword. Averaging over
translations gives a deterministic choice. This argument makes no computational claim.
-/

public section

namespace Cslib.Code

open Finset Module Probability

variable {F : Type*} [Field F] [Finite F] {n k : ℕ}

private theorem exists_shift (μ : PMF (Fin n → F))
    (E : (Fin k → F) →ₗ[F] (Fin n → F)) (hi : Function.Injective E) (D : (Fin n → F) → Fin k → F)
    (L : (Fin n → F) → Fin n → F) (hL : ∀ x, L x - x ∈ E.range)
    {ε : ℝ} (h : ∀ m, (μ.toOuterMeasure {x | D (E m + x) ≠ m}).toReal ≤ ε) :
    ∃ m, (μ.toOuterMeasure {x | E m + L x - E (D (E m + L x)) ≠ x}).toReal ≤ ε := by
  classical
  let := Fintype.ofFinite F
  by_contra! hbad
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun m _ => (h m).trans_lt (hbad m))
  simp only [PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq] at hs
  rw [sum_comm] at hs
  conv at hs => rhs; rw [sum_comm]
  refine hs.not_ge (sum_le_sum fun x _ => le_of_eq ?_)
  obtain ⟨u, hu⟩ := hL x
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun m => ?_
  have he : E (m + u) + x = E m + L x := by rw [map_add, hu]; abel
  simp only [Equiv.coe_addRight, he]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₁ (by rw [not_ne_iff.mp h₂, ← he]; abel)).elim
  · apply (h₂ (hi ?_)).elim
    have hx := sub_eq_iff_eq_add.mp (not_ne_iff.mp h₁)
    exact add_left_cancel (a := x) (hx.symm.trans (he.symm.trans (add_comm _ _)))
  · rfl

/-- Exercise 6.11. An injective linear encoder of dimension `k` yields a linear compressor to
`n - k` symbols. The source error is at most the maximal channel error, with no loss in exponent. -/
theorem exists_syndrome_compression (μ : PMF (Fin n → F))
    (E : (Fin k → F) →ₗ[F] (Fin n → F)) (hi : Function.Injective E)
    (D : (Fin n → F) → Fin k → F) {ε : ℝ}
    (h : ∀ m, (μ.toOuterMeasure {x | D (E m + x) ≠ m}).toReal ≤ ε) :
    ∃ (S : (Fin n → F) →ₗ[F] (Fin (n - k) → F)) (T : (Fin (n - k) → F) → Fin n → F),
      (μ.toOuterMeasure {x | T (S x) ≠ x}).toReal ≤ ε := by
  let C := E.range
  let e : ((Fin n → F) ⧸ C) ≃ₗ[F] (Fin (n - k) → F) := LinearEquiv.ofFinrankEq _ _ (by
    have ht := Submodule.finrank_quotient_add_finrank C
    have hr : finrank F C = k := by rw [LinearMap.finrank_range_of_inj hi]; simp
    rw [hr, finrank_pi, Fintype.card_fin] at ht
    rw [finrank_pi, Fintype.card_fin]
    omega)
  let S := e.toLinearMap.comp C.mkQ
  have hs : Function.Surjective S := e.surjective.comp C.mkQ_surjective
  obtain ⟨B, hb⟩ := hs.hasRightInverse
  have hl (x) : B (S x) - x ∈ E.range :=
    (Submodule.Quotient.eq C).mp (e.injective (hb (S x)))
  obtain ⟨m, hm⟩ := exists_shift μ E hi D (fun x => B (S x)) hl h
  exact ⟨S, fun s => E m + B s - E (D (E m + B s)), hm⟩

end Cslib.Code
