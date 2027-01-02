/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (chapter examples)

import CslibFrontier.Foundations.Data.Code.InverseEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.Concentration
import Mathlib.Data.ZMod.Basic

/-!
# Finite probability and entropy examples from Essential Coding Theory, Chapter 3
-/

open Cslib Cslib.Code Cslib.Probability.PMF Real

-- Question 3.0.1. The full binary plane has dimension two and two neighbors at distance one.
example : ∃ C : Submodule (ZMod 2) (Fin 2 → ZMod 2),
    Module.finrank (ZMod 2) C = 2 ∧ minDist (C : Set (Fin 2 → ZMod 2)) = 1 := by
  refine ⟨⊤, by simp, le_antisymm ?_ ?_⟩
  · let v : Fin 2 → ZMod 2 := ![1, 0]
    have hv : (0 : Fin 2 → ZMod 2) ≠ v := by
      intro h
      have := congrFun h 0
      simp [v] at this
    have hd : hammingDist 0 v = 1 := by decide
    simpa [hd] using minDist_le_hammingDist
      (C := ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)))
      Submodule.mem_top Submodule.mem_top hv
  · apply le_minDist_iff.mpr
    intro x _ y _ hxy
    exact_mod_cast (show 1 ≤ hammingDist x y from hammingDist_pos.mpr hxy)

-- Exercises 3.1 and 3.5. The positive-probability witness lies in the support.
example {α : Type*} [Fintype α] (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    expect p (fun x => if x ∈ s then 1 else 0) = (p.toOuterMeasure s).toReal :=
  (toOuterMeasure_toReal_eq_sum_ite p s).symm

example {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {b : ℝ} (h : expect p f ≤ b) :
    0 < (p.toOuterMeasure {x | f x ≤ b}).toReal := by
  obtain ⟨a, ha, hf⟩ := exists_mem_support_le_expect p f
  exact (toOuterMeasure_toReal_pos_iff _ _).mpr ⟨a, hf.trans h, ha⟩

-- The additive half of Theorem 3.1.12, including the empty sum.
example {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ)
    (hf : ∀ i a, a ∈ (p i).support → f i a ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    ((pi p).toOuterMeasure {x | Fintype.card ι * δ ≤
      |(∑ i, f i (x i)) - ∑ i, ∑ a, (p i a).toReal * f i a|}).toReal <
        2 * exp (-(δ ^ 2 * Fintype.card ι / 2)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_div, neg_zero, exp_zero]
    exact lt_of_le_of_lt (toOuterMeasure_toReal_le_one _ _) (by norm_num)
  · refine lt_of_le_of_lt (pi_sum_abs_sub_mean_ge_card_mul p f hf hδ.le) ?_
    refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) (by norm_num)
    linarith only [show 0 < (Fintype.card ι : ℝ) * δ ^ 2 by positivity]

-- Lemma 3.3.9 at level one, including zero decrement.
example {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    invQaryEntropy q 1 - ε ≤ invQaryEntropy q (1 - ε ^ 2 / (1 + log q)) := by
  have hl := log_pos (show 1 < (q : ℝ) by exact_mod_cast (show 1 < q from hq))
  apply invQaryEntropy_sub_le hq _ (sub_le_self _ (by positivity)) le_rfl he
  · have h := div_mul_cancel₀ (ε ^ 2) (by positivity : 1 + log q ≠ 0)
    linarith [show 0 ≤ ε ^ 2 / (1 + log q) by positivity, sq_nonneg ε]
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
