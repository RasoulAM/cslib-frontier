/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Fin

/-!
# Pointwise and interval bounds for finite averages

A uniform average belongs to any closed interval containing all the values.
For nonnegative summands each value is bounded in terms of the average.
-/

public section

namespace Cslib.ForMathlib.Fintype

open _root_.Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Uniform averaging preserves membership in a closed interval. -/
theorem expect_mem_Icc [Nonempty α] {f : α → ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) : (𝔼 x, f x) ∈ Set.Icc a b :=
  ⟨le_expect univ_nonempty fun x _ => (hf x).1, expect_le univ_nonempty fun x _ => (hf x).2⟩

/-- A single summand is at most the population size times the mean. -/
theorem le_card_mul_expect (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (i : α) :
    f i ≤ Fintype.card α * (𝔼 j, f j) := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun j _ => hf j) (mem_univ _)

/-- Fourth-moment bounds control the mixed second moment by Cauchy–Schwarz. -/
theorem expect_sq_mul_sq_le (f g : α → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : (𝔼 x, f x ^ 4) ≤ a ^ 2)
    (hg : (𝔼 x, g x ^ 4) ≤ b ^ 2) : (𝔼 x, f x ^ 2 * g x ^ 2) ≤ a * b := by
  refine (Real.expect_mul_le_sqrt_mul_sqrt univ (fun x => f x ^ 2)
    (fun x => g x ^ 2)).trans ?_
  simp only [← pow_mul, show 2 * 2 = 4 by rfl]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha, hf⟩) (Real.sqrt_le_iff.mpr ⟨hb, hg⟩)
    (Real.sqrt_nonneg _) ha

/-- The uniform average of a Boolean indicator is nonnegative. -/
theorem expect_boole_nonneg {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : α → Prop) [DecidablePred p] :
    0 ≤ 𝔼 i, (if p i then (1 : 𝕜) else 0) :=
  expect_nonneg fun _ _ => by split_ifs <;> positivity

/-- Pointwise implication gives monotonicity for uniform indicator averages. -/
theorem expect_boole_mono {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ i, p i → q i) :
    (𝔼 i, if p i then (1 : 𝕜) else 0) ≤ 𝔼 i, if q i then (1 : 𝕜) else 0 :=
  expect_le_expect fun i _ => by
    by_cases hp : p i
    · simp [hp, h i hp]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> positivity

/-- Finite union bound for uniform indicator averages. -/
theorem expect_boole_exists_le {κ 𝕜 : Type*} [Fintype κ] [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (p : κ → α → Prop) [∀ k, DecidablePred (p k)]
    [DecidablePred fun i => ∃ k, p k i] :
    (𝔼 i, if ∃ k, p k i then (1 : 𝕜) else 0) ≤ ∑ k : κ, 𝔼 i, if p k i then (1 : 𝕜) else 0 := by
  rw [← expect_sum_comm]
  refine expect_le_expect fun i _ => ?_
  by_cases h : ∃ k, p k i
  · obtain ⟨k₀, hk₀⟩ := h
    rw [ite_eq_left ⟨k₀, hk₀⟩]
    calc (1 : 𝕜) = if p k₀ i then 1 else 0 := by rw [ite_eq_left hk₀]
      _ ≤ ∑ k : κ, if p k i then (1 : 𝕜) else 0 :=
        single_le_sum (f := fun k => if p k i then (1 : 𝕜) else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ k₀)
  · rw [ite_eq_right h]
    exact _root_.Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Complement rule for uniform indicator averages: `𝔼 [¬p] = 1 - 𝔼 [p]`. -/
theorem expect_boole_not {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Nonempty α]
    (p : α → Prop) [DecidablePred p] :
    (𝔼 i : α, if ¬p i then (1 : 𝕜) else 0) = 1 - 𝔼 i : α, if p i then (1 : 𝕜) else 0 := by
  have h1 : (𝔼 i : α, if ¬p i then (1 : 𝕜) else 0) + (𝔼 i : α, if p i then (1 : 𝕜) else 0) = 1 := by
    rw [← expect_add_distrib]
    refine (expect_congr rfl fun i _ => ?_).trans (expect_const univ_nonempty 1)
    by_cases hp : p i <;> simp [hp]
  exact eq_sub_of_add_eq h1

/-- Uniform average of a Boolean indicator is at most `1`. -/
theorem expect_boole_le_one {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : α → Prop) [DecidablePred p] :
    (𝔼 i : α, if p i then (1 : 𝕜) else 0) ≤ 1 := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · simp [univ_eq_empty]
  · exact expect_le univ_nonempty fun i _ => by split_ifs <;> norm_num

end Cslib.ForMathlib.Fintype

namespace Cslib.ForMathlib.Fin

open _root_.Finset
open scoped BigOperators

/-- Splitting off coordinate `i` of a tuple on `Fin (n + 1)`: the uniform average over
`(j : Fin (n + 1)) → α j` is the iterated average over `α i` and the remaining coordinates. -/
theorem expect_univ_insertNth {n : ℕ} {α : Fin (n + 1) → Type*} [∀ j, Fintype (α j)]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (i : Fin (n + 1))
    (f : ((j : Fin (n + 1)) → α j) → M) :
    𝔼 x, f x = 𝔼 a : α i, 𝔼 y : (j : Fin n) → α (i.succAbove j), f (i.insertNth a y) := by
  rw [← Fintype.expect_equiv (Fin.insertNthEquiv α i) (fun p ↦ f (i.insertNth p.1 p.2)) f
    (fun _ ↦ rfl), Fintype.expect_prod_type]

/-- Uniform probability on `Fin q` of falling strictly below `a ≤ q`. -/
theorem expect_fin_lt {q a : ℕ} (ha : a ≤ q) :
    (𝔼 d : Fin q, if (d : ℕ) < a then (1 : ℝ) else 0) = (a : ℝ) / q := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]
  suffices h : (Finset.univ.filter fun d : Fin q => (d : ℕ) < a).card = a by rw [h]
  conv_rhs => rw [← Finset.card_range a]
  exact Finset.card_bij (fun d _ => d.val)
    (fun _ hd => Finset.mem_range.mpr (Finset.mem_filter.mp hd).2)
    (fun _ _ _ _ h => Fin.ext h) fun k hk =>
      ⟨⟨k, (Finset.mem_range.mp hk).trans_le ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

end Cslib.ForMathlib.Fin
