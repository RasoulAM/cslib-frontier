/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import CslibFrontier.Computability.SetCircuit.Hardness.Constructible
import CslibFrontier.Computability.SetCircuit.Hardness.NumberTheory
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Constructible families of double powers

Parts (c) and (d) of Lemma 4.7 of [Anonymous][Anonymous2026SetCircuits]: the family
`{Pow, PP, Q3 * V}` is purely `(1, 0)`-constructible, and adding the divisor sets of finitely many
sets `dplus R` with `R` a residue class above a threshold `r₀ ≥ 4` costs a second complex
multiplication.

The number theory behind these statements (the description of `PP` through `Q3 * V`, ultimately
periodic selections of double powers, and `dpow r + 2 ∈ V`) is proved in
`CslibFrontier.Computability.SetCircuit.Hardness.NumberTheory`; here we only assemble circuits.

We prove that `Pow = V \ (Q₁ * V)` for the odd elements `Q₁` of `V` above `1`
(`Pow_eq_V_diff_mul_V`).

## Main results

* `Cslib.SetCircuit.Hardness.Pow_eq_V_diff_mul_V`.
* `Cslib.SetCircuit.Hardness.purelyConstructible_Pow_PP_Q3`: Lemma 4.7 (c).
* `Cslib.SetCircuit.Hardness.purelyConstructible_Pow_PP_Q3_dplus`: Lemma 4.7 (d).

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise

/-- An element of `V` without a divisor among the odd elements of `V` above `1` is a power of
two, and conversely. -/
theorem Pow_eq_V_diff_mul_V : Pow = V \ ({w | w ∈ V ∧ Odd w ∧ 1 < w} * V) := by
  ext n
  simp only [Pow, Set.mem_range, Set.mem_sdiff, Set.mem_mul, V, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨by positivity, fun h => ?_⟩, ?_⟩
    · have := Nat.prime_seven.dvd_of_dvd_pow h
      omega
    · rintro ⟨w, ⟨-, hodd, h1⟩, v, -, hwv⟩
      obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨v, hwv.symm⟩
      cases m with
      | zero => simp at h1
      | succ m => simp [pow_succ, Nat.odd_iff] at hodd
  · rintro ⟨⟨hpos, h7⟩, hn⟩
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    by_cases hm1 : m = 1
    · exact ⟨e, by simp [hm1]⟩
    · refine absurd ⟨m, ⟨⟨hm.pos, fun h => h7 (h.mul_left _)⟩, hm, ?_⟩, 2 ^ e,
        ⟨by positivity, fun h => h7 (h.mul_right _)⟩, by ring⟩ hn
      have := hm.pos
      omega

private theorem ultimatelyPeriodic_Q1 : UltimatelyPeriodic {w | w ∈ V ∧ Odd w ∧ 1 < w} :=
  ⟨2, 14, by norm_num, fun n _ => by
    simp only [V, Set.mem_ofPred_eq, Nat.odd_iff]; omega⟩

private theorem ultimatelyPeriodic_Q3 : UltimatelyPeriodic Q3 :=
  .of_forall (p := 28) (by norm_num) fun n => by simp only [Q3, V, Set.mem_ofPred_eq]; omega

/-- **Lemma 4.7 (c)**: the family `{Pow, PP, Q3 * V}` is purely `(1, 0)`-constructible. The
number-theoretic description of `PP` is `PP_eq`. -/
theorem purelyConstructible_Pow_PP_Q3 :
    PurelyConstructible 1 0 {Pow, PP, Q3 * V} := by
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Set ℕ, Q1 = {w | w ∈ V ∧ Odd w ∧ 1 < w} := ⟨_, rfl⟩
  have h0 := ((purelyConstructible_empty 0 0).insert_of_ultimatelyPeriodic
    (hQ1 ▸ ultimatelyPeriodic_Q1)).insert_of_ultimatelyPeriodic ultimatelyPeriodic_Q3
  have h1 := h0.union_range_mul_V (X := ![Q1, Q3]) (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp only [hQ1] <;> exact fun w hw => hw.1)
  have h2 := (h1.insert_of_ultimatelyPeriodic ultimatelyPeriodic_V).insert_compl
    (X := Q1 * V) (by simp)
  have h3 := h2.insert_inter (X := V) (Y := (Q1 * V)ᶜ) (by simp) (by simp)
  have h4 := h3.insert_compl (X := Q3 * V) (by simp)
  have h5 := h4.insert_inter (X := V) (Y := (Q3 * V)ᶜ) (by simp) (by simp)
  have h6 := h5.insert_affine (X := V ∩ (Q3 * V)ᶜ) (by simp) 3 1
  have h7 := (h6.insert_of_ultimatelyPeriodic (ultimatelyPeriodic_le (2 ^ 16))).insert_inter
    (X := V ∩ (Q1 * V)ᶜ) (Y := affine 3 1 (V ∩ (Q3 * V)ᶜ)) (by simp) (by simp)
  have h8 := h7.insert_inter (X := V ∩ (Q1 * V)ᶜ ∩ affine 3 1 (V ∩ (Q3 * V)ᶜ))
    (Y := {n | 2 ^ 16 ≤ n}) (by simp) (by simp)
  have hPow : Pow = V ∩ (Q1 * V)ᶜ := by rw [hQ1]; exact Pow_eq_V_diff_mul_V
  have hPP : PP = V ∩ (Q1 * V)ᶜ ∩ affine 3 1 (V ∩ (Q3 * V)ᶜ) ∩ {n | 2 ^ 16 ≤ n} := by
    rw [PP_eq, hPow]; rfl
  refine h8.subset ?_
  rw [hPP, hPow]
  intro X hX
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl <;> simp

private theorem dplus_eq {r₀ π c : ℕ} (hr₀ : 4 ≤ r₀) {U : Set ℕ}
    (hU : dpow '' {j | 4 ≤ j ∧ j % π = c % π} = PP ∩ U) :
    dplus {r | r₀ < r ∧ r % π = c % π} = affine 1 2 (PP ∩ U ∩ {n | dpow r₀ < n}) := by
  rw [← hU]
  ext n
  simp only [dplus, affine, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨dpow r, ⟨⟨r, ⟨by omega, h2⟩, rfl⟩, dpow_lt_dpow.2 h1⟩, by ring⟩
  · rintro ⟨_, ⟨⟨r, ⟨-, h2⟩, rfl⟩, hlt⟩, rfl⟩
    exact ⟨r, ⟨dpow_lt_dpow.1 hlt, h2⟩, by ring⟩

/-- **Lemma 4.7 (d)**: for finitely many residue classes `R i = {r | r₀ i < r, r ≡ c i (mod π i)}`
with `r₀ i ≥ 4` and `π i ≥ 1`, the family `{Pow, PP, Q3 * V} ∪ {dplus (R i) * V}` is purely
`(2, 0)`-constructible. The number theory used is `PP_eq`, `exists_up_dpow_mod` and
`dpow_add_two_mem_V`. -/
theorem purelyConstructible_Pow_PP_Q3_dplus {ι : Type*} [Finite ι] (r₀ π c : ι → ℕ)
    (hr₀ : ∀ i, 4 ≤ r₀ i) (hπ : ∀ i, 1 ≤ π i) :
    PurelyConstructible 2 0 ({Pow, PP, Q3 * V} ∪
      Set.range fun i => dplus {r | r₀ i < r ∧ r % π i = c i % π i} * V) := by
  set R : ι → Set ℕ := fun i => {r | r₀ i < r ∧ r % π i = c i % π i}
  have h1 := purelyConstructible_Pow_PP_Q3.union_range (f := fun i => dplus (R i))
    fun i G hG hG' => by
      obtain ⟨U, hU, hUeq⟩ := exists_up_dpow_mod (c := c i) (hπ i)
      have hPP : PP ∈ G := hG (by simp)
      have g := ((hG'.insert_of_ultimatelyPeriodic hU).insert_inter (X := PP) (Y := U)
        (Set.mem_insert_of_mem _ hPP) (Set.mem_insert_self _ _)).insert_of_ultimatelyPeriodic
        (ultimatelyPeriodic_lt (dpow (r₀ i)))
      have g := (g.insert_inter (X := PP ∩ U) (Y := {n | dpow (r₀ i) < n}) (by simp)
        (by simp)).insert_affine (X := PP ∩ U ∩ {n | dpow (r₀ i) < n}) (by simp) 1 2
      refine g.subset (Set.insert_subset ?_ ?_)
      · rw [dplus_eq (hr₀ i) hUeq]
        exact Set.mem_insert_self _ _
      · intro X hX
        simp [hX]
  have h2 := h1.union_range_mul_V (X := fun i => dplus (R i)) (fun i => Or.inr ⟨i, rfl⟩)
    fun i => by
      rintro _ ⟨r, -, rfl⟩
      exact dpow_add_two_mem_V r
  exact h2.subset (Set.union_subset_union Set.subset_union_left le_rfl)

end Cslib.SetCircuit.Hardness
