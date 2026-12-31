/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Integer programming by tropical coefficient extraction

In [MaclaganSturmfels2014], §1.2, each column contributes one monomial. Choosing it
`u j` times adds that many copies of its exponent and cost. The multinomial coefficient
is positive and hence one in the min-plus semiring, even when columns repeat.

Taking a power fixes the number of choices. Equal positive column sums force this
count on every feasible solution. Positivity matters: a zero column can be repeated
arbitrarily often without changing the target.
-/

public section

namespace Cslib.Algorithms.Tropical

open Finset MinTropical MvPolynomial

variable {I J G : Type*} [Fintype J]
  [AddCancelCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]
  (A : Matrix I J ℕ) (w : J → G) (b : I → ℕ)

section Expansion

variable [Finite I]

/-- The min-plus generating polynomial (1.2.5), with one term per column of `A`. -/
@[expose] noncomputable def columnPolynomial : MvPolynomial I (MinTropical (WithTop G)) :=
  ∑ j, monomial (Finsupp.equivFunOnFinite.symm fun i => A i j) (trop (w j : WithTop G))

private theorem prod_column_powers (u : J → ℕ) :
    (∏ j, (monomial (Finsupp.equivFunOnFinite.symm fun i => A i j)
      (trop (w j : WithTop G))) ^ u j) =
    monomial (Finsupp.equivFunOnFinite.symm (A.mulVec u))
      (trop ((∑ j, u j • w j : G) : WithTop G)) := by
  simp only [monomial_pow, ← monomial_sum_prod]
  have he : (∑ j, u j • Finsupp.equivFunOnFinite.symm (fun i => A i j)) =
      Finsupp.equivFunOnFinite.symm (A.mulVec u) := by
    ext i
    rw [← FunLike.evalAddMonoidHom_apply, map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, smul_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  rw [he]
  congr 1
  · change _ = trop (WithTop.addHom (∑ j, u j • w j))
    rw [map_sum, trop_sum]
    exact prod_congr rfl fun j _ => by
      rw [map_nsmul, trop_nsmul]
      rfl

/-- A finite cost bound on the coefficient is equivalent to an integer certificate
with exactly `m` columns, counted with multiplicity. This needs no grading assumption. -/
theorem coeff_pow_le_iff (m : ℕ) (c : G) :
    untrop ((columnPolynomial A w ^ m).coeff (Finsupp.equivFunOnFinite.symm b)) ≤
      (c : WithTop G) ↔
    ∃ u : J → ℕ, ∑ j, u j = m ∧ A.mulVec u = b ∧ ∑ j, u j • w j ≤ c := by
  classical
  rw [columnPolynomial, sum_pow_eq_sum_piAntidiag, coeff_sum, Finset.untrop_sum',
    Finset.inf_le_iff (WithTop.coe_lt_top c)]
  apply exists_congr
  intro u
  have hcast : (Nat.multinomial univ u : MinTropical (WithTop G)) = 1 := by
    change (if Nat.multinomial univ u = 0 then 0 else 1 : MinTropical (WithTop G)) = _
    exact ite_eq_right (Nat.multinomial_pos _ _).ne'
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Function.comp_apply,
    prod_column_powers, ← C_eq_natCast, coeff_C_mul, hcast, one_mul, coeff_monomial,
    Equiv.apply_eq_iff_eq]
  by_cases h : A.mulVec u = b
  · simp [h]
  · simp [h, Ne.symm h]

end Expansion

variable [Fintype I]

/-- Positive common column sum forces the number of chosen columns. -/
private theorem sum_eq_of_mulVec_eq {a m : ℕ} (ha : 0 < a) (hA : ∀ j, ∑ i, A i j = a)
    (hb : ∑ i, b i = m * a) {u : J → ℕ} (hu : A.mulVec u = b) : ∑ j, u j = m := by
  apply Nat.eq_of_mul_eq_mul_right ha
  rw [← hb, ← hu, sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => A i j * u j)]
  exact sum_congr rfl fun j _ => by rw [← sum_mul, hA, mul_comm]

/-- Proposition 1.2.3 in threshold form, adding positivity of the common column sum. -/
theorem coeff_pow_le_iff_of_column_sum {a m : ℕ} (ha : 0 < a)
    (hA : ∀ j, ∑ i, A i j = a) (hb : ∑ i, b i = m * a) (c : G) :
    untrop ((columnPolynomial A w ^ m).coeff (Finsupp.equivFunOnFinite.symm b)) ≤
      (c : WithTop G) ↔ ∃ u : J → ℕ, A.mulVec u = b ∧ ∑ j, u j • w j ≤ c := by
  rw [coeff_pow_le_iff]
  exact ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, hu, hc⟩ =>
    ⟨u, sum_eq_of_mulVec_eq A b ha hA hb hu, hu, hc⟩⟩

/-- Proposition 1.2.3 with the necessary positive column sum. The coefficient gives
the attained optimum. -/
theorem coeff_pow_eq_iff_isLeast {a m : ℕ} (ha : 0 < a)
    (hA : ∀ j, ∑ i, A i j = a) (hb : ∑ i, b i = m * a) (c : G) :
    untrop ((columnPolynomial A w ^ m).coeff (Finsupp.equivFunOnFinite.symm b)) =
      (c : WithTop G) ↔
    IsLeast ((fun u : J → ℕ => ∑ j, u j • w j) '' {u | A.mulVec u = b}) c := by
  have spec := coeff_pow_le_iff_of_column_sum A w b ha hA hb
  constructor
  · intro he
    have low (u : J → ℕ) (hu : A.mulVec u = b) : c ≤ ∑ j, u j • w j :=
      WithTop.coe_le_coe.mp (he.ge.trans ((spec _).mpr ⟨u, hu, le_rfl⟩))
    obtain ⟨u, hu, hc⟩ := (spec c).mp he.le
    refine ⟨⟨u, hu, hc.antisymm (low u hu)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact low v hv
  · rintro ⟨⟨u, hu, rfl⟩, hl⟩
    obtain ⟨v, hv, _⟩ := WithTop.le_coe_iff.mp ((spec _).mpr ⟨u, hu, le_rfl⟩)
    obtain ⟨t, ht, htv⟩ := (spec v).mp hv.le
    exact le_antisymm ((spec _).mpr ⟨u, hu, le_rfl⟩)
      ((WithTop.coe_le_coe.mpr ((hl ⟨t, ht, rfl⟩).trans htv)).trans hv.ge)

/-- Tropical zero (infinite cost) detects an infeasible right-hand side. -/
theorem coeff_pow_eq_top_iff {a m : ℕ} (ha : 0 < a)
    (hA : ∀ j, ∑ i, A i j = a) (hb : ∑ i, b i = m * a) :
    untrop ((columnPolynomial A w ^ m).coeff (Finsupp.equivFunOnFinite.symm b)) = ⊤ ↔
      ¬ ∃ u : J → ℕ, A.mulVec u = b := by
  have spec := coeff_pow_le_iff_of_column_sum A w b ha hA hb
  constructor
  · rintro he ⟨u, hu⟩
    exact WithTop.not_top_le_coe _ (he.ge.trans ((spec _).mpr ⟨u, hu, le_rfl⟩))
  · intro h
    by_contra hn
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hn
    obtain ⟨u, hu, _⟩ := (spec c).mp hc.ge
    exact h ⟨u, hu⟩

end Cslib.Algorithms.Tropical
