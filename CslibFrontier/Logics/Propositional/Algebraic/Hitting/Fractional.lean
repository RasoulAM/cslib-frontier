/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Certificate
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.SizeList
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.OfNSR
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Theorem 3.4, items 4 and 5: rational weights in bit size

Items 4 and 5 of Theorem 3.4 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026] pair fractional
hitting refutations (nonnegative rational weights) with Nullstellensatz refutations over twin
variables over `ℚ` whose multipliers of the clause polynomials have nonnegative coefficients, and
signed fractional hitting refutations (rational weights) with Nullstellensatz refutations over
`ℚ`, both in the bit size of Section 2.2 of the source: a rational `a / b` in lowest terms costs
`⌈log₂(1 + |a|)⌉ + ⌈log₂(1 + b)⌉` (`Cslib.Logic.PL.Hitting.ratBitCost`), a hitting refutation the
sum of the costs of its weights, and a Nullstellensatz refutation the sum of the costs of the
nonzero coefficients of its multipliers.

From hitting to Nullstellensatz refutations the construction of Corollary 3.2 is used as it is. The
multipliers of the complementarity axioms come from Lemma 3.1, which bounds every coefficient in
every additive seminorm at once by the sum of the seminorms of the coefficients of
`1 - ∑ w_i χ̂_{D_i}`, and the multipliers of the clause polynomials have sums of weights as
coefficients. Two seminorms then bound the bit size of every coefficient: the absolute value
bounds the coefficient by `1` plus the sum of the absolute values of the weights, and the distance
of `D * x` to the nearest integer, for `D` the product of the denominators of the weights, vanishes
at `1` and at every weight, so it vanishes at every coefficient, whose denominator therefore
divides `D`. With the number of monomials of Corollary 3.2 this bounds the bit size of the
refutation by `(2 B + 3) (s + (s + 1) ^ 2)` for a refutation with `s` terms of bit size `B`. The
other direction is `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr` with the bit size as
cost.

## Main definitions

* `Cslib.Logic.PL.Hitting.ratBitCost`: the bit size of a rational.
* `Cslib.Logic.PL.Hitting.ratSize`: the bit size of the weights of a list of rational terms.

## Main results

* `Cslib.Logic.PL.Hitting.exists_nsr_ratBitCost_of_isWeightedRefutation`: items 4 and 5 of
  Theorem 3.4, from hitting to Nullstellensatz refutations.
* `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_ratBitCost`: items 4 and 5 of
  Theorem 3.4, from Nullstellensatz to hitting refutations.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Section 2.2 and Theorem 3.4][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial

section BitSize

/-- The bit size of a rational `a / b` in lowest terms, `⌈log₂(1 + |a|)⌉ + ⌈log₂(1 + b)⌉`, as in
Section 2.2 of the source (`Nat.size n` is `⌈log₂(1 + n)⌉`). -/
def ratBitCost (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

variable {V : Type*}

/-- The bit size of the weights of a list of rational terms. -/
def ratSize (L : List (WeightedClause ℚ V)) : ℕ := (L.map fun t => ratBitCost t.weight).sum

end BitSize

section Sizes

/-- A rational whose denominator divides `D` and whose absolute value is at most `1 + N` has bit
size at most `Nat.size (1 + N) + 2 * Nat.size D`. -/
private theorem ratBitCost_le {c : ℚ} {D N : ℕ} (hD : 0 < D) (hden : c.den ∣ D)
    (habs : |c| ≤ 1 + N) : ratBitCost c ≤ Nat.size (1 + N) + 2 * Nat.size D := by
  have hden' : c.den ≤ D := Nat.le_of_dvd hD hden
  have hnum : c.num.natAbs ≤ (1 + N) * D := by
    have h := Cslib.ForMathlib.Rat.numerator_le_mul_den (abs_nonneg c) (n := 1 + N)
      (by push_cast; exact habs)
    rw [Rat.num_abs_eq_abs_num, Int.natAbs_abs, Rat.den_abs_eq_den] at h
    exact h.trans (Nat.mul_le_mul_left _ hden')
  unfold ratBitCost
  have h3 := Nat.size_le_size hnum
  have h4 := Nat.size_mul_le (1 + N) D
  have h5 := Nat.size_le_size hden'
  omega

end Sizes

section Denominators

/-- Multiplication by `D` followed by reduction modulo `1`. -/
private noncomputable def denHom (D : ℕ) : ℚ →+ AddCircle (1 : ℝ) where
  toFun x := (((D * x : ℚ) : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by rw [mul_add, Rat.cast_add, AddCircle.coe_add]

/-- The distance of `D * x` to the nearest integer: an additive seminorm on `ℚ` that vanishes
exactly where `D * x` is an integer. -/
private noncomputable def denSeminorm (D : ℕ) : AddGroupSeminorm ℚ :=
  (normAddGroupSeminorm (AddCircle (1 : ℝ))).comp (denHom D)

private theorem denSeminorm_eq_zero_iff {D : ℕ} {x : ℚ} :
    denSeminorm D x = 0 ↔ ∃ n : ℤ, (D : ℚ) * x = n := by
  rw [denSeminorm, AddGroupSeminorm.comp_apply, coe_normAddGroupSeminorm, norm_eq_zero]
  change (((D * x : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (((n : ℚ) : ℝ)) = ((D * x : ℚ) : ℝ) := by
      rw [← hn]
      simp
    exact_mod_cast h.symm
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn]⟩

end Denominators

section Coefficients

variable {V : Type*}

/-- A rational that every additive seminorm bounds by its value at `1` plus the sum of its values at
the weights of `L` has bit size at most `2 * ratSize L + 3`. -/
private theorem ratBitCost_le_of_forall_seminorm {L : List (WeightedClause ℚ V)} {c : ℚ}
    (hc : ∀ μ : AddGroupSeminorm ℚ, μ c ≤ μ 1 + (L.map fun t => μ t.weight).sum) :
    ratBitCost c ≤ 2 * ratSize L + 3 := by
  set D := (L.map fun t => t.weight.den).prod
  set N := (L.map fun t => t.weight.num.natAbs).sum with hNdef
  have hD : 0 < D := List.prod_pos fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    exact t.weight.den_pos
  have hDw : ∀ t ∈ L, denSeminorm D t.weight = 0 := fun t ht =>
    denSeminorm_eq_zero_iff.2 ⟨_, Rat.clearDenom_entry
      (List.dvd_prod (List.mem_map_of_mem (f := fun t => t.weight.den) ht))⟩
  have hden : c.den ∣ D := by
    have h0 : denSeminorm D c = 0 := by
      have h := hc (denSeminorm D)
      rw [(denSeminorm_eq_zero_iff (x := 1)).2 ⟨D, by simp⟩, List.sum_eq_zero fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact hDw t ht, add_zero] at h
      exact le_antisymm h (apply_nonneg _ _)
    obtain ⟨n, hn⟩ := denSeminorm_eq_zero_iff.1 h0
    exact Cslib.ForMathlib.Rat.den_dvd_of_mul_eq_intCast hn
  have habs : |c| ≤ 1 + N := by
    have h := hc (normAddGroupSeminorm ℚ)
    simp only [coe_normAddGroupSeminorm, norm_one] at h
    have hw : (L.map fun t => ‖t.weight‖).sum ≤ (N : ℝ) := by
      rw [hNdef, Nat.cast_list_sum, List.map_map]
      refine List.sum_le_sum fun t _ => ?_
      rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs, Function.comp_apply]
      exact_mod_cast Cslib.ForMathlib.Rat.abs_le_natAbs_num t.weight
    have hc' : ((|c| : ℚ) : ℝ) ≤ ((1 + N : ℚ) : ℝ) := by
      rw [Rat.cast_abs, ← Real.norm_eq_abs, Rat.norm_cast_real]
      cast_linarith
    exact_mod_cast hc'
  have hN : Nat.size (1 + N) ≤ (L.map fun t => Nat.size t.weight.num.natAbs).sum + 1 :=
    Cslib.ForMathlib.Nat.size_one_add_sum_le L fun t => t.weight.num.natAbs
  have hDs : Nat.size D ≤ (L.map fun t => Nat.size t.weight.den).sum + 1 := by
    have h := Cslib.ForMathlib.Nat.size_list_prod_le (L.map fun t => t.weight.den)
    rw [List.map_map] at h
    exact h
  have hsplit : ratSize L = (L.map fun t => Nat.size t.weight.num.natAbs).sum +
      (L.map fun t => Nat.size t.weight.den).sum := by
    rw [ratSize, ← List.sum_map_add]
    rfl
  have := ratBitCost_le hD hden habs
  omega

end Coefficients

section Fractional

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem coeffCost_le_mul_card {ι σ R : Type*} [Fintype ι] [CommSemiring R] (ν : R → ℕ)
    {M : ℕ} (P : ι → MvPolynomial σ R) (h : ∀ i m, ν ((P i).coeff m) ≤ M) :
    coeffCost ν P ≤ M * ∑ i, (P i).support.card := by
  unfold coeffCost polyCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ m ∈ (P i).support, ν ((P i).coeff m) ≤ ∑ _m ∈ (P i).support, M :=
        Finset.sum_le_sum fun m _ => h i m
    _ = M * (P i).support.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 3.4**, items 4 and 5, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from hitting
to Nullstellensatz refutations: a weighted hitting refutation of `φ` over `ℚ` with `s` terms of
width at most `W` and bit size `B` gives a Nullstellensatz refutation over twin variables over `ℚ`
of degree at most `(3 * W + 2) / 2` and bit size at most `(2 * B + 3) * (s + (s + 1) ^ 2)`, with the
coefficients of the multipliers of the clause polynomials in `A` if the weights are. With `A` the
nonnegative rationals this is item 4 (fractional hitting refutations against refutations with
nonnegative multipliers of the clause polynomials), and with `A = ⊤` item 5 (signed fractional
hitting refutations). -/
theorem exists_nsr_ratBitCost_of_isWeightedRefutation {φ : CNF V}
    {L : List (WeightedClause ℚ V)} (hL : IsWeightedRefutation φ L) {W : ℕ}
    (hW : ∀ t ∈ L, t.clause.width ≤ W) (A : Subsemiring ℚ) (hA : ∀ t ∈ L, t.weight ∈ A) :
    ∃ P : Fin (φ.toPCRPolys ℚ).length → MvPolynomial (Literal V) ℚ,
      NS.IsProof (φ.toPCRPolys ℚ) P 1 ∧ 2 * NS.degree (φ.toPCRPolys ℚ) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℚ).get i = K.toPCRPoly ℚ) → ∀ m, (P i).coeff m ∈ A) ∧
      coeffCost ratBitCost P ≤ (2 * ratSize L + 3) * (L.length + (L.length + 1) ^ 2) := by
  obtain ⟨P, h1, h3, h4, h5, hcount⟩ :=
    exists_nsr_card_support_of_isWeightedRefutation hL hW A hA
  refine ⟨P, h1, h3, h4, ?_⟩
  exact (coeffCost_le_mul_card ratBitCost P fun i m =>
    ratBitCost_le_of_forall_seminorm fun μ => h5 μ i m).trans (Nat.mul_le_mul_left _ hcount)

/-- **Theorem 3.4**, items 4 and 5, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from
Nullstellensatz to hitting refutations: a Nullstellensatz refutation over twin variables over `ℚ`
gives a weighted hitting refutation of width at most the degree whose bit size is at most the bit
size of the multipliers, with weights in `A` if the coefficients of the multipliers of the clause
polynomials are. With `A` the nonnegative rationals this is item 4, and with `A = ⊤` item 5. -/
theorem exists_isWeightedRefutation_of_nsr_ratBitCost {φ : CNF V}
    {P : Fin (φ.toPCRPolys ℚ).length → MvPolynomial (Literal V) ℚ}
    (h : NS.IsProof (φ.toPCRPolys ℚ) P 1) (A : Subsemiring ℚ)
    (hA : ∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℚ).get i = K.toPCRPoly ℚ) → ∀ m, (P i).coeff m ∈ A) :
    ∃ L : List (WeightedClause ℚ V), IsWeightedRefutation φ L ∧
      ratSize L ≤ coeffCost ratBitCost P ∧
      (∀ t ∈ L, t.clause.width ≤ NS.degree (φ.toPCRPolys ℚ) P) ∧ ∀ t ∈ L, t.weight ∈ A := by
  obtain ⟨L, hL, -, -, hw, hA', hν⟩ := exists_isWeightedRefutation_of_nsr h A hA
  exact ⟨L, hL, hν ratBitCost, hw, hA'⟩

end Fractional

end Cslib.Logic.PL.Hitting
