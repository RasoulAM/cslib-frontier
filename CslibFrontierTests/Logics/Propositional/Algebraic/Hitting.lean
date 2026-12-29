/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.Hitting

/-! # Tests for weighted hitting refutations with a tautological term

The opposite unit clauses `x` and `¬x` refute the one-variable CNF `[x, ¬x]`. Adding the
tautological weakening `x ∨ ¬x` of `x` with any nonzero weight keeps a weighted hitting refutation:
the tautology is falsified by no assignment, so it contributes `0` to `weightSum`, even at the
assignment that agrees with its partial assignment `cubeOf`. The conversion to a Nullstellensatz
refutation drops it. The next example runs Theorem 3.3 both ways on the two unit clauses, and the
last ones run items 4 and 5 of Theorem 3.4 both ways on a fractional hitting refutation. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.Hitting

open Cslib.Logic.PL Cslib.Logic.PL.Hitting

/-- The CNF `x ∧ ¬x` on one variable. -/
def units : CNF Unit := [[((), true)], [((), false)]]

/-- The tautological weakening `x ∨ ¬x` of the clause `x`. -/
def taut : Clause Unit := [((), true), ((), false)]

/-- The two unit clauses with weight `1`, and the tautology with weight `5`. -/
def terms : List (WeightedClause ℤ Unit) := [⟨1, [((), true)]⟩, ⟨1, [((), false)]⟩, ⟨5, taut⟩]

/-- The tautology is satisfied by every assignment. -/
example (σ : Unit → Bool) : taut.eval σ = true := by
  cases h : σ () <;> simp [taut, Clause.eval, Literal.eval, h]

/-- The partial assignment of the tautology fixes `x` to `false`, so the assignment `x = false`
agrees with it, although the tautology is not falsified there. -/
example : (cubeOf taut).Agrees (fun _ => false) ∧ taut.eval (fun _ => false) = true := by
  refine ⟨fun v b hb => ?_, by simp [taut, Clause.eval, Literal.eval]⟩
  have hb' : b = false := by simpa [cubeOf, taut, eq_comm] using hb
  simp [hb']

theorem terms_isWeightedRefutation : IsWeightedRefutation units terms where
  weight_ne_zero t ht := by
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  weakens t ht := by
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨[((), true)], by simp [units], fun l hl => hl⟩
    · exact ⟨[((), false)], by simp [units], fun l hl => hl⟩
    · exact ⟨[((), true)], by simp [units], fun l hl => by simp_all [taut]⟩
  weightSum_eq_one σ := by
    cases h : σ () <;> simp [weightSum, terms, taut, Clause.eval, Literal.eval, h]

/-- The weighted refutation, tautology included, gives a Nullstellensatz refutation of `units`
over `ℤ` of size at most `3 * 4 ^ 2` whose coefficients have magnitude at most `1 + 1 + 1 + 5`. -/
example : ∃ P : Fin (units.toPCRPolys ℤ).length → MvPolynomial (Literal Unit) ℤ,
    NS.IsProof (units.toPCRPolys ℤ) P 1 ∧ NS.size (units.toPCRPolys ℤ) P ≤ 48 ∧
      ∀ i m, |(P i).coeff m| ≤ 8 := by
  have hW : ∀ t ∈ terms, t.clause.width ≤ 2 := by
    intro t ht
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  obtain ⟨P, h1, h2, -, -, h5⟩ := exists_nsr_of_isWeightedRefutation
    terms_isWeightedRefutation hW ⊤ fun _ _ => Subsemiring.mem_top _
  refine ⟨P, h1, by simpa [terms] using h2, fun i m => ?_⟩
  have h6 := h5 (normAddGroupSeminorm ℤ) i m
  simp only [coe_normAddGroupSeminorm, terms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.norm_eq_abs] at h6
  norm_num at h6
  exact_mod_cast h6

/-- Theorem 3.3 both ways on `x ∧ ¬x`: the two unit clauses give a positive unary Nullstellensatz
refutation, and that certificate gives back a hitting refutation with at most as many clauses as its
unary size and width at most its degree. -/
example : ∃ P : Fin (units.toPCRPolys ℤ).length → MvPolynomial (Literal Unit) ℤ,
    NS.IsProof (units.toPCRPolys ℤ) P 1 ∧ coeffCost Int.natAbs P ≤ 2 + 3 ^ 3 ∧
      ∃ Ds : List (Clause Unit), IsRefutation units Ds ∧ Ds.length ≤ coeffCost Int.natAbs P ∧
        ∀ D ∈ Ds, D.width ≤ NS.degree (units.toPCRPolys ℤ) P := by
  have h : IsRefutation units units := by
    refine ⟨fun D hD => ⟨D, hD, fun l hl => hl⟩, fun σ => ?_⟩
    cases hσ : σ () <;> simp [units, Clause.eval, Literal.eval, hσ]
  have hW : ∀ D ∈ units, D.width ≤ 1 := by
    intro D hD
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl <;> decide
  obtain ⟨P, hP, -, hnn, hcost⟩ := exists_nsr_unary_nonneg_of_isRefutation h hW
  obtain ⟨Ds, hDs, hlen, hwidth⟩ := exists_refutation_of_nsr_unary_nonneg hP hnn
  exact ⟨P, hP, by simpa [units] using hcost, Ds, hDs, hlen, hwidth⟩

/-- A fractional hitting refutation of `x ∧ ¬x`: `x` with weight `1` and `¬x` twice with weight
`1 / 2`. -/
def halves : List (WeightedClause ℚ Unit) :=
  [⟨1, [((), true)]⟩, ⟨1 / 2, [((), false)]⟩, ⟨1 / 2, [((), false)]⟩]

theorem halves_isWeightedRefutation : IsWeightedRefutation units halves where
  weight_ne_zero t ht := by
    simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  weakens t ht := by
    simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨[((), true)], by simp [units], fun l hl => hl⟩
    · exact ⟨[((), false)], by simp [units], fun l hl => hl⟩
    · exact ⟨[((), false)], by simp [units], fun l hl => hl⟩
  weightSum_eq_one σ := by
    cases h : σ () <;> norm_num [weightSum, halves, Clause.eval, Literal.eval, h]

/-- `1` costs `1 + 1` bits and `1 / 2` costs `1 + 2`. -/
theorem ratSize_halves : ratSize halves = 8 := by
  simp only [ratSize, halves, ratBitCost, one_div, List.map_cons, Rat.num_ofNat, isUnit_one,
    Int.natAbs_of_isUnit, Nat.size_one, Rat.den_ofNat, Nat.reduceAdd, Rat.num_inv, Nat.cast_one,
    mul_one, Rat.den_inv, OfNat.ofNat_ne_zero, ↓reduceIte, Int.reduceAbs, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  decide

/-- Items 4 and 5 of Theorem 3.4 both ways on `halves`: a Nullstellensatz refutation over `ℚ` with
nonnegative multipliers of the clause polynomials and bit size at most `19 * 19`, and back a
fractional hitting refutation whose bit size is at most that of the multipliers. -/
example : ∃ P : Fin (units.toPCRPolys ℚ).length → MvPolynomial (Literal Unit) ℚ,
    NS.IsProof (units.toPCRPolys ℚ) P 1 ∧ coeffCost ratBitCost P ≤ 19 * 19 ∧
      ∃ L : List (WeightedClause ℚ Unit), IsWeightedRefutation units L ∧
        ratSize L ≤ coeffCost ratBitCost P ∧ ∀ t ∈ L, 0 ≤ t.weight := by
  have hW : ∀ t ∈ halves, t.clause.width ≤ 1 := by
    intro t ht
    simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have hA : ∀ t ∈ halves, t.weight ∈ Subsemiring.nonneg ℚ := by
    intro t ht
    simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [Subsemiring.mem_nonneg]
  obtain ⟨P, hP, -, hnn, hcost⟩ :=
    exists_nsr_ratBitCost_of_isWeightedRefutation halves_isWeightedRefutation hW _ hA
  obtain ⟨L, hL, hsize, -, hL0⟩ := exists_isWeightedRefutation_of_nsr_ratBitCost hP _ hnn
  refine ⟨P, hP, ?_, L, hL, hsize, fun t ht => Subsemiring.mem_nonneg.1 (hL0 t ht)⟩
  rw [ratSize_halves] at hcost
  simpa [halves] using hcost

end CslibFrontierTests.Logics.Propositional.Algebraic.Hitting
