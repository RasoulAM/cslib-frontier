/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Bivariate
public import CslibFrontier.Foundations.Data.Code.Linear
import Mathlib.Algebra.Polynomial.OfFn
import CslibFrontier.Foundations.Data.Code.HermitianCurve
import CslibFrontier.Foundations.Data.Hamming

/-!
# Hermitian evaluation codes from the affine Bézout bound

Exercise 5.23 of [GuruswamiRudraSudan2025] permits the plane curve intersection bound as
an input. The theorems here are conditional on that general statement. The outer polynomial
variable is the first coordinate of a point, so bivariate evaluation takes the coordinates
in reverse order.
-/

public section

namespace Cslib.Code

open Polynomial Polynomial.Bivariate Finset Module

variable {F : Type*} [Field F] [DecidableEq F] {q l : ℕ}

/-- The affine Bézout inequality needed below, for arbitrary irreducible plane curves and
a second polynomial not divisible by the curve equation. -/
def AffineBezoutBound (F : Type*) [Field F] : Prop :=
  ∀ (P Q : F[X][X]), Irreducible P → ¬ P ∣ Q → ∀ s : Finset (F × F),
    (∀ z ∈ s, P.evalEval z.2 z.1 = 0 ∧ Q.evalEval z.2 z.1 = 0) →
    #s ≤ weightedDegree 1 Q * weightedDegree 1 P

/-- Affine points of the Hermitian curve with base field size `q`. -/
abbrev HermitianPoints (F : Type*) [Field F] (q : ℕ) :=
  {z : F × F // z.2 ^ q + z.2 = z.1 ^ (q + 1)}

/-- Conditional on affine Bézout, the weight bound of Exercise 5.23(3). -/
theorem le_hammingNorm_hermitian_of_bezout [Fintype F] (hb : AffineBezoutBound F)
    (hq : 1 < q) {Q : F[X][X]} (hQ : ¬ X ^ (q + 1) - C (X ^ q + X : F[X]) ∣ Q) :
    Fintype.card (HermitianPoints F q) - weightedDegree 1 Q * (q + 1) ≤
      hammingNorm (fun z : HermitianPoints F q => Q.evalEval z.val.2 z.val.1) := by
  let P := X ^ (q + 1) - C (X ^ q + X : F[X])
  have hd : weightedDegree 1 P ≤ q + 1 := by
    refine weightedDegree_le_iff.mpr fun a b h => ?_
    by_contra! hgt
    apply h
    simp only [P, coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp_all only [coeff_zero, coeff_one, coeff_add, coeff_X_pow, coeff_X]
      <;> (try split_ifs) <;> first | omega | simp
  let w := fun z : HermitianPoints F q => Q.evalEval z.val.2 z.val.1
  let S : Finset (HermitianPoints F q) := {z | w z = 0}
  have he := hb P Q (irreducible_hermitianCurve F hq) hQ (S.image Subtype.val) (by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    refine ⟨?_, (mem_filter.mp ha).2⟩
    simp [P, evalEval, a.property])
  rw [card_image_of_injective _ Subtype.val_injective] at he
  have hl := he.trans (Nat.mul_le_mul_left _ hd)
  have hc : #S + hammingNorm w = Fintype.card (HermitianPoints F q) := by
    simpa only [Pi.zero_apply, hammingDist_zero_right] using card_filter_eq_add_hammingDist w 0
  change _ ≤ hammingNorm w
  omega

/-- Coefficients of the monomials of total degree at most `l` and first degree at most `q`.
The row for exponent `i` stores the coefficients of powers zero through `l - i`. -/
abbrev HermitianMessage (F : Type*) (q l : ℕ) :=
  (i : Fin (q + 1)) → Fin (l + 1 - i.val) → F

/-- The triangular monomial count of Exercise 5.23(4). The printed formula needs
`q ≤ l + 1` so no row would contribute a negative number of coefficients. -/
theorem finrank_hermitianMessage (F : Type*) [Field F] (hl : q ≤ l + 1) :
    finrank F (HermitianMessage F q l) = (l + 1) * (q + 1) - q * (q + 1) / 2 := by
  rw [finrank_pi_fintype]
  simp only [finrank_pi, Fintype.card_fin]
  rw [sum_tsub_distrib _ (fun i _ => by omega), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.add_sub_cancel,
    mul_comm (q + 1) q, mul_comm (q + 1) (l + 1)]

/-- Assemble a bivariate polynomial from its triangular array of coefficients. -/
noncomputable def hermitianPolynomial (u : HermitianMessage F q l) : F[X][X] :=
  ofFn (q + 1) (fun i => ofFn _ (u i))

/-- The evaluation map on the affine Hermitian points. -/
noncomputable def hermitianEval (F : Type*) [Field F] [DecidableEq F] (q l : ℕ) :
    HermitianMessage F q l →ₗ[F] (HermitianPoints F q → F) where
  toFun u z := (hermitianPolynomial u).evalEval z.val.2 z.val.1
  map_add' u v := by
    funext z
    simp only [hermitianPolynomial, Pi.add_apply, map_add]
    rw [← Pi.add_def, map_add, evalEval_add]
  map_smul' a u := by
    funext z
    simp only [hermitianPolynomial, Pi.smul_apply, RingHom.id_apply, map_smul]
    rw [← Pi.smul_def, LinearMap.map_smul_of_tower, evalEval_smul]

private theorem hermitian_weight [Fintype F] (hb : AffineBezoutBound F) (hq : 1 < q)
    {u : HermitianMessage F q l} (hu : u ≠ 0) :
    Fintype.card (HermitianPoints F q) - l * (q + 1) ≤ hammingNorm (hermitianEval F q l u) := by
  have hn : hermitianPolynomial u ≠ 0 := by
    intro h
    have he := injective_ofFn (R := F[X]) (q + 1) (h.trans (ofFn_zero _).symm)
    exact hu (funext fun i => injective_ofFn _ ((congrFun he i).trans (ofFn_zero _).symm))
  have hd : weightedDegree 1 (hermitianPolynomial u) ≤ l := by
    refine weightedDegree_le_iff.mpr fun a b h => ?_
    unfold hermitianPolynomial at h
    by_cases hb : b < q + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hb] at h
      by_contra! hh
      exact h (ofFn_coeff_eq_zero_of_ge _ (by simp only; omega))
    · exact (h (by rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_zero])).elim
  refine le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hd) _)
    (le_hammingNorm_hermitian_of_bezout hb hq ?_)
  intro h
  have hh := natDegree_le_of_dvd h hn
  rw [natDegree_X_pow_sub_C] at hh
  exact (ofFn_natDegree_lt (Nat.succ_pos q) _).not_ge hh

/-- Conditional on Bézout, evaluation is injective in the positive distance regime.
The resulting linear code has Singleton defect at most `q(q-1)/2`
[GuruswamiRudraSudan2025, Exercise 5.23(5–6)]. -/
theorem hermitian_parameters_of_bezout [Fintype F] (hb : AffineBezoutBound F)
    (hq : 1 < q) (hl : q ≤ l + 1)
    (hn : l * (q + 1) < Fintype.card (HermitianPoints F q)) :
    let C := LinearMap.range (hermitianEval F q l)
    let n := Fintype.card (HermitianPoints F q)
    finrank F C = (l + 1) * (q + 1) - q * (q + 1) / 2 ∧
      ((n - l * (q + 1) : ℕ) : ℕ∞) ≤ minDist (C : Set (HermitianPoints F q → F)) ∧
      n + 1 ≤ finrank F C + (n - l * (q + 1)) + q * (q - 1) / 2 := by
  intro C n
  have hi : Function.Injective (hermitianEval F q l) := by
    intro u v he
    by_contra h
    have hw := hermitian_weight hb hq (sub_ne_zero.mpr h)
    rw [map_sub, he, sub_self, hammingNorm_zero] at hw
    omega
  have hr := (LinearMap.finrank_range_of_inj hi).trans (finrank_hermitianMessage F hl)
  refine ⟨hr, (le_minDist_iff_hammingNorm C).mpr ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ h
    exact Nat.cast_le.mpr (hermitian_weight hb hq (fun hu => h (hu ▸ map_zero _)))
  · rw [show finrank F C = _ from hr, add_mul, one_mul,
      show q * (q + 1) = q * (q - 1) + 2 * q by
        rw [mul_comm 2, ← mul_add, show q - 1 + 2 = q + 1 by omega]]
    omega

end Cslib.Code
