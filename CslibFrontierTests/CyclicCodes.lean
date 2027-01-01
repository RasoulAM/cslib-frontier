/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.CyclicParityCheck
import CslibFrontier.Foundations.Data.Code.CyclicPrimePowerLength
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomonDual
import CslibFrontier.Foundations.Data.Code.CyclicWindows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for cyclic codes

The examples follow [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Chapter 8. The first
part derives problems of §8.2 in the form in which the book states them. The second part checks
worked examples.
-/

namespace CslibFrontierTests.CyclicCodes

open Cslib.Code Cslib.Code.BerlekampMasseyBCHForney Cslib.Code.MacWilliamsGleason Polynomial
  Matrix Module

variable {F : Type*} [Field F]

/-! ### Problems of §8.2 -/

/-- Problem 8.1: a divisor of `X ^ n - 1` and its monic associate generate the same cyclic code. -/
example [DecidableEq F] {n : ℕ} {g : F[X]} (hg : g ∣ X ^ n - 1) (hg0 : g ≠ 0) :
    IsCyclicSubmodule (cyclicCodeOfGen n g) ∧ (normalize g).Monic ∧
      cyclicCodeOfGen n g = cyclicCodeOfGen n (normalize g) := by
  refine ⟨isCyclicSubmodule_cyclicCodeOfGen hg, monic_normalize hg0, ?_⟩
  ext c
  simp only [mem_cyclicCodeOfGen_iff, normalize_dvd_iff]

/-- Problem 8.2, for a window that does not wrap around. -/
example {n k s : ℕ} {C : Submodule F (Fin n → F)} (hc : IsCyclicSubmodule C) (hk : finrank F C = k)
    (hk0 : 0 < k) {G : Matrix (Fin k) (Fin n) F} (hG : LinearMap.range G.vecMulLinear = C)
    (hs : s + k ≤ n) :
    LinearIndependent F fun j : Fin k => G.col ⟨s + j, by omega⟩ := by
  convert hc.linearIndependent_window hk (by omega) hG s using 3 with j
  exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm

/-- Problem 8.3: the monic generators of the intersection and the sum of two cyclic codes. -/
example [DecidableEq F] {n : ℕ} {g₁ g₂ : F[X]} (h₁ : g₁ ∣ X ^ n - 1) (h₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGen n g₁ ⊓ cyclicCodeOfGen n g₂ =
        cyclicCodeOfGen n (normalize (EuclideanDomain.lcm g₁ g₂)) ∧
      cyclicCodeOfGen n g₁ ⊔ cyclicCodeOfGen n g₂ =
        cyclicCodeOfGen n (normalize (EuclideanDomain.gcd g₁ g₂)) := by
  rw [cyclicCodeOfGen_inf, cyclicCodeOfGen_sup h₁ h₂]
  constructor <;> ext c <;> simp only [mem_cyclicCodeOfGen_iff, normalize_dvd_iff]

/-- Problem 8.3: the three sets are cyclic codes, since their generators divide `X ^ n - 1`. -/
example [DecidableEq F] {n : ℕ} {g₁ g₂ : F[X]} (h₁ : g₁ ∣ X ^ n - 1) (h₂ : g₂ ∣ X ^ n - 1) :
    IsCyclicSubmodule (cyclicCodeOfGen n (EuclideanDomain.lcm g₁ g₂)) ∧
      IsCyclicSubmodule (cyclicCodeOfGen n (EuclideanDomain.gcd g₁ g₂)) ∧
      IsCyclicSubmodule (cyclicCodeOfGen n (EuclideanDomain.gcd (g₁ * g₂) (X ^ n - 1))) :=
  ⟨isCyclicSubmodule_cyclicCodeOfGen (EuclideanDomain.lcm_dvd h₁ h₂),
    isCyclicSubmodule_cyclicCodeOfGen ((EuclideanDomain.gcd_dvd_left _ _).trans h₁),
    isCyclicSubmodule_cyclicCodeOfGen (EuclideanDomain.gcd_dvd_right _ _)⟩

/-- Problem 8.5(2), with the integer exponents `1 - b, …, k - b` of the book. -/
example {α : F} {n b δ k : ℕ} (hn : 0 < n) (hα : orderOf α = n) (hk : δ - 1 + k = n) :
    Cslib.BitString.orthogonal (bchCode F n α b δ) =
      cyclicCodeOfGen n (∏ j ∈ Finset.range k, (X - C (α ^ (1 - b + j : ℤ)))) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [orderOf_zero] at hα
    omega
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, (b' : ℤ) = (1 - b : ℤ) % n :=
    ⟨((1 - b : ℤ) % n).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have hdvd : (n : ℤ) ∣ (1 - b) - b' := hb' ▸ Int.dvd_self_sub_emod
  have hmod : b + b' ≡ 1 [MOD n] :=
    Nat.modEq_iff_dvd.mpr (by push_cast; convert hdvd using 1; ring)
  rw [orthogonal_bchCode_self hα hmod hk, bchCode,
    rootGenerator_bchRoots_self_eq_prod hα b' (by omega)]
  congr 1
  refine Finset.prod_congr (by simp) fun j _ => ?_
  obtain ⟨t, ht⟩ := hdvd
  rw [show (1 - b + j : ℤ) = (b' + j : ℕ) + n * t by push_cast; linear_combination ht,
    zpow_add₀ hα0, zpow_mul, zpow_natCast, zpow_natCast, ← hα, pow_orderOf_eq_one, one_zpow,
    mul_one]

section Length

variable [Fintype F] [DecidableEq F] {C : Submodule F (Fin (Fintype.card F) → F)}

/-- Problem 8.6(1): the cyclic code of length `q` and dimension `k` over the field of size `q`. -/
example (hc : IsCyclicSubmodule C) :
    C = cyclicCodeOfGen (Fintype.card F) ((X - 1) ^ (Fintype.card F - finrank F C)) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨m, hpp, hm⟩ := FiniteField.card F p
  have := Fact.mk hpp
  exact hc.eq_cyclicCodeOfGen_X_sub_one hm

/-- Problem 8.6(4): for `q ≠ p` a nonzero cyclic code of length `q` is MDS iff its dimension is
`1`, `q - 1` or `q`. -/
example {p : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card F ≠ p) (hc : IsCyclicSubmodule C)
    (hC : 0 < finrank F C) :
    IsMDSCode C ↔ finrank F C = 1 ∨ finrank F C = Fintype.card F - 1 ∨
      finrank F C = Fintype.card F := by
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  have hm2 : 2 ≤ (m : ℕ) := by
    by_contra h
    have := m.pos
    exact hq (by rw [hm, show (m : ℕ) = 1 by omega, pow_one])
  have hle : finrank F C ≤ Fintype.card F := by simpa using C.finrank_le
  have := Fintype.card_pos (α := F)
  rw [hc.isMDSCode_iff_finrank hm hm2]
  omega

end Length

/-- Problem 8.6(3): the generator matrix with the rows `(0 ^ i, 1 ^ i, …, (p - 1) ^ i)`. -/
example {p : ℕ} [Fact p.Prime] [CharP F p] {C : Submodule F (Fin p → F)}
    (hc : IsCyclicSubmodule C) :
    LinearMap.range (Matrix.of fun (i : Fin (finrank F C)) (j : Fin p) =>
      (j.val : F) ^ i.val).vecMulLinear = C := by
  conv_rhs => rw [hc.eq_reedSolomon, ← range_reedSolomonEncode]
  refine congrArg _ (LinearMap.ext fun a => funext fun j => ?_)
  rw [reedSolomonEncode_eval_eq_sum]
  simp [Matrix.vecMul, dotProduct]

/-! ### Worked examples -/

/-- Example 8.1: the parity code and the repetition code are cyclic. -/
example {n : ℕ} :
    IsCyclicSubmodule (parityCheckCode (Matrix.replicateRow Unit (1 : Fin n → F))) ∧
      IsCyclicSubmodule
        (LinearMap.range (Matrix.replicateRow Unit (1 : Fin n → F)).vecMulLinear) := by
  constructor
  · have h : parityCheckCode (Matrix.replicateRow Unit (1 : Fin n → F)) =
        cyclicCodeOfGen n (X - 1) := by
      ext c
      rw [mem_cyclicCodeOfGen_iff, ← C_1, dvd_iff_isRoot, IsRoot, wordToPolyF, eval_finsetSum,
        mem_parityCheckCode]
      simp [funext_iff, Matrix.mulVec, dotProduct]
    rw [h]
    exact isCyclicSubmodule_cyclicCodeOfGen (by simpa using sub_dvd_pow_sub_pow (X : F[X]) 1 n)
  · rintro _ ⟨a, rfl⟩
    refine ⟨a, funext fun i => ?_⟩
    simp [cyclicShiftWord, Matrix.vecMul, dotProduct]

/-- Example 8.5: the check polynomial of the binary code of length seven generated by
`X ^ 3 + X + 1`. -/
example : (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X + 1) = (X ^ 7 - 1 : (ZMod 2)[X]) := by
  have h : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h

/-- Example 8.5: the printed parity-check matrix. -/
example (i : Fin (7 - (X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree)) (j : Fin 7) :
    cyclicParityCheck 7 (X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]) i j =
      (![![1, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 1, 0], ![0, 0, 1, 0, 1, 1, 1]] :
        Fin 3 → Fin 7 → ZMod 2) ⟨i, i.isLt.trans_eq (by
          rw [show (X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 by compute_degree!])⟩ j := by
  have hd : (X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  obtain ⟨i, hi⟩ := i
  rw [cyclicParityCheck_apply]
  rw [hd] at hi
  simp only [hd, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  interval_cases i <;> fin_cases j <;> rfl

end CslibFrontierTests.CyclicCodes
