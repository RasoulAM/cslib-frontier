/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.Data.Code.BCHPrimitiveDimension
import CslibFrontier.Foundations.Data.Code.CyclicDefiningSet
import CslibFrontier.Foundations.Data.Code.CyclicGolay
import CslibFrontier.Foundations.Data.Code.CyclicHamming
import CslibFrontier.Foundations.Data.Code.CyclicReedMuller
import CslibFrontier.Foundations.Data.Code.Duality
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
import CslibFrontier.Foundations.Data.Code.ReedMullerDual
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField
import CslibFrontier.Foundations.FieldTheory.Finite.InverseConjugates
import CslibFrontier.Foundations.FieldTheory.Finite.LegendreTraceSequence
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitiveElementPowers
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for cyclic codes given by their roots

The examples follow [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Chapter 8. Each
numerical code is given by its root exponents, and `decide` computes their closure.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CyclicCodeRoots

open Cslib Cslib.Code Cslib.Code.BerlekampMasseyBCHForney Cslib.Code.MacWilliamsGleason Polynomial
  Finset Module

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {E : Type*} [Field E] [Algebra F E] [DecidableEq E] {α : E}

variable (F) in
/-- The cyclic code of length `n` with the prescribed roots `α ^ s`, for `s ∈ S`. -/
private noncomputable abbrev code (n : ℕ) (α : E) (S : Finset ℕ) : Submodule F (Fin n → F) :=
  cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·)))

/-! ### Worked examples -/

/-- Example 8.6: the binary code of length seven with the roots `1` and `α` has dimension three. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 7) :
    cosetClosure 2 7 {0, 1} = {0, 1, 2, 4} ∧ finrank F (code F 7 α {0, 1}) = 3 := by
  rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
  decide +kernel

/-- Example 8.7: the binary BCH code of length 15 and designed distance seven has dimension five,
and seven is its minimum distance by the Griesmer bound. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 15) :
    finrank F (bchCode F 15 α 1 7) = 5 ∧
      minDist (bchCode F 15 α 1 7 : Set (Fin 15 → F)) = 7 := by
  have hk : finrank F (bchCode F 15 α 1 7) = 5 := by
    rw [finrank_bchCode_eq_sub_card_cosetClosure F hα, hF]
    decide +kernel
  refine ⟨hk, le_antisymm (not_lt.mp fun h => ?_) (le_minDist_bchCode F hα 1 7)⟩
  have h8 := sum_ceilDiv_pow_le_card (bchCode F 15 α 1 7) (d := 8) (Order.add_one_le_of_lt h)
  rw [hk, hF] at h8
  exact absurd h8 (by decide)

/-- Example 8.11: the binary code of length nine with the roots `1` and `α`. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 9) :
    finrank F (code F 9 α {0, 1}) = 2 ∧ minDist (code F 9 α {0, 1} : Set (Fin 9 → F)) = 6 := by
  have hk : finrank F (code F 9 α {0, 1}) = 2 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  refine ⟨hk, le_antisymm (not_lt.mp fun h => ?_)
    (le_minDist_cyclicCodeOfGen_rootGenerator F hα _ 7 (a := 1) (δ := 6)
      (by decide) (by rw [hF]; decide +kernel))⟩
  have h8 := sum_ceilDiv_pow_le_card (code F 9 α {0, 1}) (d := 7) (Order.add_one_le_of_lt h)
  rw [hk, hF] at h8
  exact absurd h8 (by decide)

/-- Example 8.12: the roots of the binary Golay code. The run `1, 2, 3, 4` gives the BCH bound 5,
and the minimum distance is 7. The code with the root `α ^ 22`, the inverse of `α`, has the same
minimum distance. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 23) :
    cosetClosure 2 23 {1} = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} ∧
      minDist (code F 23 α {1} : Set (Fin 23 → F)) = 7 ∧
        minDist (code F 23 (α ^ 22) {1} : Set (Fin 23 → F)) = 7 :=
  ⟨by decide +kernel, (finrank_and_minDist_binaryGolay_cyclic hF hα).2.1,
    (finrank_and_minDist_binaryGolay_cyclic hF
      ((Nat.Coprime.orderOf_pow (by rw [hα]; decide)).trans hα)).2.1⟩

/-- Example 8.13: the roots of the ternary Golay code. The run `3, 4, 5` gives the BCH bound 4,
and the minimum distance is 5. The code with the root `α ^ 10`, the inverse of `α`, has the same
minimum distance. -/
example (hF : Fintype.card F = 3) (hα : orderOf α = 11) :
    cosetClosure 3 11 {1} = {1, 3, 4, 5, 9} ∧
      minDist (code F 11 α {1} : Set (Fin 11 → F)) = 5 ∧
        minDist (code F 11 (α ^ 10) {1} : Set (Fin 11 → F)) = 5 :=
  ⟨by decide +kernel, (finrank_and_minDist_ternaryGolay_cyclic hF hα).2.1,
    (finrank_and_minDist_ternaryGolay_cyclic hF
      ((Nat.Coprime.orderOf_pow (by rw [hα]; decide)).trans hα)).2.1⟩

/-! ### Factors of `X ^ n - 1` -/

omit [DecidableEq F] [DecidableEq E] in
/-- The degree of `α ^ j` is the size of the cyclotomic coset of `j`. -/
private theorem natDegree_minpoly_pow {n : ℕ} (hn : 0 < n) (hα : orderOf α = n) (j : ℕ) :
    (minpoly F (α ^ j)).natDegree = #(cosetClosure (Fintype.card F) n {j}) := by
  classical
  rw [← natDegree_rootGenerator_image_pow F hn hα, image_singleton, rootGenerator_eq_prod,
    image_singleton, prod_singleton]

omit [DecidableEq F] [DecidableEq E] in
/-- If `S` has one exponent from each cyclotomic coset, the irreducible factors of `X ^ n - 1` are
the minimal polynomials of `α ^ j` for `j ∈ S`, and their degrees are the sizes of the cosets. -/
private theorem factorization {n : ℕ} (hn : 0 < n) (hα : orderOf α = n) {S : Finset ℕ}
    (hlt : ∀ j ∈ S, j < n) (hS : cosetClosure (Fintype.card F) n S = range n)
    (hS' : ∀ i ∈ S, ∀ j ∈ S, j ∈ cosetClosure (Fintype.card F) n {i} → i = j) :
    (X ^ n - 1 : F[X]) = ∏ j ∈ S, minpoly F (α ^ j) ∧
      ∀ j ∈ S, Irreducible (minpoly F (α ^ j)) ∧
        (minpoly F (α ^ j)).natDegree = #(cosetClosure (Fintype.card F) n {j}) := by
  classical
  have hint (j : ℕ) : IsIntegral F (α ^ j) :=
    ((IsPrimitiveRoot.orderOf α).isIntegral (by omega)).pow j
  refine ⟨?_, fun j _ => ⟨minpoly.irreducible (hint j),
    natDegree_minpoly_pow hn hα j⟩⟩
  have hprod : rootGenerator F (S.image (α ^ ·)) = ∏ j ∈ S, minpoly F (α ^ j) := by
    rw [rootGenerator_eq_prod, image_image, prod_image]
    · rfl
    · intro i hi j hj h
      exact hS' i hi j hj ((mem_cosetClosure_iff F hα _ (hlt j hj)).mpr ⟨i, by simp, h⟩)
  rw [← hprod]
  refine eq_of_monic_of_dvd_of_natDegree_le
    (rootGenerator_image_pow_monic F (by simpa using hint 1) S _) (monic_X_pow_sub_one hn.ne')
    (rootGenerator_image_pow_dvd_X_pow_sub_one F (hα ▸ pow_orderOf_eq_one α) S _) ?_
  rw [natDegree_rootGenerator_image_pow F hn hα, hS, card_range, ← C_1, natDegree_X_pow_sub_C]

/-! ### Problem 8.7 -/

/-- Problem 8.7(1)–(2): the splitting field has degree eight, and so has each root other than
`1`. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 17) :
    (minpoly F α).natDegree = 8 ∧
      (finrank F E = 8 → IsSplittingField F E (X ^ 17 - 1)) := by
  have h : orderOf (Fintype.card F : ZMod 17) = 8 := by
    rw [hF, orderOf_eq_iff (by decide)]
    decide
  refine ⟨?_, fun hE => isSplittingField_X_pow_sub_one_of_orderOf (by decide) (hE.trans h.symm) hα⟩
  rw [natDegree_minpoly_eq_orderOf_card (orderOf_pos_iff.mp (by omega)), hα, h]

omit [DecidableEq F] in
/-- Problem 8.7(2)–(3): the conjugates of `α`, and the factors of `X ^ 17 - 1`, which have the
degrees `1`, `8` and `8`. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 17) :
    (∀ j < 17, IsConjRoot F α (α ^ j) ↔ j ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ)) ∧
      (X ^ 17 - 1 : F[X]) = ∏ j ∈ {0, 1, 3}, minpoly F (α ^ j) ∧
      ∀ j ∈ ({0, 1, 3} : Finset ℕ), Irreducible (minpoly F (α ^ j)) ∧
        (minpoly F (α ^ j)).natDegree = if j = 0 then 1 else 8 := by
  have hc : cosetClosure 2 17 {1} = {1, 2, 4, 8, 9, 13, 15, 16} := by decide +kernel
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [← hc, ← hF, mem_cosetClosure_iff F hα _ hj]
    simp
  · have h := factorization (F := F) (by decide) hα (S := {0, 1, 3}) (by decide)
      (by rw [hF]; decide +kernel) (by rw [hF]; decide +kernel)
    refine ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.trans ?_⟩⟩
    rw [hF]
    revert j
    decide +kernel

omit [DecidableEq F] in
/-- The number of cyclic codes of redundancy `r` and length 15. -/
private theorem ncard_fifteen (hF : Fintype.card F = 2) {r : ℕ} (hr : r ≤ 15) :
    {C : Submodule F (Fin 15 → F) | IsCyclicSubmodule C ∧ finrank F C = 15 - r}.ncard =
      #{T ∈ ({0, 1, 3, 5, 7} : Finset ℕ).powerset | #(cosetClosure 2 15 T) = r} := by
  rw [ncard_isCyclicSubmodule_finrank_eq F (R := {0, 1, 3, 5, 7}) (by rw [hF]; decide)
    (by rw [hF]; decide +kernel) (by rw [hF]; decide +kernel), hF]
  exact congrArg _ (filter_congr fun T _ => by omega)

omit [DecidableEq F] in
/-- The number of cyclic codes of redundancy `r` and length 17. -/
private theorem ncard_seventeen (hF : Fintype.card F = 2) {r : ℕ} (hr : r ≤ 17) :
    {C : Submodule F (Fin 17 → F) | IsCyclicSubmodule C ∧ finrank F C = 17 - r}.ncard =
      #{T ∈ ({0, 1, 3} : Finset ℕ).powerset | #(cosetClosure 2 17 T) = r} := by
  rw [ncard_isCyclicSubmodule_finrank_eq F (R := {0, 1, 3}) (by rw [hF]; decide)
    (by rw [hF]; decide +kernel) (by rw [hF]; decide +kernel), hF]
  exact congrArg _ (filter_congr fun T _ => by omega)

/-- Problem 8.7(4): there are `3 * 2 = 6` pairs of redundancy nine. -/
example (hF : Fintype.card F = 2) :
    {C : Submodule F (Fin 15 → F) | IsCyclicSubmodule C ∧ finrank F C = 15 - 9}.ncard = 3 ∧
      {C : Submodule F (Fin 17 → F) | IsCyclicSubmodule C ∧ finrank F C = 17 - 9}.ncard = 2 := by
  rw [ncard_fifteen hF (by decide), ncard_seventeen hF (by decide)]
  decide +kernel

/-- Problem 8.7(5): pairs exist exactly for the redundancies `0`, `1`, `8` and `9`. -/
example (hF : Fintype.card F = 2) {r : ℕ} (hr : r ≤ 15) :
    ((∃ C : Submodule F (Fin 15 → F), IsCyclicSubmodule C ∧ finrank F C = 15 - r) ∧
      ∃ C : Submodule F (Fin 17 → F), IsCyclicSubmodule C ∧ finrank F C = 17 - r) ↔
        r ∈ ({0, 1, 8, 9} : Finset ℕ) := by
  change Set.Nonempty {C : Submodule F (Fin 15 → F) | _} ∧
    Set.Nonempty {C : Submodule F (Fin 17 → F) | _} ↔ _
  rw [← Set.ncard_pos, ← Set.ncard_pos, ncard_fifteen hF hr, ncard_seventeen hF (by omega)]
  revert r
  decide +kernel

/-! ### Problem 8.11 -/

omit [DecidableEq F] in
/-- Problem 8.11(1)–(3): the conjugates of `α`, the splitting field of degree four, and the factors
of `X ^ 17 - 1`, one of degree one and four of degree four. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 17) :
    (∀ j < 17, IsConjRoot F α (α ^ j) ↔ j ∈ ({1, 4, 13, 16} : Finset ℕ)) ∧
      (finrank F E = 4 → IsSplittingField F E (X ^ 17 - 1)) ∧
      (X ^ 17 - 1 : F[X]) = ∏ j ∈ {0, 1, 2, 3, 6}, minpoly F (α ^ j) ∧
      ∀ j ∈ ({0, 1, 2, 3, 6} : Finset ℕ), Irreducible (minpoly F (α ^ j)) ∧
        (minpoly F (α ^ j)).natDegree = if j = 0 then 1 else 4 := by
  have hc : cosetClosure 4 17 {1} = {1, 4, 13, 16} := by decide +kernel
  refine ⟨fun j hj => ?_, fun hE => ?_, ?_⟩
  · rw [← hc, ← hF, mem_cosetClosure_iff F hα _ hj]
    simp
  · refine isSplittingField_X_pow_sub_one_of_orderOf (by decide) (hE.trans ?_) hα
    rw [hF, eq_comm, orderOf_eq_iff (by decide)]
    decide
  · have h := factorization (F := F) (by decide) hα (S := {0, 1, 2, 3, 6}) (by decide)
      (by rw [hF]; decide +kernel) (by rw [hF]; decide +kernel)
    refine ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.trans ?_⟩⟩
    rw [hF]
    revert j
    decide +kernel


omit [DecidableEq F] [DecidableEq E] in
/-- A generator polynomial of length 17 over the field with four elements divides its reverse. -/
private theorem dvd_reverse (hF : Fintype.card F = 4) (hα : orderOf α = 17) {g : F[X]}
    (hg : g.Monic) (hd : g ∣ X ^ 17 - 1) : g ∣ g.reverse := by
  have hs := separable_and_splits_of_dvd_X_pow_sub_one (by decide) hα hd
  suffices h : rootGenerator F (g.rootSet E).toFinset ∣ g.reverse by
    rwa [rootGenerator_rootSet F hg hs.1 hs.2] at h
  rw [rootGenerator_dvd_iff]
  intro x hx
  have hx := (mem_rootSet.mp (Set.mem_toFinset.mp hx)).2
  have h17 : x ^ 16 * x = 1 := by
    obtain ⟨t, ht⟩ := hd
    have h := congrArg (aeval x) ht
    rw [map_mul, hx, zero_mul] at h
    simpa [sub_eq_zero, ← pow_succ] using h
  let _ : Invertible (x ^ 16) := ⟨x, by rw [mul_comm]; exact h17, h17⟩
  have h16 := eval₂_pow_card_pow_eq_zero (algebraMap F E) hx 2
  rw [hF] at h16
  exact (eval₂_reverse_eq_zero_iff (algebraMap F E) (x ^ 16) g).mpr h16

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.11(4): the coefficients of a generator polynomial of length 17 over the field with
four elements are symmetric. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 17) {g : F[X]} (hg : g.Monic)
    (hd : g ∣ X ^ 17 - 1) {i : ℕ} (hi : i ≤ g.natDegree) :
    g.coeff i = g.coeff (g.natDegree - i) := by
  have h0 : g.coeff 0 ≠ 0 := fun h => by
    obtain ⟨t, ht⟩ := hd
    simpa [h] using congrArg (fun p : F[X] => p.coeff 0) ht
  obtain ⟨t, ht⟩ := dvd_reverse hF hα hg hd
  have hrev : g.reverse.natDegree = g.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h0), Nat.sub_zero]
  have hr0 : g.reverse ≠ 0 := by simpa using hg.ne_zero
  have htd : t.natDegree = 0 := by
    have := hg.natDegree_mul' (right_ne_zero_of_mul (ht ▸ hr0))
    rw [← ht, hrev] at this
    omega
  rw [eq_C_of_natDegree_eq_zero htd] at ht
  have hc (j : ℕ) (hj : j ≤ g.natDegree) : g.coeff (g.natDegree - j) = g.coeff j * t.coeff 0 := by
    have := congrArg (fun p : F[X] => p.coeff j) ht
    rwa [coeff_mul_C, coeff_reverse, revAt_le hj] at this
  have h1 := hc 0 (Nat.zero_le _)
  have h2 := hc g.natDegree le_rfl
  rw [Nat.sub_zero, hg.coeff_natDegree] at h1
  rw [Nat.sub_self, hg.coeff_natDegree, one_mul] at h2
  have h3 : t.coeff 0 ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (t.coeff 0) (h2 ▸ h0)
    rwa [hF] at this
  have h4 : t.coeff 0 = 1 := by
    rw [h2, ← sq] at h1
    rwa [pow_succ, ← h1, one_mul] at h3
  rw [hc i hi, h4, mul_one]

/-- Problem 8.11(5): nine is the largest dimension for the designed distance seven. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 17) :
    (∀ b, finrank F (bchCode F 17 α b 7) ≤ 9) ∧ finrank F (bchCode F 17 α 6 7) = 9 ∧
      cosetClosure 4 17 ((range 6).image (6 + ·)) = {2, 6, 7, 8, 9, 10, 11, 15} := by
  refine ⟨fun b => ?_, ?_, by decide +kernel⟩
  · have hb : bchCode F 17 α b 7 = bchCode F 17 α (b % 17) 7 := by
      unfold bchCode bchRoots
      simp only [pow_add]
      rw [← pow_mod_orderOf α b, hα]
    rw [hb, finrank_bchCode_eq_sub_card_cosetClosure F hα, hF]
    have := Nat.mod_lt b (show 0 < 17 by decide)
    generalize b % 17 = c at this
    revert c
    decide +kernel
  · rw [finrank_bchCode_eq_sub_card_cosetClosure F hα, hF]
    decide +kernel

/-- Problem 8.11(6): two consecutive roots, starting at `7` or `9`, already give the code, and a
single root does not. So the largest Reed–Solomon dimension is `17 - 2 = 15`. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 17) {b : ℕ} (hb : b < 17) :
    code F 17 α {b} ≠ bchCode F 17 α 6 7 ∧
      (code F 17 α {b, (b + 1) % 17} = bchCode F 17 α 6 7 ↔ b = 7 ∨ b = 9) := by
  rw [bchCode_eq_cyclicCodeOfGen_image, Ne, cyclicCodeOfGen_rootGenerator_eq_iff F hα,
    cyclicCodeOfGen_rootGenerator_eq_iff F hα, hF]
  revert b
  decide +kernel

omit [DecidableEq F] in
/-- Problem 8.11(6), with any element of order 17 in the place of `α`: two roots give the code iff
one exponent is in `{2, 8, 9, 15}` and the other one in `{6, 7, 10, 11}`. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 17) {i j : ℕ} (hi : i < 17) (hj : j < 17) :
    code F 17 α {i, j} = bchCode F 17 α 6 7 ↔
      i ∈ ({2, 8, 9, 15} : Finset ℕ) ∧ j ∈ ({6, 7, 10, 11} : Finset ℕ) ∨
        j ∈ ({2, 8, 9, 15} : Finset ℕ) ∧ i ∈ ({6, 7, 10, 11} : Finset ℕ) := by
  rw [bchCode_eq_cyclicCodeOfGen_image, cyclicCodeOfGen_rootGenerator_eq_iff F hα, hF]
  have h : ∀ i < 17, ∀ j < 17, cosetClosure 4 17 {i, j} =
        cosetClosure 4 17 ((range (7 - 1)).image (6 + ·)) ↔
      i ∈ ({2, 8, 9, 15} : Finset ℕ) ∧ j ∈ ({6, 7, 10, 11} : Finset ℕ) ∨
        j ∈ ({2, 8, 9, 15} : Finset ℕ) ∧ i ∈ ({6, 7, 10, 11} : Finset ℕ) := by decide +kernel
  exact h i hi j hj

/-- Two distinct exponents modulo 17 are consecutive for some element `α ^ t` of order 17. -/
example : ∀ i < 17, ∀ j < 17, i ≠ j → ∃ t < 17, t ≠ 0 ∧ ∃ b < 17,
    i = t * b % 17 ∧ j = t * (b + 1) % 17 := by
  decide +kernel

/-! ### Problem 8.12 -/

/-- Problem 8.12 for `q = 2` and `m = 4`: the code with designed distance five has dimension seven,
and the normalized code with designed distance six has dimension six. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 15) :
    finrank F (bchCode F 15 α 1 5) = 7 ∧ finrank F (bchCode F 15 α 0 6) = 6 := by
  have key (n : ℕ) (hn : n = Fintype.card F ^ 4 - 1) (ho : orderOf α = n) :
      finrank F (bchCode F n α 1 5) + (4 - 4 / Fintype.card F) * 4 = n ∧
        finrank F (bchCode F n α 0 6) + (1 + (4 - 4 / Fintype.card F) * 4) = n := by
    subst hn
    exact ⟨finrank_bchCode_primitive_narrow F ho (by rw [hF]; decide),
      finrank_bchCode_primitive_normalized F ho (by rw [hF]; decide)
        (by rw [hF]; decide)⟩
  obtain ⟨h1, h2⟩ := key 15 (by rw [hF]; rfl) hα
  rw [hF] at h1 h2
  exact ⟨by omega, by omega⟩

/-! ### Problem 8.13 -/

section ReedMuller

variable {m r : ℕ}

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.13, part 1: each coefficient of `a(ξ) ^ s` is a Reed–Muller word in `a`. -/
example (s j : ℕ) (hs : (Nat.digits (Fintype.card F) s).sum ≤ r) :
    (fun a : Fin m → F => ((∑ h, a h • (Polynomial.X : Polynomial F) ^ h.val) ^ s).coeff j) ∈
      reedMuller F m r :=
  reedMuller_mono hs (apply_sum_smul_pow_mem_reedMuller _ (Polynomial.lcoeff F j) s)

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.13, parts 2 and 3: each coordinate of `a(β) ^ s` in the basis is a Reed–Muller word
in `a`. -/
example (b : Module.Basis (Fin m) F E) (s : ℕ) (j : Fin m)
    (hs : (Nat.digits (Fintype.card F) s).sum ≤ r) :
    (fun a : Fin m → F => b.repr ((∑ h, a h • b h) ^ s) j) ∈ reedMuller F m r :=
  reedMuller_mono hs (apply_sum_smul_pow_mem_reedMuller b (b.coord j) s)

section Binary

variable (hF : Fintype.card F = 2) (b : Module.Basis (Fin m) F E)
  (hα : orderOf α = Fintype.card F ^ m - 1) {emb : Fin (Fintype.card F ^ m - 1) ↪ (Fin m → F)}
  (hemb : ∀ j, ∑ k, emb j k • b k = α ^ j.val) (hr : r < m)
include hF hα hemb hr

omit [DecidableEq F] in
/-- Problem 8.13, parts 4 and 5: the shortened code of degree `m - r - 1` is the cyclic code whose
roots are the powers of `α` with exponents of binary weight at most `r`. -/
example : shortenLinear (reedMuller F m (m - r - 1)) emb =
    cyclicCodeOfGen (Fintype.card F ^ m - 1) (rootGenerator F
      ({s ∈ range (Fintype.card F ^ m - 1) | (Nat.digits (Fintype.card F) s).sum ≤ r}.image
        (α ^ ·))) := by
  simpa [hF] using shortenLinear_reedMuller_eq_cyclicCodeOfGen b hα hemb (d := r) (by simpa [hF])

omit [DecidableEq F] [DecidableEq E] hα hemb in
/-- Problem 8.13, part 5: the generator matrix of the code of degree `r`, without the column at
zero, is a parity-check matrix of the shortened code. -/
example : BitString.orthogonal (shortenLinear (reedMuller F m (m - r - 1)) emb) =
    punctureLinear (reedMuller F m r) emb := by
  have h := orthogonal_reedMuller (F := F) (m := m) (d := r) (by simpa [hF])
  simp only [hF, Nat.add_one_sub_one, mul_one] at h
  rw [← h, ← orthogonal_punctureLinear, BitString.orthogonal_orthogonal]

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.13, part 6: the shortened code lies in the BCH code with first root `1` and designed
distance `2 ^ (r + 1)`, so also in the one with designed distance `2 ^ r`. -/
example : shortenLinear (reedMuller F m (m - r - 1)) emb ≤
    bchCode F (Fintype.card F ^ m - 1) α 0 (2 ^ (r + 1)) ∧
      shortenLinear (reedMuller F m (m - r - 1)) emb ≤
        bchCode F (Fintype.card F ^ m - 1) α 0 (2 ^ r) := by
  have h0 := (isOfFinOrder_of_orderOf_eq_card_pow_sub_one (by omega) hα).isUnit.ne_zero
  have h : shortenLinear (reedMuller F m (m - r - 1)) emb ≤
      bchCode F (Fintype.card F ^ m - 1) α 0 (2 ^ (r + 1)) := by
    simpa [hF] using shortenLinear_reedMuller_le_bchCode b h0 hemb (d := r) (u := r + 1) (v := 0)
      (by simpa [hF]) (by simp [hF])
  refine ⟨h, h.trans fun x hx => ?_⟩
  rw [mem_bchCode_iff] at hx ⊢
  exact fun j hj => hx j (by rw [pow_succ]; omega)

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.13, part 6: a word of the full code is a word of the narrow-sense BCH code with
designed distance `2 ^ (r + 1) - 1`, extended by a parity symbol at zero. -/
example {x : (Fin m → F) → F} (hx : x ∈ reedMuller F m (m - r - 1)) :
    x ∘ emb ∈ bchCode F (Fintype.card F ^ m - 1) α 1 (2 ^ (r + 1) - 1) ∧
      x 0 + ∑ j, x (emb j) = 0 := by
  have h0 := (isOfFinOrder_of_orderOf_eq_card_pow_sub_one (by omega) hα).isUnit.ne_zero
  simpa [hF] using comp_mem_bchCode_of_mem_reedMuller b h0 hemb (d := r) (u := r + 1) (v := 0)
    (by simpa [hF]) (by simp [hF]) (by simpa [hF] using hx)

end Binary

/-- For `m = 4` and `r = 1` the exponents are `0, 1, 2, 4, 8`: the roots of the even-weight subcode
of the Hamming code of length 15. -/
example : {s ∈ range (2 ^ 4 - 1) | (Nat.digits 2 s).sum ≤ 1} = {0, 1, 2, 4, 8} := by
  decide +kernel

end ReedMuller

/-! ### Problem 8.14 -/

omit [DecidableEq F] in
/-- Problem 8.14(1): the Reed–Solomon code with the roots `α ^ 2`, `α ^ 3`, `α ^ 4` has dimension
six and minimum distance four. -/
example (hα : orderOf α = 9) :
    finrank E (bchCode E 9 α 2 4) = 6 ∧ minDist (bchCode E 9 α 2 4 : Set (Fin 9 → E)) = 4 := by
  have hk : finrank E (bchCode E 9 α 2 4) = 6 := by
    rw [finrank_bchCode E 9 (α := α) (isIntegral_algebraMap (x := α)),
      natDegree_rootGenerator_bchRoots_self hα 2 (by decide)]
  refine ⟨hk, le_antisymm (not_lt.mp fun h => ?_) (le_minDist_bchCode E hα 2 4)⟩
  have h5 := finrank_add_le_card_add_one (C := bchCode E 9 α 2 4) (d := 5)
    (fun h0 => by rw [h0, finrank_bot] at hk; omega) (Order.add_one_le_of_lt h)
  rw [hk, Fintype.card_fin] at h5
  omega

/-- Problem 8.14: the code of length nine over the field with eight elements whose parent has the
roots `α ^ 2`, `α ^ 3`, `α ^ 4`. -/
example (hF : Fintype.card F = 8) (hα : orderOf α = 9) :
    cosetClosure 8 9 {2, 3, 4} = {2, 3, 4, 5, 6, 7} ∧ finrank F (code F 9 α {2, 3, 4}) = 3 ∧
      IsMDSCode (code F 9 α {2, 3, 4}) := by
  have hk : finrank F (code F 9 α {2, 3, 4}) = 3 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  refine ⟨by decide +kernel, hk, fun c hc h0 => ?_⟩
  have h := (le_minDist_iff_hammingNorm _).mp (le_minDist_cyclicCodeOfGen_rootGenerator F hα
    {2, 3, 4} 2 (a := 1) (δ := 7) (by decide) (by rw [hF]; decide +kernel)) c hc h0
  have h7 : 7 ≤ hammingNorm c := by exact_mod_cast h
  rw [hk]
  change 9 + 1 ≤ 3 + hammingNorm c
  omega

/-! ### Problem 8.15 -/

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.15(1): the quadratic extension is the splitting field of `X ^ (q + 1) - 1`. -/
example (hα : orderOf α = Fintype.card F + 1) (hE : finrank F E = 2) :
    IsSplittingField F E (X ^ (Fintype.card F + 1) - 1) := by
  refine isSplittingField_X_pow_sub_one_of_orderOf (Nat.succ_pos _) (hE.trans ?_) hα
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h : (Fintype.card F : ZMod (Fintype.card F + 1)) = -1 :=
    eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self (Fintype.card F + 1))
  have : Fact (1 < Fintype.card F + 1) := ⟨by omega⟩
  rw [h, orderOf_neg_one, ringChar.eq _ (Fintype.card F + 1), ite_eq_right (by omega)]

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.15(2): the minimal polynomial of a power of `α` other than `1` and `-1`. -/
example (hα : orderOf α = Fintype.card F + 1) {i : ℕ} (hi : α ^ i ≠ (α ^ i)⁻¹) :
    (minpoly F (α ^ i)).map (algebraMap F E) = (X - C (α ^ i)) * (X - C (α ^ i)⁻¹) := by
  have hf : IsOfFinOrder (α ^ i) := (orderOf_pos_iff.mp (hα ▸ Nat.succ_pos _)).pow
  have hint : IsIntegral F (α ^ i) := (IsPrimitiveRoot.orderOf _).isIntegral hf.orderOf_pos
  have hdvd : orderOf (α ^ i) ∣ Fintype.card F + 1 := hα ▸ orderOf_pow_dvd i
  have hc : IsConjRoot F (α ^ i) (α ^ i)⁻¹ := (isConjRoot_inv_iff hf).mpr ⟨1, by simpa using hdvd⟩
  have hdeg : (minpoly F (α ^ i)).natDegree ≤ 2 := Nat.le_of_dvd (by decide)
    ((natDegree_minpoly_dvd_iff_orderOf_dvd hf).mpr (hdvd.trans
      ⟨Fintype.card F - 1, by simpa using Nat.sq_sub_sq (Fintype.card F) 1⟩))
  refine eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C _).mul (monic_X_sub_C _))
    ((minpoly.monic hint).map _) ?_ ?_
  · refine (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hi).isUnit).mul_dvd ?_ ?_ <;>
      rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    · exact minpoly.aeval F _
    · rw [hc]; exact minpoly.aeval F _
  · rw [natDegree_map, (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C,
      natDegree_X_sub_C]
    exact hdeg

/-! ### Problem 8.16 -/

/-- Problem 8.16(1): the splitting field of `X ^ 13 - 1` over the field with three elements has
degree three. -/
example (hF : Fintype.card F = 3) (hα : orderOf α = 13) (hE : finrank F E = 3) :
    IsSplittingField F E (X ^ 13 - 1) :=
  isSplittingField_X_pow_sub_one_of_orderOf (by decide) (hE.trans (by
    rw [hF, eq_comm, orderOf_eq_iff (by decide)]; decide)) hα

/-- Problem 8.16(2): the number of ternary cyclic codes of length 13 of each dimension. -/
example (hF : Fintype.card F = 3) (k : Fin 14) :
    {C : Submodule F (Fin 13 → F) | IsCyclicSubmodule C ∧ finrank F C = k}.ncard =
      ![1, 1, 0, 4, 4, 0, 6, 6, 0, 4, 4, 0, 1, 1] k := by
  rw [ncard_isCyclicSubmodule_finrank_eq F (R := {0, 1, 2, 4, 7}) (by rw [hF]; decide)
    (by rw [hF]; decide +kernel) (by rw [hF]; decide +kernel), hF]
  revert k
  decide +kernel

/-- Problem 8.16(3)–(6): the roots, the dimension and the minimum distance, which the Griesmer
bound shows to be the BCH bound. -/
example (hF : Fintype.card F = 3) (hα : orderOf α = 13) :
    cosetClosure 3 13 {0, 1, 2, 4} = {0, 1, 2, 3, 4, 5, 6, 9, 10, 12} ∧
      finrank F (code F 13 α {0, 1, 2, 4}) = 3 ∧
      minDist (code F 13 α {0, 1, 2, 4} : Set (Fin 13 → F)) = 9 := by
  have hk : finrank F (code F 13 α {0, 1, 2, 4}) = 3 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  refine ⟨by decide +kernel, hk, le_antisymm (not_lt.mp fun h => ?_)
    (le_minDist_cyclicCodeOfGen_rootGenerator F hα _ 12 (a := 1) (δ := 9)
      (by decide) (by rw [hF]; decide +kernel))⟩
  have h10 := sum_ceilDiv_pow_le_card (code F 13 α {0, 1, 2, 4}) (d := 10)
    (Order.add_one_le_of_lt h)
  rw [hk, hF] at h10
  exact absurd h10 (by decide)

/-! ### Problem 8.8 -/

omit [DecidableEq F] in
/-- The root exponents of a cyclic code of length 85 and dimension 81. -/
private theorem exists_exponents (hF : Fintype.card F = 4) (hα : orderOf α = 85)
    {C : Submodule F (Fin 85 → F)} (hc : IsCyclicSubmodule C) (hk : finrank F C = 81) :
    (∃ j < 85, ¬ 17 ∣ j ∧ C = cyclicCodeOfGen 85 (minpoly F (α ^ j))) ∨
      C = code F 85 α {17, 34} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hc.exists_eq_cyclicCodeOfGen_rootGenerator F hα
  rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hT] at hk
  rw [hF] at hT
  have hsub {j : ℕ} (hj : j ∈ T) : cosetClosure 4 85 {j} ⊆ T :=
    (cosetClosure_mono (singleton_subset_iff.mpr hj)).trans hT.subset
  have hlt {j : ℕ} (hj : j ∈ T) : j < 85 := by
    rw [← hT] at hj
    exact lt_of_mem_cosetClosure hj
  by_cases h : ∃ j ∈ T, ¬ 17 ∣ j
  · obtain ⟨j, hj, h17⟩ := h
    have hcard : ∀ j < 85, ¬ 17 ∣ j → #(cosetClosure 4 85 {j}) = 4 := by decide +kernel
    have he := eq_of_subset_of_card_le (hsub hj) (by rw [hcard j (hlt hj) h17]; omega)
    refine .inl ⟨j, hlt hj, h17, ?_⟩
    have h1 := (cyclicCodeOfGen_rootGenerator_eq_iff F (n := 85) hα T {j}).mpr
      (by rw [hF, hT, he])
    rw [h1, image_singleton, rootGenerator_eq_prod, image_singleton, prod_singleton]
  · push Not at h
    have hT5 : T ∈ ({0, 17, 34, 51, 68} : Finset ℕ).powerset := mem_powerset.mpr fun j hj => by
      obtain ⟨t, rfl⟩ := h j hj
      have := hlt hj
      have : t < 5 := by omega
      interval_cases t <;> decide
    have hall : ∀ T ∈ ({0, 17, 34, 51, 68} : Finset ℕ).powerset, cosetClosure 4 85 T = T →
        #T = 4 → T = cosetClosure 4 85 {17, 34} := by decide +kernel
    refine .inr ((cyclicCodeOfGen_rootGenerator_eq_iff F hα _ _).mpr ?_)
    rw [hF, hT]
    exact hall T hT5 hT (by omega)

omit [DecidableEq E] in
private theorem orderOf_pow_exponent (hα : orderOf α = 85) :
    (∀ j < 85, ¬ 17 ∣ j → orderOf (α ^ j) = 17 ∨ orderOf (α ^ j) = 85) ∧
      orderOf (α ^ 17) = 5 ∧ orderOf (α ^ 34) = 5 := by
  have h (j : ℕ) : orderOf (α ^ j) = 85 / Nat.gcd 85 j := by
    rw [(orderOf_pos_iff.mp (by omega : 0 < orderOf α)).orderOf_pow, hα]
  simp only [h]
  decide +kernel

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.8(1)–(2): a generator polynomial of degree four is irreducible with roots of order 17
or 85, or it is the product of the two irreducible quadratics with roots of order five. -/
private theorem generator_cases (hF : Fintype.card F = 4) (hα : orderOf α = 85) {g : F[X]}
    (hg : g.Monic) (hd : g ∣ X ^ 85 - 1) (h4 : g.natDegree = 4) :
    (∃ β : E, g = minpoly F β ∧ Irreducible g ∧ (orderOf β = 17 ∨ orderOf β = 85)) ∨
      ∃ β γ : E, g = minpoly F β * minpoly F γ ∧ (minpoly F β).natDegree = 2 ∧
        (minpoly F γ).natDegree = 2 ∧ orderOf β = 5 ∧ orderOf γ = 5 := by
  classical
  have hint (j : ℕ) : IsIntegral F (α ^ j) :=
    ((IsPrimitiveRoot.orderOf α).isIntegral (by omega)).pow j
  have hp (j : ℕ) : (α ^ j) ^ 85 = 1 := by rw [pow_right_comm, ← hα, pow_orderOf_eq_one, one_pow]
  have hdeg (S : Finset ℕ) := natDegree_rootGenerator_image_pow F (n := 85) (by decide) hα S
  have huniq {h : F[X]} (hh : h.Monic) (hhd : h ∣ X ^ 85 - 1)
      (he : cyclicCodeOfGen 85 g = cyclicCodeOfGen 85 h) : g = h :=
    ((isCyclicSubmodule_iff_existsUnique_monic_gen (by decide) _).mp
      (isCyclicSubmodule_cyclicCodeOfGen hd)).unique ⟨hg, hd, rfl⟩ ⟨hh, hhd, he⟩
  have hord := orderOf_pow_exponent hα
  rcases exists_exponents hF hα (isCyclicSubmodule_cyclicCodeOfGen hd)
    (by rw [finrank_cyclicCodeOfGen _ _ hg.ne_zero, h4]) with ⟨j, hj, h17, he⟩ | he
  · have := huniq (minpoly.monic (hint j)) (minpoly.dvd _ _ (by simp [hp])) he
    exact .inl ⟨α ^ j, this, this ▸ minpoly.irreducible (hint j), hord.1 j hj h17⟩
  · have hone (j : ℕ) : rootGenerator F (({j} : Finset ℕ).image (α ^ ·)) = minpoly F (α ^ j) := by
      rw [image_singleton, rootGenerator_eq_prod, image_singleton, prod_singleton]
    have h1 := hdeg {17}
    have h2 := hdeg {34}
    rw [hone, hF] at h1 h2
    have hne : minpoly F (α ^ 17) ≠ minpoly F (α ^ 34) := fun h => by
      have h3 := (mem_cosetClosure_iff F (n := 85) hα {17} (j := 34) (by decide)).mpr
        ⟨17, by simp, h⟩
      rw [hF] at h3
      exact absurd h3 (by decide +kernel)
    have hgen : rootGenerator F (({17, 34} : Finset ℕ).image (α ^ ·)) =
        minpoly F (α ^ 17) * minpoly F (α ^ 34) := by
      rw [rootGenerator_eq_prod, image_insert, image_singleton, image_insert, image_singleton,
        prod_pair hne]
    refine .inr ⟨α ^ 17, α ^ 34, ?_, h1.trans (by decide +kernel), h2.trans (by decide +kernel),
      hord.2⟩
    rw [← hgen]
    refine huniq ?_ (rootGenerator_image_pow_dvd_X_pow_sub_one F (by simpa using hp 1) _ _) he
    rw [hgen]
    exact (minpoly.monic (hint 17)).mul (minpoly.monic (hint 34))

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.8(2): both orders in the irreducible case occur, for `α ^ 5` and `α`. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 85) :
    orderOf (α ^ 5) = 17 ∧ (minpoly F (α ^ 5)).natDegree = 4 ∧
      (minpoly F (α ^ 1)).natDegree = 4 := by
  rw [natDegree_minpoly_pow (by decide) hα, natDegree_minpoly_pow (by decide) hα, hF,
    orderOf_pow_of_dvd (by decide) (by rw [hα]; decide), hα]
  decide +kernel

/-- Problem 8.8(3): `X ^ 5 + 1` is a codeword exactly in the case of two quadratic factors. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 85) {g : F[X]} (hg : g.Monic)
    (hd : g ∣ X ^ 85 - 1) (h4 : g.natDegree = 4) : g ∣ X ^ 5 - 1 ↔ ¬ Irreducible g := by
  rcases generator_cases hF hα hg hd h4 with ⟨β, rfl, hi, ho⟩ | ⟨β, γ, rfl, hβ, hγ, hoβ, hoγ⟩
  · refine iff_of_false (fun h => ?_) (not_not.mpr hi)
    have h5 : β ^ 5 = 1 := by
      simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval F β)
    have := orderOf_le_of_pow_eq_one (by decide) h5
    omega
  · refine iff_of_true ?_ fun hi => ?_
    · have hs := (separable_and_splits_of_dvd_X_pow_sub_one (by decide) hα hd).1
      have h (x : E) (hx : orderOf x = 5) : minpoly F x ∣ X ^ 5 - 1 :=
        minpoly.dvd _ _ (by simp [← hx, pow_orderOf_eq_one])
      exact hs.isCoprime.mul_dvd (h β hoβ) (h γ hoγ)
    · rcases hi.isUnit_or_isUnit rfl with h | h <;> have := natDegree_eq_zero_of_isUnit h <;> omega

/-- Problem 8.8(4)–(5): at minimum distance three the generator is irreducible and its roots have
order 85, so they generate the field with `4 ^ 4 = 2 ^ 8` elements. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 85) {g : F[X]} (hg : g.Monic)
    (hd : g ∣ X ^ 85 - 1) (h4 : g.natDegree = 4)
    (h3 : 3 ≤ minDist (cyclicCodeOfGen 85 g : Set (Fin 85 → F))) :
    ∃ β : E, g = minpoly F β ∧ orderOf β = 85 ∧ finrank F (IntermediateField.adjoin F {β}) = 4 := by
  obtain ⟨he, hi, _⟩ := (three_le_minDist_cyclicCodeOfGen_iff (by decide) hd
    (by rw [hF, h4]; decide)).mp h3
  rcases generator_cases hF hα hg hd h4 with ⟨β, rfl, _, ho⟩ | ⟨β, γ, rfl, hβ, hγ, _⟩
  · have ho : orderOf β = 85 := ho.resolve_left fun h => by
      have h17 := dvd_X_pow_sub_one_iff_orderOf_root_dvd.mp (show minpoly F β ∣ X ^ 17 - 1 from
        minpoly.dvd _ _ (by simp [← h, pow_orderOf_eq_one]))
      rw [he] at h17
      exact absurd h17 (by decide)
    refine ⟨β, rfl, ho, ?_⟩
    rw [IntermediateField.adjoin.finrank ((IsPrimitiveRoot.orderOf β).isIntegral (by omega)), h4]
  · rcases hi.isUnit_or_isUnit rfl with h | h <;> have := natDegree_eq_zero_of_isUnit h <;> omega

/-! ### Problem 8.19 -/

/-- Problem 8.19(1): for at least two positive exponents, `q - 1` times the least common multiple of
the `q ^ m i - 1` divides their product. -/
example {ι : Type*} [DecidableEq ι] (q : ℕ) (m : ι → ℕ) {s : Finset ι} (hs : 1 < #s) :
    (q - 1) * s.lcm (fun i => q ^ m i - 1) ∣ ∏ i ∈ s, (q ^ m i - 1) := by
  have hq (i : ι) : q - 1 ∣ q ^ m i - 1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 (m i)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hs
  rw [← insert_erase ha, lcm_insert, prod_insert (notMem_erase a s)]
  have h1 : q - 1 ∣ Nat.gcd (q ^ m a - 1) ((s.erase a).lcm fun i => q ^ m i - 1) :=
    Nat.dvd_gcd (hq a) ((hq b).trans (dvd_lcm (mem_erase.mpr ⟨hab.symm, hb⟩)))
  refine (Nat.mul_dvd_mul_right h1 _).trans ?_
  refine (Nat.gcd_mul_lcm _ _).dvd.trans (Nat.mul_dvd_mul_left _ ?_)
  exact lcm_dvd fun i hi => dvd_prod_of_mem _ hi

/-- Problem 8.19(2): the product is at most `q ^ (∑ i, m i) - 1`, with equality only for one
factor. -/
example {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : 1 < q) {m : ι → ℕ} {s : Finset ι}
    (hs : s.Nonempty) (hm : ∀ i ∈ s, 0 < m i) :
    ∏ i ∈ s, (q ^ m i - 1) ≤ q ^ (∑ i ∈ s, m i) - 1 ∧
      (∏ i ∈ s, (q ^ m i - 1) = q ^ (∑ i ∈ s, m i) - 1 ↔ #s = 1) := by
  obtain ⟨a, ha⟩ := hs
  rw [← insert_erase ha, prod_insert (notMem_erase a s), sum_insert (notMem_erase a s),
    card_insert_of_notMem (notMem_erase a s), pow_add]
  have hA : 1 < q ^ m a := Nat.one_lt_pow (hm a ha).ne' hq
  rcases (s.erase a).eq_empty_or_nonempty with h | h
  · simp [h]
  have hP : ∏ i ∈ s.erase a, (q ^ m i - 1) ≤ q ^ (∑ i ∈ s.erase a, m i) := by
    rw [← prod_pow_eq_pow_sum]
    gcongr
    exact Nat.sub_le _ _
  have hB : 1 < q ^ (∑ i ∈ s.erase a, m i) :=
    Nat.one_lt_pow (sum_pos (fun i hi => hm i (mem_of_mem_erase hi)) h).ne' hq
  have hlt : (q ^ m a - 1) * ∏ i ∈ s.erase a, (q ^ m i - 1) <
      q ^ m a * q ^ (∑ i ∈ s.erase a, m i) - 1 := by
    refine (Nat.mul_le_mul_left _ hP).trans_lt ?_
    rw [Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left (q ^ (∑ i ∈ s.erase a, m i)) (by omega : 0 < q ^ m a)
    omega
  exact ⟨hlt.le, iff_of_false hlt.ne (by have := h.card_pos; omega)⟩

/-- Problem 8.19(7)–(8): at minimum distance three the splitting field has degree `m`, and no power
`α ^ l` of a root with `0 < l < n` is in the base field. -/
example {n : ℕ} {g : F[X]} (hn : 0 < n) (hg : g.Monic) (hd : g ∣ X ^ n - 1)
    (hlen : n * (Fintype.card F - 1) + 1 = Fintype.card F ^ g.natDegree)
    (h3 : 3 ≤ minDist (cyclicCodeOfGen n g : Set (Fin n → F))) :
    (IsSplittingField F E g → finrank F E = g.natDegree) ∧
      ∀ x : E, aeval x g = 0 → ∀ l, 0 < l → l < n → x ^ l ∉ Set.range (algebraMap F E) := by
  obtain ⟨he, hi, -⟩ := (three_le_minDist_cyclicCodeOfGen_iff hn hd hlen.ge).mp h3
  refine ⟨fun h => ?_, fun x hx l h0 hl ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hi
    have hc : n.Coprime (Fintype.card F) := by
      rw [← Nat.coprime_pow_right_iff hi.natDegree_pos, ← hlen]
      simp
    have hl := isLeast_finrank_of_isSplittingField E (a := g) (by rwa [he])
    have hr : AdjoinRoot.root g ≠ 0 := fun h0 => by rw [h0, orderOf_zero] at he; omega
    have hiff (k : ℕ) := natDegree_dvd_iff_orderOf_dvd (m := k) hi
      (by simp : aeval (AdjoinRoot.root g) g = 0) hr
    exact le_antisymm (hl.2 ⟨hi.natDegree_pos, (hiff _).mp dvd_rfl⟩)
      (Nat.le_of_dvd hl.1.1 ((hiff _).mpr hl.1.2))
  · have hgl : g ∣ X ^ l - C a := by
      rw [minpoly.eq_of_irreducible_of_monic hi hx hg]
      exact minpoly.dvd _ _ (by simp [ha])
    exact absurd (h3.trans (minDist_le_two_of_dvd_X_pow_sub_C h0 hl hgl)) (by decide)

/-! ### Problem 8.9 -/

section TwoErrorParents

variable {m : ℕ}

omit [DecidableEq F] [DecidableEq E] in
private theorem aeval_sq (hF : Fintype.card F = 2) (p : F[X]) (x : E) :
    aeval (x ^ 2) p = aeval x p ^ 2 := by
  simpa [hF, aeval_def] using eval₂_pow_card_pow (algebraMap F E) p x 1

/-- Problem 8.9(1)–(3): the binary code with the checks `1` and `3` comes from the parents with the
roots `1, …, 4`, with the roots `1, 2, 3`, and with the roots `2, 3, 4`. Its root set has the
exponents `2`, `4` and `6` too. -/
example (hF : Fintype.card F = 2) {n : ℕ} :
    code F n α {1, 3, 2, 4, 6} = code F n α {1, 3} ∧ bchCode F n α 1 5 = code F n α {1, 3} ∧
      bchCode F n α 1 4 = code F n α {1, 3} ∧ bchCode F n α 2 4 = code F n α {1, 3} ∧
      bchCode F n α 2 3 = code F n α {1, 3} := by
  have h2 (p : F[X]) : aeval (α ^ 2) p = aeval (α ^ 1) p ^ 2 := by rw [pow_one, aeval_sq hF]
  have h4 (p : F[X]) : aeval (α ^ 4) p = (aeval (α ^ 1) p ^ 2) ^ 2 := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, aeval_sq hF, h2]
  have h6 (p : F[X]) : aeval (α ^ 6) p = aeval (α ^ 3) p ^ 2 := by
    rw [show α ^ 6 = (α ^ 3) ^ 2 by ring, aeval_sq hF]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext c <;>
    simp only [mem_bchCode_iff, mem_cyclicCodeOfGen_iff, rootGenerator_dvd_iff, forall_mem_image,
      forall_mem_insert, mem_singleton, forall_eq, Nat.forall_lt_succ_right, Nat.reduceSub,
      Nat.reduceAdd, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, h2, h4, h6,
      pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] <;> tauto

/-- Problem 8.9(4): a parent with at most one root does not give the code, so its largest dimension
is `n - 2`. -/
example (hF : Fintype.card F = 2) (hm : 3 ≤ m) (hα : orderOf α = 2 ^ m - 1) (b : ℕ) {δ : ℕ}
    (hδ : δ ≤ 2) : bchCode F (2 ^ m - 1) α b δ ≠ code F (2 ^ m - 1) α {1, 3} := by
  have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hn : 0 < 2 ^ m - 1 := by omega
  rw [bchCode_eq_cyclicCodeOfGen_image, Ne, cyclicCodeOfGen_rootGenerator_eq_iff F hα]
  intro h
  have hmem {j : ℕ} (hj : j ∈ ({1, 3} : Finset ℕ)) (hjn : j < 2 ^ m - 1) :
      IsConjRoot F (α ^ b) (α ^ j) := by
    have h1 := (mem_cosetClosure_iff F hα {1, 3} hjn).mpr ⟨j, hj, rfl⟩
    rw [← h, mem_cosetClosure_iff F hα _ hjn] at h1
    obtain ⟨s, hs, h1⟩ := h1
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    have : t = 0 := by have := mem_range.mp ht; omega
    simpa [this] using h1
  have hf : IsOfFinOrder α := orderOf_pos_iff.mp (hα ▸ hn)
  obtain ⟨i, hi, h13⟩ := (isConjRoot_pow_iff_modEq hf).mp
    ((hmem (j := 1) (by simp) (by omega)).symm.trans (hmem (j := 3) (by simp) (by omega)))
  have hd : (minpoly F (α ^ 1)).natDegree ≤ m := Nat.le_of_dvd (by omega) (by
    rw [pow_one, natDegree_minpoly_dvd_iff_orderOf_dvd hf, hα, hF])
  have hlt : 2 ^ i ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hF, one_mul, hα] at h13
  have h3 := h13.eq_of_lt_of_lt (by omega) (by omega)
  rcases i with _ | i
  · simp at h3
  · rw [pow_succ] at h3; omega

end TwoErrorParents

/-! ### Problems 8.10 and 8.17 -/

omit [Fintype F] [DecidableEq F] in
private theorem rootGenerator_inv_dvd_reverse (hα : α ≠ 0) (S : Finset ℕ) :
    rootGenerator F (S.image (α⁻¹ ^ ·)) ∣ (rootGenerator F (S.image (α ^ ·))).reverse := by
  rw [rootGenerator_dvd_iff, forall_mem_image]
  intro s hs
  let _ : Invertible (α ^ s) := invertibleOfNonzero (pow_ne_zero s hα)
  have h := (eval₂_reverse_eq_zero_iff (algebraMap F E) (α ^ s) _).mpr
    ((rootGenerator_dvd_iff _ _).mp (dvd_refl (rootGenerator F (S.image (α ^ ·)))) _
      (mem_image_of_mem (α ^ ·) hs))
  rwa [invOf_eq_inv, ← inv_pow] at h

omit [DecidableEq F] in
/-- Problem 8.10(1): the generator polynomial of the reversed code is the reverse of the generator
polynomial `g`, which is `X ^ deg g * g(1 / X)`. -/
example (hF : Fintype.card F = 2) {n : ℕ} (hn : 0 < n) (hα : orderOf α = n) (S : Finset ℕ) :
    rootGenerator F (S.image (α⁻¹ ^ ·)) = (rootGenerator F (S.image (α ^ ·))).reverse := by
  have hα0 : α ≠ 0 := by rintro rfl; rw [orderOf_zero] at hα; omega
  have hm {x : E} (hx : orderOf x = n) : (rootGenerator F (S.image (x ^ ·))).Monic :=
    rootGenerator_image_pow_monic F ((IsPrimitiveRoot.orderOf x).isIntegral (by omega)) S _
  have h1 := rootGenerator_inv_dvd_reverse (F := F) hα0 S
  have h2 := rootGenerator_inv_dvd_reverse (F := F) (inv_ne_zero hα0) S
  rw [inv_inv] at h2
  have hi := hm (x := α⁻¹) (by
    rw [← hα, orderOf_eq_orderOf_iff]
    exact fun k => by rw [inv_pow, inv_eq_one])
  have hr : (rootGenerator F (S.image (α ^ ·))).reverse ≠ 0 := by simpa using (hm hα).ne_zero
  have hle := (natDegree_le_of_dvd h2 (by simpa using hi.ne_zero)).trans (reverse_natDegree_le _)
  refine (eq_of_monic_of_dvd_of_natDegree_le hi ?_ h1 ((reverse_natDegree_le _).trans hle)).symm
  have h3 := FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_ne_zero.mpr hr)
  rwa [hF, pow_one] at h3

/-- Problem 8.10(1): the reversed code is the code for the primitive element `α⁻¹`. -/
example {n : ℕ} (hn : 3 < n) (hα : orderOf α = n) (c : Fin n → F) :
    c ∘ Fin.rev ∈ code F n α {0, 1, 3} ↔ c ∈ code F n α⁻¹ {0, 1, 3} := by
  have h1 : α ^ n = 1 := hα ▸ pow_orderOf_eq_one α
  have hinv {s : ℕ} (hs : s < n) : α ^ (n - s % n) = α⁻¹ ^ s := by
    rw [Nat.mod_eq_of_lt hs, inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hs.le, h1])
  rw [comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff F h1]
  simp only [mem_cyclicCodeOfGen_rootGenerator_iff]
  simp only [forall_mem_image, forall_mem_insert, mem_singleton, forall_eq,
    hinv (by omega : 0 < n), hinv (by omega : 1 < n), hinv hn]

omit [DecidableEq F] in
private theorem le_finrank (hF : Fintype.card F = 2) {m : ℕ} (hm : 0 < m)
    (hα : orderOf α = 2 ^ m - 1) (a b : ℕ) :
    2 ^ m - 4 * m - 2 ≤ finrank F (code F (2 ^ m - 1) α ({0} ∪ {1, 3, a, b})) := by
  classical
  have hn : 0 < 2 ^ m - 1 := by have := Nat.one_lt_two_pow hm.ne'; omega
  have hf : IsOfFinOrder α := orderOf_pos_iff.mp (hα ▸ hn)
  have hint (x : E) (S : Finset ℕ) (hx : x ∈ S.image (α ^ ·)) : IsIntegral F x := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ((IsPrimitiveRoot.orderOf α).isIntegral hf.orderOf_pos).pow j
  have hdeg (x : E) (S : Finset ℕ) (hx : x ∈ S.image (α ^ ·)) : (minpoly F x).natDegree ≤ m := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    refine Nat.le_of_dvd hm ((natDegree_minpoly_dvd_iff_orderOf_dvd hf.pow).mpr ?_)
    rw [hF, ← hα]
    exact orderOf_pow_dvd j
  have h : (rootGenerator F ((({0} : Finset ℕ) ∪ {1, 3, a, b}).image (α ^ ·))).natDegree ≤
      1 + 4 * m := by
    rw [natDegree_rootGenerator F _ fun x hx => hint x _ hx, image_union, image_union]
    refine ((Nat.le_add_right _ _).trans (sum_union_inter).le).trans (Nat.add_le_add ?_ ?_)
    · rw [image_singleton, image_singleton, sum_singleton, pow_zero, minpoly.one, ← C_1,
        natDegree_X_sub_C]
    · refine (sum_le_card_nsmul _ _ m fun p hp => ?_).trans (Nat.mul_le_mul_right m
        (card_image_le.trans (card_image_le.trans card_le_four)))
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact hdeg x _ hx
  rw [finrank_cyclicCodeOfGen _ _ (rootGenerator_monic F _ fun x hx => hint x _ hx).ne_zero]
  omega

omit [Fintype F] [DecidableEq F] in
/-- The intersection with the reversed code, which is given as above by `α⁻¹`. -/
private theorem inf_inv {n : ℕ} (hn : 3 < n) (hα : orderOf α = n) :
    code F n α {0, 1, 3} ⊓ code F n α⁻¹ {0, 1, 3} =
      code F n α ({0} ∪ {1, 3, n - 1, n - 3}) := by
  ext c
  have hinv {s : ℕ} (hs : s ≤ n) : α ^ (n - s) = α⁻¹ ^ s := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by
      rw [← pow_add, Nat.sub_add_cancel hs, ← hα, pow_orderOf_eq_one])
  simp only [Submodule.mem_inf, mem_cyclicCodeOfGen_rootGenerator_iff, mem_union, mem_insert,
    mem_singleton, or_imp, forall_and, forall_eq, hinv hn.le, hinv (by omega : 1 ≤ n), pow_zero]
  tauto

/-- Problem 8.10(2): the intersection with the reversed code has dimension at least
`2 ^ m - 4 * m - 2`. -/
example (hF : Fintype.card F = 2) {m : ℕ} (hm : 0 < m) (hα : orderOf α = 2 ^ m - 1) :
    2 ^ m - 4 * m - 2 ≤
      finrank F ↥(code F (2 ^ m - 1) α {0, 1, 3} ⊓ code F (2 ^ m - 1) α⁻¹ {0, 1, 3}) := by
  by_cases h3 : m < 3
  · interval_cases m <;> simp
  have := Nat.pow_le_pow_right (n := 2) (by decide) (not_lt.mp h3)
  rw [inf_inv (by omega) hα]
  exact le_finrank hF hm hα _ _

omit [DecidableEq F] in
/-- Problem 8.10(4): the intersection has dimension ten for `m = 5`. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 31) :
    finrank F ↥(code F 31 α {0, 1, 3} ⊓ code F 31 α⁻¹ {0, 1, 3}) = 10 := by
  rw [inf_inv (by decide) hα, finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
  decide +kernel

omit [DecidableEq F] in
private theorem two_eq_zero (hF : Fintype.card F = 2) (R : Type*) [CommRing R] [Algebra F R] :
    (2 : R) = 0 := by
  have h := congrArg (algebraMap F R) (Nat.cast_card_eq_zero F)
  rwa [hF, map_natCast, map_zero, Nat.cast_ofNat] at h

omit [DecidableEq F] in
/-- Problems 8.10(3) and 8.17(4): for `m = 4` the check polynomial of the intersection is
`X ^ 2 + X + 1`, and its dimension is two. -/
private theorem generator_inter (hF : Fintype.card F = 2) (hα : orderOf α = 15) :
    rootGenerator F (({0, 1, 3} ∪ {15, 14, 12} : Finset ℕ).image (α ^ ·)) =
        (X + 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) ∧
      (X + 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) * (X ^ 2 + X + 1) = (X ^ 15 - 1 : F[X]) ∧
      finrank F (code F 15 α ({0, 1, 3} ∪ {15, 14, 12})) = 2 := by
  have h2 := two_eq_zero hF F[X]
  have hfac : (X + 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) * (X ^ 2 + X + 1) =
      (X ^ 15 - 1 : F[X]) := by
    linear_combination (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 +
      X ^ 11 + X ^ 12 + X ^ 13 + X ^ 14 + 1) * h2
  have hdeg := natDegree_rootGenerator_image_pow F (n := 15) (by decide) hα
    ({0, 1, 3} ∪ {15, 14, 12})
  rw [hF, show #(cosetClosure 2 15 ({0, 1, 3} ∪ {15, 14, 12})) = 13 by decide +kernel] at hdeg
  have hm : ((X + 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) : F[X]).Monic := by monicity!
  have hd : ((X + 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1) : F[X]).natDegree = 13 := by
    compute_degree!
  have hrm := rootGenerator_image_pow_monic F ((IsPrimitiveRoot.orderOf α).isIntegral (by omega))
    ({0, 1, 3} ∪ {15, 14, 12} : Finset ℕ) fun j => j
  refine ⟨(eq_of_monic_of_dvd_of_natDegree_le hrm hm ?_ (by omega)).symm, hfac, ?_⟩
  · rw [rootGenerator_dvd_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have h15 : (α ^ j) ^ 15 = 1 := by rw [pow_right_comm, ← hα, pow_orderOf_eq_one, one_pow]
    have h := congrArg (aeval (α ^ j)) hfac
    rw [map_mul] at h
    refine (mul_eq_zero.mp (h.trans (by simp [h15]))).resolve_right fun h3 => ?_
    have h3 : (α ^ j) ^ 2 + α ^ j + 1 = 0 := by simpa using h3
    have h31 : α ^ (j * 3) = 1 := by
      rw [pow_mul]
      linear_combination (α ^ j - 1) * h3
    have hj5 := orderOf_dvd_of_pow_eq_one h31
    rw [hα] at hj5
    have h1 : α ^ j = 1 := by
      have hc : ∀ j ∈ ({0, 1, 3} ∪ {15, 14, 12} : Finset ℕ), 15 ∣ j * 3 → 15 ∣ j := by decide
      exact orderOf_dvd_iff_pow_eq_one.mp (hα ▸ hc j hj hj5)
    have h20 := two_eq_zero hF E
    rw [h1] at h3
    exact one_ne_zero (α := E) (by linear_combination h3 - h20)
  · rw [finrank_cyclicCodeOfGen _ _ hrm.ne_zero, hdeg]

/-- Problem 8.17(1)–(2): the code with the generator `(X ^ 5 + 1) * (X ^ 4 + X + 1)` is cyclic of
dimension six, and the weight of the generator is the BCH bound. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 15)
    (h : α ^ 4 + α + 1 = 0) :
    rootGenerator F (({0, 1, 3} : Finset ℕ).image (α ^ ·)) =
        (X ^ 5 + 1) * (X ^ 4 + X + 1) ∧
      finrank F (code F 15 α {0, 1, 3}) = 6 ∧
      minDist (code F 15 α {0, 1, 3} : Set (Fin 15 → F)) = 6 := by
  have h20 := two_eq_zero hF E
  have h15 : α ^ 15 = 1 := hα ▸ pow_orderOf_eq_one α
  have hdeg := natDegree_rootGenerator_image_pow F (n := 15) (by decide) hα {0, 1, 3}
  rw [hF, show #(cosetClosure 2 15 {0, 1, 3}) = 9 by decide +kernel] at hdeg
  have hm : ((X ^ 5 + 1) * (X ^ 4 + X + 1) : F[X]).Monic := by monicity!
  have hd : ((X ^ 5 + 1) * (X ^ 4 + X + 1) : F[X]).natDegree = 9 := by compute_degree!
  have hrm := rootGenerator_image_pow_monic F ((IsPrimitiveRoot.orderOf α).isIntegral (by omega))
    ({0, 1, 3} : Finset ℕ) fun j => j
  have hgen : rootGenerator F (({0, 1, 3} : Finset ℕ).image (α ^ ·)) =
      (X ^ 5 + 1) * (X ^ 4 + X + 1) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le hrm hm ?_ (by omega)).symm
    rw [rootGenerator_dvd_iff]
    simp only [forall_mem_image, forall_mem_insert, mem_singleton, forall_eq, map_mul, map_add,
      map_pow, aeval_X, map_one, pow_zero, one_pow, pow_one, h, mul_zero, true_and]
    exact ⟨by linear_combination 3 * h20, by
      rw [← pow_mul, h15]; linear_combination ((α ^ 3) ^ 4 + α ^ 3 + 1) * h20⟩
  refine ⟨hgen, by rw [finrank_cyclicCodeOfGen _ _ hrm.ne_zero, hdeg], le_antisymm ?_
    (le_minDist_cyclicCodeOfGen_rootGenerator F hα _ 0 (a := 1) (δ := 6)
      (by decide) (by rw [hF]; decide +kernel))⟩
  let w : Fin 15 → F := ![1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0]
  have hw : w ∈ code F 15 α {0, 1, 3} := by
    rw [mem_cyclicCodeOfGen_iff, hgen]
    refine dvd_of_eq ?_
    simp [w, wordToPolyF, Fin.sum_univ_succ, Fin.val_succ, ← C_mul_X_pow_eq_monomial]
    ring
  refine (minDist_le_hammingDist hw (zero_mem _) fun h0 => ?_).trans ?_
  · simpa [w] using congrFun h0 0
  · rw [hammingDist_zero_right]
    have : hammingNorm w = 6 := by simp [hammingNorm, w, Finset.card_filter, Fin.sum_univ_succ]
    rw [this]; rfl

/-- Problem 8.17(3)–(4): the intersection with the reversed code contains the word
`110110110110110`, and has dimension two and minimum distance ten. -/
example (hF : Fintype.card F = 2) (hα : orderOf α = 15) :
    let C' := code F 15 α ({0, 1, 3} ∪ {15, 14, 12})
    (∀ c, c ∈ C' ↔ c ∈ code F 15 α {0, 1, 3} ∧ c ∘ Fin.rev ∈ code F 15 α {0, 1, 3}) ∧
      ![1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0] ∈ C' ∧ finrank F C' = 2 ∧
      minDist (C' : Set (Fin 15 → F)) = 10 := by
  intro C'
  obtain ⟨hgen, _, hk⟩ := generator_inter hF hα
  refine ⟨fun c => ?_, ?_, hk, le_antisymm (not_lt.mp fun h => ?_)
    (le_minDist_cyclicCodeOfGen_rootGenerator F hα _ 11 (a := 1) (δ := 10)
      (by decide) (by rw [hF]; decide +kernel))⟩
  · rw [comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff F (hα ▸ pow_orderOf_eq_one α),
      ← Submodule.mem_inf,
      cyclicCodeOfGen_rootGenerator_inf]
    rfl
  · rw [mem_cyclicCodeOfGen_iff, hgen]
    refine dvd_of_eq ?_
    simp [wordToPolyF, Fin.sum_univ_succ, Fin.val_succ, ← C_mul_X_pow_eq_monomial]
    ring
  · have h11 := sum_ceilDiv_pow_le_card C' (d := 11) (Order.add_one_le_of_lt h)
    rw [hk, hF] at h11
    exact absurd h11 (by decide)

/-! ### Problem 8.18 -/

/-- Problem 8.18(1)–(4): the quaternary code of length 15 whose words have sum zero and the roots
`α ^ 2, …, α ^ 5` is the BCH code with the roots `1, α, …, α ^ 5`, and comes from the
Reed–Solomon code with these roots. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 15) (c : Fin 15 → F) :
    ((∑ i, c i = 0 ∧ algebraMap F E ∘ c ∈ bchCode E 15 α 2 5) ↔ c ∈ bchCode F 15 α 0 7) ∧
      (c ∈ bchCode F 15 α 0 7 ↔ algebraMap F E ∘ c ∈ bchCode E 15 α 0 7) ∧
      cosetClosure 4 15 ((range 6).image (0 + ·)) = {0, 1, 2, 3, 4, 5, 8, 12} ∧
      7 ≤ minDist (bchCode F 15 α 0 7 : Set (Fin 15 → F)) := by
  refine ⟨?_, mem_bchCode_iff_map F α 0 7 c, by decide +kernel, le_minDist_bchCode F hα 0 7⟩
  have h0 : ∑ i, c i = 0 ↔ c ∈ code F 15 α {0} := by
    rw [mem_cyclicCodeOfGen_rootGenerator_iff]
    simp [← map_sum]
  rw [h0, ← mem_bchCode_iff_map, bchCode_eq_cyclicCodeOfGen_image, ← Submodule.mem_inf,
    cyclicCodeOfGen_rootGenerator_inf, bchCode_eq_cyclicCodeOfGen_image]
  exact iff_of_eq (congrArg (c ∈ ·) ((cyclicCodeOfGen_rootGenerator_eq_iff F hα _ _).mpr
    (by rw [hF]; decide +kernel)))

omit [DecidableEq F] [DecidableEq E] in
/-- Problem 8.18(5): the missing syndrome at `α` is the fourth power of the syndrome at `α ^ 4`. -/
example (hF : Fintype.card F = 4) (hα : orderOf α = 15) (y : Fin 15 → F) :
    aeval α (wordToPolyF y) = aeval (α ^ 4) (wordToPolyF y) ^ 4 := by
  have h := eval₂_pow_card_pow (algebraMap F E) (wordToPolyF y) (α ^ 4) 1
  rw [hF, pow_one, ← pow_mul, ← pow_mod_orderOf, hα, pow_one] at h
  exact h

end CslibFrontierTests.CyclicCodeRoots
