/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.AssignmentTester
public import CslibFrontier.Computability.PCP.LocalTest.Property
public import CslibFrontier.Foundations.BooleanAnalysis.CondorcetElection
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local testers for linearity, dictators, and subclasses of dictators

Formalizes O'Donnell's Chapter 7.1 local testing results [O'Donnell, §7.1][ODonnell2014] in the
`Cslib.PCP.LocalTest` model:

* **Example 7.3** (`Cslib.BitString.isLocalTester_blrTest`): `PCP.HadamardTester.blrTest` is a
  3-query local tester for linear (parity) functions with rejection rate `1`.
* **NAE Test** (`Cslib.BitString.naeTest`): the 3-query not-all-equal Condorcet test, whose
  acceptance probability equals `condorcetWinnerProb`.
* **Theorem 7.6** (`Cslib.BitString.blrAndNaeTest`, `Cslib.BitString.isLocalTester_blrAndNaeTest`):
  performing both the BLR and NAE tests gives a 6-query local tester for dictators with rejection
  rate `1 / 10`.
* **BLR+NAE Test and Theorem 7.7** (`Cslib.BitString.blrPlusNaeTest`,
  `Cslib.BitString.isLocalTester_blrPlusNaeTest`): uniformly mixing the BLR and NAE tests gives a
  3-query local tester for dictators with rejection rate `1 / 20`.
* **Theorem 7.9** (`Cslib.BitString.dictatorSubclassTest`,
  `Cslib.BitString.isLocalTester_dictatorSubclassTest`): mixing the BLR+NAE test with local
  correction on the indicator `1_S` gives a 3-query local tester for any subclass
  `{longCode i | i ∈ S}` of dictators with rejection rate `1 / 100`.

## Main definitions

* `Cslib.BitString.naeTest`: the 3-query NAE local test.
* `Cslib.BitString.blrAndNaeTest`: the 6-query conjunction of BLR and NAE.
* `Cslib.BitString.blrPlusNaeTest`: the 3-query 50/50 mixture of BLR and NAE.
* `Cslib.BitString.selfCorrectTrueTest`: the 2-query local-correction test checking
  `selfCorrect f x y = true`.
* `Cslib.BitString.dictatorSubclassTest`: the 3-query 50/50 mixture of `blrPlusNaeTest` and
  `selfCorrectTrueTest` on `fun i => decide (i ∈ S)`.

## Main results

* `Cslib.BitString.isLocalTester_blrTest`: Example 7.3 (BLR is a 3-query local tester for parities
  with rejection rate `1`).
* `Cslib.BitString.acceptProb_naeTest`: `(naeTest ι).acceptProb f = condorcetWinnerProb f`.
* `Cslib.BitString.isLocalTester_blrAndNaeTest`: Theorem 7.6 (6-query dictator tester, rate
  `1 / 10`).
* `Cslib.BitString.isLocalTester_blrPlusNaeTest`: Theorem 7.7 (3-query dictator tester, rate
  `1 / 20`).
* `Cslib.BitString.isLocalTester_dictatorSubclassTest`: Theorem 7.9 (3-query tester for any
  subclass of dictators, rate `1/100`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.1, pp. 174–178][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset PCP
open scoped BigOperators

section Definitions

variable (ι : Type*)

/-- The **NAE Test** [O'Donnell, §7.1, pp. 175–176][ODonnell2014] as a 3-query local test on
`f : (ι → Bool) → Bool`: each coordinate independently draws a uniform permutation in
`Equiv.Perm (Fin 3)` (in bijection with the 6 not-all-equal triples in `Bool³`), queries `f` at
the three pairwise vote vectors `condorcetVotes π 0, 1, 2`, and accepts iff the three outcomes are
not all equal. -/
@[expose] def naeTest : LocalTest (ι → Bool) (ι → Equiv.Perm (Fin 3)) (Fin 3) Bool where
  query π := ![condorcetVotes π 0, condorcetVotes π 1, condorcetVotes π 2]
  Accepts _ a := ¬(a 0 = a 1 ∧ a 1 = a 2)

/-- The **6-query BLR-and-NAE Test** [O'Donnell, Theorem 7.6][ODonnell2014]: performs both the BLR
linearity test and the NAE test on independent random coins, accepting iff both accept. -/
@[expose] def blrAndNaeTest :
    LocalTest (ι → Bool) (((ι → Bool) × (ι → Bool)) × (ι → Equiv.Perm (Fin 3)))
      (Fin 3 ⊕ Fin 3) Bool :=
  (HadamardTester.blrTest ι).and (naeTest ι)

/-- The **3-query BLR+NAE Test** [O'Donnell, §7.1, pp. 176–177][ODonnell2014]: with probability
`1 / 2` performs the BLR test and with probability `1 / 2` performs the NAE test. -/
@[expose] def blrPlusNaeTest :
    LocalTest (ι → Bool)
      (Bool × (((ι → Bool) × (ι → Bool)) × (ι → Equiv.Perm (Fin 3)))) (Fin 3) Bool :=
  LocalTest.mix fun b =>
    if b then (HadamardTester.blrTest ι).comapRand Prod.fst
    else (naeTest ι).comapRand Prod.snd

variable {ι}

/-- The 2-query local-correction test at a fixed point `x : ι → Bool`: picks uniformly random
`y : ι → Bool`, queries `f y` and `f (x + y)`, and accepts iff `selfCorrect f x y = true`. -/
@[expose] def selfCorrectTrueTest (x : ι → Bool) :
    LocalTest (ι → Bool) (ι → Bool) (Fin 2) Bool where
  query y := ![y, x + y]
  Accepts _ a := (a 0 ^^ a 1) = true

/-- The **3-query subclass-of-dictators test** [O'Donnell, Theorem 7.9][ODonnell2014] for a subset
`S : Finset ι`: with probability `1 / 2` runs `blrPlusNaeTest ι`, and with probability `1 / 2`
locally corrects `f` at the indicator string `fun i => decide (i ∈ S)` (padded to 3 queries) and
accepts iff the corrected bit is `true`. -/
@[expose] def dictatorSubclassTest [DecidableEq ι] (S : Finset ι) :
    LocalTest (ι → Bool)
      (Bool × ((Bool × (((ι → Bool) × (ι → Bool)) × (ι → Equiv.Perm (Fin 3)))) × (ι → Bool)))
      (Fin 3) Bool :=
  LocalTest.mix fun b =>
    if b then (blrPlusNaeTest ι).comapRand Prod.fst
    else ((selfCorrectTrueTest (fun i => decide (i ∈ S))).padQueries (by decide : 2 ≤ 3)).comapRand
      Prod.snd

end Definitions

section Analysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem card_bitString_cast :
    (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

omit [Fintype ι] [DecidableEq ι] in
private theorem parityOn_singleton_eq_longCode (i : ι) :
    parityOn ({i} : Finset ι) = longCode i :=
  funext (parityOn_singleton i)

/-- **Example 7.3** [O'Donnell, §7.1, p. 174][ODonnell2014]: `HadamardTester.blrTest` is a 3-query
local tester for the property of being a linear (parity) function with rejection rate `1`. -/
theorem isLocalTester_blrTest :
    (HadamardTester.blrTest ι).IsLocalTester (Set.range (parityOn (ι := ι))) 1 where
  lam_pos := zero_lt_one
  complete := by
    rintro _ ⟨S, rfl⟩
    rw [HadamardTester.acceptProb_blrTest, blrAcceptance_parityOn]
  sound f ε _ _ hacc := by
    rw [HadamardTester.acceptProb_blrTest, one_mul] at hacc
    obtain ⟨S, hS⟩ := exists_hammingDist_parityOn_le_of_le_blrAcceptance hacc
    exact ⟨parityOn S, ⟨S, rfl⟩, by rwa [card_bitString_cast]⟩

/-- The acceptance probability of `naeTest` equals `condorcetWinnerProb`. -/
theorem acceptProb_naeTest (f : (ι → Bool) → Bool) :
    (naeTest ι).acceptProb f = condorcetWinnerProb f := by
  rw [LocalTest.acceptProb, condorcetWinnerProb]
  refine expect_congr rfl fun π _ => ?_
  have hiff : (naeTest ι).Passes f π ↔ ∃ c, IsCondorcetWinner (fun _ => f) π c := by
    have hex : (∃ c, IsCondorcetWinner (fun _ => f) π c) ↔
        IsCondorcetWinner (fun _ => f) π 0 ∨ IsCondorcetWinner (fun _ => f) π 1 ∨
          IsCondorcetWinner (fun _ => f) π 2 :=
      ⟨fun ⟨c, hc⟩ => by fin_cases c <;> simp_all, by rintro (h | h | h) <;> exact ⟨_, h⟩⟩
    rw [hex]
    simp only [LocalTest.Passes, naeTest, Matrix.cons_val, IsCondorcetWinner,
      show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide]
    cases f (condorcetVotes π 0) <;> cases f (condorcetVotes π 1) <;>
      cases f (condorcetVotes π 2) <;> decide
  classical
  exact if_congr hiff rfl rfl

/-- Every dictator passes the NAE test with probability `1`. -/
theorem acceptProb_naeTest_longCode (i : ι) : (naeTest ι).acceptProb (longCode i) = 1 := by
  rw [LocalTest.acceptProb_eq_one_iff]
  intro π
  simp only [LocalTest.Passes, naeTest, longCode, condorcetVotes, Matrix.cons_val]
  exact (by decide : ∀ σ : Equiv.Perm (Fin 3),
    ¬(decide (σ 0 < σ (0 + 1)) = decide (σ 1 < σ (1 + 1)) ∧
      decide (σ 1 < σ (1 + 1)) = decide (σ 2 < σ (2 + 1)))) (π i)

/-- **Shared BLR + NAE soundness core** [O'Donnell, Proof of Theorem 7.6, p. 176][ODonnell2014]:
if `0 ≤ ε ≤ 1` and both `blrAcceptance f ≥ 1 - ε / 10` and `condorcetWinnerProb f ≥ 1 - ε / 10`,
then `f` is `(ε / 10)`-close to some dictator `longCode i`. -/
private theorem exists_hammingDist_longCode_le_of_le_blr_and_nae {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hblr : 1 - (1 / 10 : ℝ) * ε ≤ blrAcceptance f)
    (hnae : 1 - (1 / 10 : ℝ) * ε ≤ condorcetWinnerProb f) :
    ∃ i : ι, (hammingDist f (longCode i) : ℝ) / Fintype.card (ι → Bool) ≤ (1 / 10 : ℝ) * ε := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  obtain ⟨S, hS⟩ := exists_hammingDist_parityOn_le_of_le_blrAcceptance hblr
  have hcS : 1 - (1 / 5 : ℝ) * ε ≤ fourierCoeff F S := by
    have hcoeff := fourierCoeff_signVal f S
    rw [mul_div_assoc] at hcoeff
    linarith
  have hw1 : 1 - (9 / 20 : ℝ) * ε ≤ levelWeight 1 F := by
    linarith [condorcetWinnerProb_le f]
  have hcard : #S = 1 := by
    by_contra hne
    have hnotmem : S ∉ univ.filter (fun T : Finset ι => #T = 1) := by
      simp [hne]
    have hsub : fourierCoeff F S ^ 2 + levelWeight 1 F ≤ 1 := by
      rw [levelWeight, ← Finset.sum_insert (f := fun T => fourierCoeff F T ^ 2) hnotmem,
        ← sum_fourierCoeff_sq_signVal f]
      exact sum_le_univ_sum_of_nonneg fun T => sq_nonneg _
    have hsq : (1 - (1 / 5 : ℝ) * ε) ^ 2 ≤ fourierCoeff F S ^ 2 :=
      pow_le_pow_left₀ (by linarith) hcS 2
    nlinarith
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  rwa [← parityOn_singleton_eq_longCode, card_bitString_cast]

/-- **Theorem 7.6** [O'Donnell, §7.1, p. 176][ODonnell2014]: performing both the BLR test and the
NAE test yields a 6-query local tester for the property of being a dictator with rejection rate
`1 / 10`. -/
theorem isLocalTester_blrAndNaeTest :
    (blrAndNaeTest ι).IsLocalTester (Set.range (longCode (ι := ι))) (1 / 10) where
  lam_pos := by norm_num
  complete := by
    rintro _ ⟨i, rfl⟩
    rw [LocalTest.acceptProb_eq_one_iff]
    intro r
    rw [blrAndNaeTest, LocalTest.passes_and]
    refine ⟨?_, ?_⟩
    · have h1 : (HadamardTester.blrTest ι).acceptProb (longCode i) = 1 := by
        rw [← parityOn_singleton_eq_longCode, HadamardTester.acceptProb_blrTest,
          blrAcceptance_parityOn]
      exact (LocalTest.acceptProb_eq_one_iff _).mp h1 r.1
    · exact (LocalTest.acceptProb_eq_one_iff _).mp (acceptProb_naeTest_longCode i) r.2
  sound f ε hε0 hε1 hacc := by
    have hblr : 1 - (1 / 10 : ℝ) * ε ≤ blrAcceptance f := by
      rw [← HadamardTester.acceptProb_blrTest]
      exact hacc.trans (LocalTest.acceptProb_and_le_left (naeTest ι) f)
    have hnae : 1 - (1 / 10 : ℝ) * ε ≤ condorcetWinnerProb f := by
      rw [← acceptProb_naeTest]
      exact hacc.trans (LocalTest.acceptProb_and_le_right (naeTest ι) f)
    obtain ⟨i, hi⟩ := exists_hammingDist_longCode_le_of_le_blr_and_nae hε0 hε1 hblr hnae
    exact ⟨longCode i, ⟨i, rfl⟩, hi.trans (by linarith)⟩

/-- Exact acceptance probability of `blrPlusNaeTest`: the average of `blrAcceptance` and
`condorcetWinnerProb`. -/
theorem acceptProb_blrPlusNaeTest (f : (ι → Bool) → Bool) :
    (blrPlusNaeTest ι).acceptProb f = (blrAcceptance f + condorcetWinnerProb f) / 2 := by
  rw [blrPlusNaeTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
    ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
    HadamardTester.acceptProb_blrTest, acceptProb_naeTest]

/-- **Theorem 7.7** [O'Donnell, §7.1, p. 177][ODonnell2014]: the 3-query `BLR+NAE` test is a
local tester for the property of being a dictator with rejection rate `1 / 20`. -/
theorem isLocalTester_blrPlusNaeTest :
    (blrPlusNaeTest ι).IsLocalTester (Set.range (longCode (ι := ι))) (1 / 20) where
  lam_pos := by norm_num
  complete := by
    rintro _ ⟨i, rfl⟩
    rw [acceptProb_blrPlusNaeTest, ← parityOn_singleton_eq_longCode, blrAcceptance_parityOn,
      parityOn_singleton_eq_longCode, ← acceptProb_naeTest, acceptProb_naeTest_longCode]
    norm_num
  sound f ε hε0 hε1 hacc := by
    have hblr_le : blrAcceptance f ≤ 1 := by
      rw [← HadamardTester.acceptProb_blrTest]
      exact (HadamardTester.blrTest ι).acceptProb_le_one f
    have hnae_le : condorcetWinnerProb f ≤ 1 := by
      rw [← acceptProb_naeTest]
      exact (naeTest ι).acceptProb_le_one f
    rw [acceptProb_blrPlusNaeTest] at hacc
    have hblr : 1 - (1 / 10 : ℝ) * ε ≤ blrAcceptance f := by linarith
    have hnae : 1 - (1 / 10 : ℝ) * ε ≤ condorcetWinnerProb f := by linarith
    obtain ⟨i, hi⟩ := exists_hammingDist_longCode_le_of_le_blr_and_nae hε0 hε1 hblr hnae
    exact ⟨longCode i, ⟨i, rfl⟩, hi.trans (by linarith)⟩

/-- Acceptance probability of `selfCorrectTrueTest x`. -/
theorem acceptProb_selfCorrectTrueTest (x : ι → Bool) (f : (ι → Bool) → Bool) :
    (selfCorrectTrueTest x).acceptProb f =
      𝔼 y, if selfCorrect f x y = true then (1 : ℝ) else 0 := by
  classical
  rw [LocalTest.acceptProb]
  refine expect_congr rfl fun y _ => if_congr ?_ rfl rfl
  simp only [LocalTest.Passes, selfCorrectTrueTest, selfCorrect, Matrix.cons_val]

/-- **Theorem 7.9** [O'Donnell, §7.1, pp. 177–178][ODonnell2014]: for any subset `S : Finset ι`,
`dictatorSubclassTest S` is a 3-query local tester for the dictator subclass
`{longCode i | i ∈ S}` with rejection rate `1 / 100`. -/
theorem isLocalTester_dictatorSubclassTest (S : Finset ι) :
    (dictatorSubclassTest S).IsLocalTester (longCode '' (S : Set ι)) (1 / 100) where
  lam_pos := by norm_num
  complete := by
    rintro _ ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    rw [dictatorSubclassTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_padQueries]
    have h1 : (blrPlusNaeTest ι).acceptProb (longCode i) = 1 :=
      isLocalTester_blrPlusNaeTest.complete _ ⟨i, rfl⟩
    have h2 : (𝔼 y, if selfCorrect (longCode i) (fun j => decide (j ∈ S)) y = true then (1 : ℝ)
        else 0) = 1 := by
      have hsc : ∀ y, selfCorrect (longCode i) (fun j => decide (j ∈ S)) y = true := fun y => by
        rw [← parityOn_singleton_eq_longCode, selfCorrect_parityOn, parityOn_singleton_eq_longCode]
        simpa [longCode] using hiS
      simp [hsc]
    rw [acceptProb_selfCorrectTrueTest, h1, h2]
    norm_num
  sound f ε hε0 hε1 hacc := by
    rw [dictatorSubclassTest] at hacc
    have hsub₁ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply
      (fun b => if b then (blrPlusNaeTest ι).comapRand Prod.fst else
        ((selfCorrectTrueTest (fun i => decide (i ∈ S))).padQueries (by decide : 2 ≤ 3)).comapRand
          Prod.snd) f true
    have hsub₂ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply
      (fun b => if b then (blrPlusNaeTest ι).comapRand Prod.fst else
        ((selfCorrectTrueTest (fun i => decide (i ∈ S))).padQueries (by decide : 2 ≤ 3)).comapRand
          Prod.snd) f false
    simp only [ite_true, Bool.false_eq_true, ite_false, Fintype.card_bool, Nat.cast_ofNat,
      LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_padQueries] at hsub₁ hsub₂
    have hbn : 1 - (1 / 20 : ℝ) * ((2 / 5 : ℝ) * ε) ≤ (blrPlusNaeTest ι).acceptProb f := by
      linarith
    obtain ⟨_, ⟨i, rfl⟩, hdist⟩ := isLocalTester_blrPlusNaeTest.sound f ((2 / 5 : ℝ) * ε)
      (by linarith) (by linarith) hbn
    have hiS : i ∈ S := by
      by_contra hnot
      have hdist_p : (hammingDist f (parityOn ({i} : Finset ι)) : ℝ) / 2 ^ Fintype.card ι ≤
          (2 / 5 : ℝ) * ε := by
        rwa [parityOn_singleton_eq_longCode, ← card_bitString_cast]
      have hcorr := one_sub_two_mul_le_expect_selfCorrect hdist_p (fun j => decide (j ∈ S))
      have hval : parityOn ({i} : Finset ι) (fun j => decide (j ∈ S)) = false := by
        rw [parityOn_singleton_eq_longCode, longCode_apply, decide_eq_false_iff_not]
        exact hnot
      rw [hval] at hcorr
      have hsum : (𝔼 y, if selfCorrect f (fun j => decide (j ∈ S)) y = true then (1 : ℝ) else 0) +
          (𝔼 y, if selfCorrect f (fun j => decide (j ∈ S)) y = false then (1 : ℝ) else 0) = 1 := by
        rw [← expect_add_distrib]
        trans (𝔼 _y : ι → Bool, (1 : ℝ))
        · refine expect_congr rfl fun y _ => ?_
          cases selfCorrect f (fun j => decide (j ∈ S)) y <;> norm_num
        · exact Fintype.expect_const 1
      rw [acceptProb_selfCorrectTrueTest] at hsub₂
      linarith
    exact ⟨longCode i, ⟨i, hiS, rfl⟩, hdist.trans (by linarith)⟩

end Analysis

end Cslib.BitString
