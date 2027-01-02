/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Accumulator.Concrete
import CslibFrontierTests.Crypto.Pairing

/-!
# GUO Accumulator and Strong-RSA Security Tests

Consolidated concrete accumulator checks and Strong-RSA security counterexamples.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulator

open Cslib.Crypto Turing.MultiTapeTM

/-- The hash of the examples: `0 ↦ 3`, `1 ↦ 5`, and every other element to `7`. -/
def testH : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | _ => 7

/- ### Commitment, membership proofs and the update -/

example : guoExponent testH {0, 1} = 15 := by decide

example : guoCommit 35 2 testH {0, 1} = 8 := by decide

/-- The membership proofs `π_0 = 2 ^ 5 = 32` and `π_1 = 2 ^ 3 = 8`. -/
example : guoSubsetWitness 35 2 testH {0, 1} {0} = 32 ∧
    guoSubsetWitness 35 2 testH {0, 1} {1} = 8 := by decide

example : guoVerifySubset 35 8 3 32 = true ∧ guoVerifySubset 35 8 5 8 = true := by decide

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1}) (testH 0)
    (guoSubsetWitness 35 2 testH {0, 1} {0}) = true :=
  guoVerifySubset_singleton 35 2 testH (by decide) (by decide) (by decide) (by decide)

/-- Inserting `2` raises the commitment to the power `7`: `8 ^ 7 ≡ 22`. -/
example : guoCommit 35 2 testH (insert 2 {0, 1}) = powMod 35 (guoCommit 35 2 testH {0, 1}) 7 :=
  guoCommit_insert 35 2 testH (by decide)

example : powMod 35 8 7 = 22 ∧ guoCommit 35 2 testH {0, 1, 2} = 22 := by decide

/- ### The commitment from a list -/

/-- Alice computes the commitment to `{0, 1}` from the list `[0, 1]` as `2 ^ (3 * 5) ≡ 8`; for a
list without duplicates the exponents agree by `List.prod_toFinset`. -/
example : guoCommit 35 2 testH [0, 1].toFinset = powMod 35 2 ([0, 1].map testH).prod :=
  congrArg (powMod 35 2) (List.prod_toFinset testH (by decide))

example : powMod 35 2 ([0, 1].map testH).prod = 8 := by decide

/-- Duplicates are erased before multiplying: `[0, 0]` lists the set `{0}`, whose commitment is
`2 ^ 3 = 8`, but the product along the list gives `2 ^ 9 ≡ 22`. -/
example : guoCommit 35 2 testH [0, 0].toFinset = 8 ∧ powMod 35 2 ([0, 0].map testH).prod = 22 := by
  decide

/- ### Non-membership proofs -/

/-- Alice's proof for `2`: `-γ = 6`, the inverse of `-15 ≡ 6` modulo `7`, and
`β = (6 * 15 + 1) / 7 = 13`, so `b = 2 ^ 13 ≡ 2`. -/
example : guoNonMemCoeff 7 15 = 6 ∧ guoNonMemWitness 35 2 7 15 = 2 := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- Bob's check: `2 ^ 7 ≡ 23 ≡ 2 * 8 ^ 6`. -/
example : guoVerifyNonMem 35 2 8 7 2 (-6) = true := by decide

example : guoVerifyNonMem 35 2 (guoCommit 35 2 testH {0, 1}) (testH 2)
    (guoNonMemWitness 35 2 (testH 2) (guoExponent testH {0, 1}))
    (-(guoNonMemCoeff (testH 2) (guoExponent testH {0, 1}) : ℤ)) = true :=
  guoVerifyNonMem_guoCommit 35 2 (by decide) (by decide) (by norm_num [testH])
    (by simp [testH]; norm_num) (by simp [testH])

example : guoNonMemCoeff 7 15 < 7 := guoNonMemCoeff_lt (by norm_num) 15

/-- Alice's attempt for the member `0`, whose hash `3` divides `E = 15`, does not verify. -/
example : guoVerifyNonMem 35 2 8 3 (guoNonMemWitness 35 2 3 15)
    (-(guoNonMemCoeff 3 15 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/- ### Aggregation -/

/-- The membership proofs of `0` and `1` against the commitment `22` to `{0, 1, 2}`. -/
example : guoSubsetWitness 35 2 testH {0, 1, 2} {0} = 18 ∧
    guoSubsetWitness 35 2 testH {0, 1, 2} {1} = 22 := by decide

/-- Shamir's trick returns `23 = 2 ^ 7`, the aggregate proof of `{0, 1}`. -/
example : commonRoot 35 3 5 18 22 = 23 ∧ guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1} = 23 := by
  unfold commonRoot BinaryGcd.modInv
  decide

example : guoVerifySubset 35 22 (3 * 5) (commonRoot 35 3 5 18 22) = true :=
  guoVerifySubset_commonRoot (by decide) (by decide) (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (testH 0 * testH 1)
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_pair 35 2 testH (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (guoExponent testH {0, 1})
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_subsetWitness 35 2 testH (by decide) (by decide) (by decide) (by decide)

/-- The aggregate splits: `23 ^ 5 ≡ 18`, the membership proof of `0`. -/
example : powMod 35 23 5 = 18 ∧ guoVerifySubset 35 22 3 (powMod 35 23 5) = true :=
  ⟨by decide, guoVerifySubset_split (f := 5) (by decide) (by decide)⟩

/- ### Boundary validation and rejection witnesses -/

/-- Non-unit commitments (`c = 2` modulo `6`, `c = 0` modulo `35`) are rejected by both verifiers,
even when the raw congruence `b ^ e ≡ c [MOD N]` holds. -/
example : powMod 6 2 3 = 2 ∧ guoVerifySubset 6 2 3 2 = false ∧
    guoVerifySubset 35 0 3 0 = false ∧ guoVerifyNonMem 35 2 0 3 0 (-1) = false := by
  decide

/-- Alice's non-membership proof needs a unit base: for `(N, g, h, E) = (15, 3, 5, 6)`, both `g`
and `3 ^ 6 ≡ 9` fail coprimality, so `guoVerifyNonMem` rejects it. -/
example : guoVerifyNonMem 15 3 (powMod 15 3 6) 5 (guoNonMemWitness 15 3 5 6)
    (-(guoNonMemCoeff 5 6 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- Exponents `e ∈ {0, 1}` are rejected universally by `guoVerifySubset` and `guoVerifyNonMem`,
blocking trivial `h = 1` simultaneous forgeries and arbitrary-`b` `h = 0` forgeries. -/
example (N g c b : ℕ) (γ : ℤ) :
    guoVerifySubset N c 0 b = false ∧ guoVerifySubset N c 1 b = false ∧
      guoVerifyNonMem N g c 0 b γ = false ∧ guoVerifyNonMem N g c 1 b γ = false := by
  simp [guoVerifySubset, guoVerifyNonMem]

/-- Degenerate moduli `N ∈ {0, 1}` and zero commitment `c = 0` are rejected universally. -/
example (N g c e b : ℕ) (γ : ℤ) :
    guoVerifySubset 0 c e b = false ∧ guoVerifySubset 1 c e b = false ∧
      guoVerifyNonMem 0 g c e b γ = false ∧ guoVerifyNonMem 1 g c e b γ = false ∧
      guoVerifySubset N 0 e b = false ∧ guoVerifyNonMem N g 0 e b γ = false := by
  refine ⟨by simp [guoVerifySubset], by simp [guoVerifySubset],
    by simp [guoVerifyNonMem], by simp [guoVerifyNonMem], ?_, ?_⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨hN, _, hc, _⟩ := guoVerifySubset_eq_true_iff.mp h
    have : N = 1 := (Nat.coprime_zero_left N).mp hc
    omega
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨hN, _, _, hc, _⟩ := guoVerifyNonMem_eq_true_iff.mp h
    have : N = 1 := (Nat.coprime_zero_left N).mp hc
    omega

/-- Non-unit bases `g` are rejected universally by `guoVerifyNonMem`. -/
example (N g c h b : ℕ) (γ : ℤ) (hng : ¬ Nat.Coprime g N) :
    guoVerifyNonMem N g c h b γ = false :=
  Bool.eq_false_iff.mpr fun hv => hng (guoVerifyNonMem_eq_true_iff.mp hv).2.2.1

/-- Non-canonical shifted proofs `b + k * N` and commitments `c + k * N` (`1 ≤ k`) are rejected
universally, preventing proof and commitment malleability. -/
example (N g c e b k : ℕ) (γ : ℤ) (hk : 1 ≤ k) :
    guoVerifySubset N c e (b + k * N) = false ∧
      guoVerifySubset N (c + k * N) e b = false ∧
      guoVerifyNonMem N g c e (b + k * N) γ = false ∧
      guoVerifyNonMem N g (c + k * N) e b γ = false := by
  have hle : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
  refine ⟨Bool.eq_false_iff.mpr fun h => ?_, Bool.eq_false_iff.mpr fun h => ?_,
    Bool.eq_false_iff.mpr fun h => ?_, Bool.eq_false_iff.mpr fun h => ?_⟩
  · obtain ⟨_, _, _, hlt, _⟩ := guoVerifySubset_eq_true_iff.mp h
    omega
  · obtain ⟨hN, _, _, _, hpow⟩ := guoVerifySubset_eq_true_iff.mp h
    rw [powMod_of_ne_zero (by omega)] at hpow
    have hlt : b ^ e % N < N := Nat.mod_lt _ (by omega)
    omega
  · obtain ⟨_, _, _, _, _, hlt, _⟩ := guoVerifyNonMem_eq_true_iff.mp h
    omega
  · obtain ⟨_, _, _, _, hlt, _, _⟩ := guoVerifyNonMem_eq_true_iff.mp h
    omega

/-- Primality: the hashes `4` and `2` are distinct and not coprime, in either order. -/
example : ¬ Nat.Coprime 4 (guoExponent (fun _ : ℕ => 2) {0}) ∧
    ¬ Nat.Coprime 2 (guoExponent (fun _ : ℕ => 4) {0}) := by decide

/-- With a collision, `gcd(H x, E) ≠ 1` exhibits it. -/
example : ∃ y ∈ ({0} : Finset ℕ), y ≠ 1 ∧ (fun _ : ℕ => 3) y = (fun _ : ℕ => 3) 1 :=
  exists_collision_of_not_coprime_guoExponent (by norm_num) (by simp; norm_num) (by decide)
    (by decide)

example : Nat.Coprime (testH 2) (guoExponent testH {0, 1}) :=
  coprime_guoExponent (by norm_num [testH]) (by simp [testH]; norm_num) (by simp [testH])

/- ### The root from a membership and a non-membership proof -/

/-- Modulo `15` with `g = 2` and the hash `3`, `a = 2` is a membership proof against `c = 8`, and
`(b, γ) = (8, 0)` a non-membership proof, since `8 ^ 3 ≡ 2`. The root is `8`. -/
example : guoVerifySubset 15 8 3 2 = true ∧ guoVerifyNonMem 15 2 8 3 8 0 = true ∧
    guoForgeryRoot 15 2 8 0 = 8 := by decide

example : powMod 15 (guoForgeryRoot 15 2 8 0) 3 = 2 % 15 :=
  powMod_guoForgeryRoot (c := 8) (by decide) (by decide)

/-- With `γ = -1`: modulo `35` with `g = 32 = 2 ^ 5` and the hash `5`, `a = 3` proves membership
against `c = 3 ^ 5 ≡ 33`, and `(b, γ) = (6, -1)` non-membership, since `6 ^ 5 ≡ 6 ≡ 32 * 33`. The
root is `6 * 3⁻¹ ≡ 6 * 12 ≡ 2`. -/
example : guoVerifySubset 35 33 5 3 = true ∧ guoVerifyNonMem 35 32 33 5 6 (-1) = true ∧
    guoForgeryRoot 35 3 6 (-1) = 2 := by
  unfold guoForgeryRoot BinaryGcd.modInv
  decide

example : powMod 35 (guoForgeryRoot 35 3 6 (-1)) 5 = 32 % 35 :=
  powMod_guoForgeryRoot (c := 33) (by decide) (by decide)

/- ### Polynomial time -/

/-- `computableInPolyTime_guoVerifySubset` on all four inputs, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => guoVerifySubset p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encBool :=
  computableInPolyTime_guoVerifySubset (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoVerifyNonMem` for `N = 35`, `g = 2`, `c = 8`, `h = 7`, with `b` read
from `encNat` and `γ` from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℤ => guoVerifyNonMem 35 2 8 7 p.1 p.2)
    (encProd encNat encIntBin) encBool :=
  computableInPolyTime_guoVerifyNonMem (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemCoeff` on `(h, E)`, read as a pair on `encNat`: the natural
number `-γ`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ => guoNonMemCoeff p.1 p.2) (encProd encNat encNat)
    encNat :=
  computableInPolyTime_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_neg_guoNonMemCoeff` for `h = 7`, with `E` read from `encNat`: Alice's `γ`
on `encIntBin`, the encoding in which `computableInPolyTime_guoVerifyNonMem` reads it. -/
example : ComputableInPolyTime (fun E : ℕ => -(guoNonMemCoeff 7 E : ℤ)) encNat encIntBin :=
  computableInPolyTime_neg_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemWitness` on `(N, g, h, E)`, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ => guoNonMemWitness p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoForgeryRoot` for `N = 35`, with `a`, `b` read from `encNat` and `γ`
from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℤ => guoForgeryRoot 35 p.1 p.2.1 p.2.2)
    (encProd encNat (encProd encNat encIntBin)) encNat :=
  computableInPolyTime_guoForgeryRoot (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoCommit_toFinset` where Alice reads the modulus, the base and a list of
words, which may repeat, for a hash `H` on words computable in polynomial time. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => guoCommit p.1.1 p.1.2 H p.2.toFinset)
      (encProd (encProd encNat encNat) (encList encBits)) encNat :=
  computableInPolyTime_guoCommit_toFinset (by fun_prop) (by fun_prop) (by fun_prop) hH

/-- `computableInPolyTime_guoExponent_toFinset` supplies `E` for a list of words to the certificate
of Alice's non-membership proof. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun l : List (List Bool) => guoNonMemWitness 35 2 7 (guoExponent H l.toFinset))
      (encList encBits) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop)
    (computableInPolyTime_guoExponent_toFinset (by fun_prop) hH)

end CslibFrontierTests.Crypto.GUOAccumulator

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulatorSecurity

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/- ### A forgery when the order is known -/

example : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide

/-- The constant forgery `(c, x, a, (b, γ)) = (8, [], 2, (8, 0))` wins with probability `1` at
`(N, g) = (15, 2)` with `H = 3`. -/
theorem guoAccumulatorGame_const (n : ℕ) :
    guoAccumulatorGame (fun _ => PMF.pure ⟨15, 2⟩) (fun _ => 3)
      (fun _ _ => pure ⟨8, [], 2, 8, 0⟩) n = PMF.pure true := by
  have h : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide
  simp [guoAccumulatorGame, h]

/-- The security theorem, applied to the constant forger above, shows that the strong RSA
assumption does not hold for the constant setup `(15, 2)`. -/
example : ¬ StrongRSA fun _ => PMF.pure ⟨15, 2⟩ := by
  intro hS
  have hA : GUOForger.IsPPT fun _ _ => pure ⟨8, [], 2, 8, 0⟩ :=
    (ComputableInPolyTime.const _).isPPTOn
  have hneg := hS.negligible_guoAccumulatorGame (H := fun _ => 3)
    (ComputableInPolyTime.const _) hA
  simp only [guoAccumulatorGame_const] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/- ### Degenerate exponents and moduli are rejected by `GUOForgery.isValid` -/

/-- Even on an honest RSA modulus `1 < N` with unit base and commitment, `H x = 1` cannot win
`GUOForgery.isValid`, and degenerate moduli `N ∈ {0, 1}` are universally rejected. -/
example (H : List Bool → ℕ) (p : GUOParams) (f : GUOForgery) (g : ℕ) :
    GUOForgery.isValid (fun _ => 1) p f = false ∧
      GUOForgery.isValid H ⟨0, g⟩ f = false ∧
      GUOForgery.isValid H ⟨1, g⟩ f = false := by
  simp [GUOForgery.isValid, guoVerifySubset]

end CslibFrontierTests.Crypto.GUOAccumulatorSecurity

namespace CslibFrontierTests.Crypto.AccumulatorConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Primitives.Accumulator Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.CatalanoFioreVC Cslib.Crypto.Protocols.KZG
open scoped NNReal ENNReal

private theorem three_pow_mod_four (m : ℕ) : 3 ^ m % 4 = 1 ∨ 3 ^ m % 4 = 3 := by
  induction m with
  | zero => left; decide
  | succ k ih =>
    rcases ih with h | h <;> simp [pow_succ, Nat.mul_mod, h]

private theorem isStrongRSASolution_four_two_false (x e : ℕ) :
    isStrongRSASolution ⟨4, 2⟩ (x, e) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [isStrongRSASolution, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨hpow, he⟩
  rw [powMod_of_ne_zero (by decide), Nat.pow_mod] at hpow
  rcases e with _ | _ | k
  · simp at hpow
  · exact he rfl
  · have hlt : x % 4 < 4 := Nat.mod_lt x (by decide)
    rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
      rw [h] at hpow
    · simp [pow_succ] at hpow
    · simp at hpow
    · have h2 : 2 ^ (k + 2) % 4 = 0 := by
        have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
        rw [this, Nat.mul_mod_right]
      simp [h2] at hpow
    · rcases three_pow_mod_four (k + 2) with h3 | h3 <;> simp [h3] at hpow

private theorem strongRSA_succWithin_four_two {Resource : Type*}
    (Within : ℕ → Resource → StrongRSAAdversary → Prop) :
    Game.SuccWithin (strongRSAGame fun _ => PMF.pure ⟨4, 2⟩) Within (fun _ _ => 0) := by
  intro n _ adv _
  have h0 :
      Game.succProbability
          (Game.witnessSearch (PMF.pure (⟨4, 2⟩ : GUOParams)) id isStrongRSASolution (adv n)) =
        0 :=
    Game.succProbability_witnessSearch_eq_zero
      (fun p hp w => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        exact isStrongRSASolution_four_two_false w.1 w.2)
      (adv n)
  simpa [strongRSAGame, Game.withSetup, Game.witnessSearch] using h0.le

private noncomputable def guoFourTwoSetup : ℕ → PMF GUOParams := fun _ => PMF.pure ⟨4, 2⟩

private noncomputable def exactFinsetAcc :
    UniversalAccumulator Unit ℕ (Finset ℕ) Unit Unit where
  setup := PMF.pure ()
  eval _ S := S
  add _ _ acc y := insert y acc
  delete _ _ acc y := acc.erase y
  proveMem _ _ _ := ()
  verifyMem _ acc x _ := decide (x ∈ acc)
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ acc x _ := decide (x ∉ acc)
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private noncomputable def trivialAcc : UniversalAccumulator Unit ℕ Unit Unit Unit where
  setup := PMF.pure ()
  eval _ _ := ()
  add _ _ _ _ := ()
  delete _ _ _ _ := ()
  proveMem _ _ _ := ()
  verifyMem _ _ _ _ := true
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ _ _ _ := true
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private noncomputable def exactHomogVC : VectorCommitment Unit 1 Bool Bool Unit Unit where
  setup := PMF.pure ()
  commit _ m := m 0
  openAt _ _ _ := ()
  verify _ C _ mi _ := decide (C = mi)
  updateCommit _ _ _ _ _ newMsg := newMsg
  updateOpen _ _ _ _ _ _ _ := ()

private noncomputable def exactVecTopVC :
    VectorCommitment Unit 2 Bool (Fin 2 → Bool) Unit Unit where
  setup := PMF.pure ()
  commit _ m := m
  openAt _ _ _ := ()
  verify _ C i mi _ := decide (C i = mi)
  updateCommit _ C _ j _ newMsg := Function.update C j newMsg
  updateOpen _ _ _ _ _ _ _ := ()

private noncomputable def exactSubVC :
    SubvectorCommitment Unit 2 Bool (Fin 2 → Bool) Unit Unit Unit where
  toVectorCommitment := exactVecTopVC
  openSubvector _ _ _ := ()
  verifySubvector _ C I vals _ := decide (∀ i ∈ I, C i = vals i)

private noncomputable def twoSlotSubVC :
    SubvectorCommitment Unit 2 Bool ((Fin 2 → Bool) × (Fin 2 → Bool)) Unit Unit Unit where
  setup := PMF.pure ()
  commit _ m := (m, m)
  openAt _ _ _ := ()
  verify _ C i mi _ := decide (C.1 i = mi)
  updateCommit _ C _ j _ v := (Function.update C.1 j v, Function.update C.2 j v)
  updateOpen _ _ _ _ _ _ _ := ()
  openSubvector _ _ _ := ()
  verifySubvector _ C I vals _ :=
    decide (∀ i ∈ I, (if I.card = 1 then C.1 i else C.2 i) = vals i)

private noncomputable def nonLocalSubVC :
    SubvectorCommitment Unit 2 Bool (Fin 2 → Bool) Unit Unit Unit where
  toVectorCommitment := exactVecTopVC
  openSubvector _ _ _ := ()
  verifySubvector _ C _ vals _ := decide (C = vals)

private def merkleDomIdx (x : List Bool) : ℕ :=
  if x.length == 1 then (x.headD false).toNat
  else 2 + 2 * ((undelimit x).headD false).toNat + ((dropDelimited x).headD false).toNat

private theorem mem_merkleDom_one {x : List Bool}
    (hx : merkleHashDomain (fun _ w => w.length == 1) 1 x = true) :
    x = [false] ∨ x = [true] ∨
      ∃ a b : Bool, x = encProd encBits encBits ([a], [b]) := by
  simp only [merkleHashDomain, Bool.or_eq_true, beq_iff_eq, isDigestPair_eq_true_iff] at hx
  rcases hx with hlen | ⟨l, r, hl, hr, rfl⟩
  · rcases x with _ | ⟨b, _ | _⟩
    · simp at hlen
    · cases b <;> simp
    · simp at hlen
  · rcases l with _ | ⟨a, _ | _⟩
    · simp at hl
    · rcases r with _ | ⟨b, _ | _⟩
      · simp at hr
      · exact Or.inr (Or.inr ⟨a, b, rfl⟩)
      · simp at hr
    · simp at hl

private theorem merkleDomIdx_lt_and_inj {x y : List Bool}
    (hx : merkleHashDomain (fun _ w => w.length == 1) 1 x = true)
    (hy : merkleHashDomain (fun _ w => w.length == 1) 1 y = true) (hne : x ≠ y) :
    merkleDomIdx x < 6 ∧ merkleDomIdx x ≠ merkleDomIdx y := by
  rcases mem_merkleDom_one hx with rfl | rfl | ⟨a₁, b₁, rfl⟩ <;>
    rcases mem_merkleDom_one hy with rfl | rfl | ⟨a₂, b₂, rfl⟩ <;>
    (try cases a₁) <;> (try cases b₁) <;> (try cases a₂) <;> (try cases b₂) <;>
    first | exact absurd rfl hne | simp [merkleDomIdx, encProd_apply, delimit]

private noncomputable def trivialBitVC : VectorCommitment Unit 2 Bool Unit Unit Unit where
  setup := PMF.pure ()
  commit _ _ := ()
  openAt _ _ _ := ()
  verify _ _ _ _ _ := true
  updateCommit _ _ _ _ _ _ := ()
  updateOpen _ _ _ _ _ _ _ := ()

-- Unconditional Strong-RSA concrete bounds (including `H` taking value `1`) and collision break.
-- `guoFourTwoSetup` emits `(4, 2)` as a non-unit unconditional Strong-RSA fixture, so zero win
-- probability is expected.
example :
    let Hprime : ℕ → Bool → ℕ := fun _ b => if b then 3 else 5
    Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Bool ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hprime n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Bool GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hprime n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro Hprime
  refine ⟨?_, ?_⟩
  · exact succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA
      guoFourTwoSetup Hprime (strongRSA_succWithin_four_two fun _ _ _ => True)
  · exact succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA
      guoFourTwoSetup Hprime (strongRSA_succWithin_four_two fun _ _ _ => True)

example :
    let Hone : ℕ → Bool → ℕ := fun _ b => if b then 3 else 1
    Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Bool ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hone n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro Hone
  exact succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA
    guoFourTwoSetup Hone (strongRSA_succWithin_four_two fun _ _ _ => True)

example :
    let Hcol : ℕ → Bool → ℕ := fun _ _ => 3
    let unitSetup : ℕ → PMF GUOParams := fun _ => PMF.pure ⟨15, 2⟩
    Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Bool GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hcol n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (MemForgery Bool ℕ)) n =>
          (guoUniversalAccumulator (unitSetup n)
            (Hcol n)).toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro Hcol unitSetup
  refine ⟨?_, ?_⟩
  · exact succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA
      guoFourTwoSetup Hcol (strongRSA_succWithin_four_two fun _ _ _ => True)
  · exact not_succWithin_guoUniversalAccumulator_memSoundness_of_hash_collision
      unitSetup Hcol (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (by decide : (false : Bool) ≠ true) rfl (by decide)
      (fun p hp => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        exact ⟨by decide, by decide⟩)
      (fun _ p => pure ⟨{false}, true, p.base % p.modulus⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Known-order universal and non-membership probability-1 breaks at `(N, g) = (15, 2)`.
example :
    let setup : ℕ → PMF GUOParams := fun _ => PMF.pure ⟨15, 2⟩
    let H : ℕ → Unit → ℕ := fun _ _ => 3
    ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Unit ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Unit GUONonMemProof)) n =>
          (guoUniversalAccumulator (setup n) (H n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro setup H
  let u : GUOParams → ℕ := fun _ => 4
  have hord : ∀ p ∈ (setup 0).support,
      1 < p.modulus ∧ p.base ^ u p ≡ 1 [MOD p.modulus] ∧
        Nat.Coprime (H 0 ()) (u p) := by
    intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨by decide, ?_, by decide⟩
    decide
  refine ⟨?_, ?_⟩
  · exact not_succWithin_guoUniversalAccumulator_universalSoundness_of_knownOrder
      setup H (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2) (n₀ := 0) (r₀ := ()) () u (by decide)
      hord (fun _ p => pure ⟨1, (), 1, ⟨knownOrderRoot p.modulus (u p) (H 0 ()) p.base, 0⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)
  · exact not_succWithin_guoUniversalAccumulator_nonMemSoundness_of_knownOrder
      setup H (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2) (n₀ := 0) (r₀ := ()) () u (by decide)
      hord (fun _ p => pure ⟨{()}, (), ⟨knownOrderRoot p.modulus (u p) (H 0 ()) p.base, 0⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Non-vacuous exact (`ε = 0`) vs trivial (`= 1`) accumulator and VC / Verkle separations.
example :
    Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (UniversalForgery ℕ (Finset ℕ) Unit Unit)) n =>
          exactFinsetAcc.universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (MemForgery ℕ Unit)) n =>
          exactFinsetAcc.toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (NonMemForgery ℕ Unit)) n =>
          exactFinsetAcc.nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (MemForgery ℕ Unit)) n =>
          trivialAcc.toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  have huniv : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (UniversalForgery ℕ (Finset ℕ) Unit Unit)) n =>
        exactFinsetAcc.universalSoundnessGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (UniversalAccumulator.succProbability_universalSoundnessGame_eq_zero
      (A := exactFinsetAcc) (fun _ _ f ⟨hm, hn⟩ => by
        simp only [exactFinsetAcc, decide_eq_true_eq] at hm hn
        exact hn hm) (adv n)).le
  refine ⟨huniv, ?_, ?_, ?_⟩
  · exact UniversalAccumulator.succWithin_memSoundnessGame_of_universalSoundness
      (fun _ => exactFinsetAcc)
      (fun _ _ _ _ _ _ _ hx => by simp [exactFinsetAcc, hx]) huniv
  · exact UniversalAccumulator.succWithin_nonMemSoundnessGame_of_universalSoundness
      (fun _ => exactFinsetAcc)
      (fun _ _ _ _ _ _ hx => by simp [exactFinsetAcc, hx]) huniv
  · exact not_succWithin_memSoundnessGame_of_forger (fun _ => trivialAcc.toDynamicAccumulator)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (fun _ => ⟨∅, 0, ()⟩) (fun _ _ => ⟨Finset.notMem_empty 0, rfl⟩)
      (fun _ _ => pure ⟨∅, 0, ()⟩) (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

example :
    let vtHet : VerkleTree Unit 2 1 Bool (Fin 2 → Bool) Bool Unit Unit Unit Unit :=
      ⟨exactVecTopVC, exactHomogVC, rfl⟩
    Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
          exactSubVC.toVectorCommitment.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (VerkleEquivocation 1 1 Bool Bool Bool Unit Unit)) n =>
          (VerkleTree.homogeneous exactHomogVC).positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit →
            ProbComp (VerkleEquivocation 2 1 Bool (Fin 2 → Bool) Bool Unit Unit)) n =>
          vtHet.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool Unit Unit)) n =>
          trivialBitVC.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro vtHet
  have hsub : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (SubvectorEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
        exactSubVC.subvectorBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (SubvectorCommitment.succProbability_subvectorBindingGame_eq_zero
      (svc := exactSubVC) (fun _ _ eqv ⟨⟨i, hi, hne⟩, hv₁, hv₂⟩ => by
        simp only [exactSubVC, exactVecTopVC, decide_eq_true_eq] at hv₁ hv₂
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        exact hne ((hv₁ i hi₁).symm.trans (hv₂ i hi₂))) (adv n)).le
  have hhomog : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 1 Bool Bool Unit)) n =>
        exactHomogVC.positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (VectorCommitment.succProbability_positionBindingGame_eq_zero
      (vc := exactHomogVC) (fun _ _ eqv ⟨hne, hv₁, hv₂⟩ => by
        simp only [exactHomogVC, decide_eq_true_eq] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)) (adv n)).le
  have htop : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
        exactVecTopVC.positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (VectorCommitment.succProbability_positionBindingGame_eq_zero
      (vc := exactVecTopVC) (fun _ _ eqv ⟨hne, hv₁, hv₂⟩ => by
        simp only [exactVecTopVC, decide_eq_true_eq] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)) (adv n)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SubvectorCommitment.succWithin_positionBindingGame_of_subvectorBinding
      (fun _ => exactSubVC)
      (fun _ _ _ C i vals _ => by
        rcases i with ⟨_ | _ | _, hi⟩ <;> simp [exactSubVC, exactVecTopVC]
        omega)
      hsub
  · exact VerkleTree.succWithin_positionBindingGame_homogeneous (fun _ => exactHomogVC) hhomog
  · have hv := VerkleTree.succWithin_positionBindingGame (fun _ => vtHet) htop hhomog
    exact fun n _ adv _ => by simpa using hv n ((), ()) adv ⟨trivial, trivial⟩
  · exact not_succWithin_positionBindingGame_of_equivocator (fun _ => trivialBitVC)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (fun _ => ⟨(), 0, false, true, (), ()⟩)
      (fun _ _ => ⟨by decide, rfl, rfl⟩)
      (fun _ _ => pure ⟨(), 0, false, true, (), ()⟩) (fun _ _ => ProbComp.eval_pure _)
      trivial (by norm_num)

-- Colliding-hash probability-1 sharpness on `merkleDynamicAccumulator` and `merkleVC`.
example :
    let keyDist : ℕ → PMF (List Bool) := fun _ => PMF.pure []
    let Hconst : List Bool → List Bool → List Bool := fun _ _ => [false]
    let leafValid : ℕ → List Bool → Bool := fun _ x => x.length == 1
    let enc : ∀ _ : ℕ, Bool ↪ List Bool := fun _ => ⟨fun b => [b], fun _ _ h => by simpa using h⟩
    ¬ Game.SuccWithin
        (fun (adv : ℕ → List Bool → ProbComp (MemForgery Bool MerkleMemWitness)) n =>
          (merkleDynamicAccumulator (keyDist n) Hconst (enc n)).memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → List Bool →
            ProbComp (PositionEquivocation 1 (List Bool) (List Bool) (List (List Bool)))) n =>
          (merkleVC (keyDist n) Hconst (leafValid n) 1 1).positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro keyDist Hconst leafValid enc
  refine ⟨?_, ?_⟩
  · exact not_succWithin_merkleDynamicAccumulator_memSoundness_of_collision keyDist Hconst enc
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (by decide : (false : Bool) ≠ true) (fun _ _ => rfl)
      (fun _ _ => pure ⟨{false}, true, ⟨0, []⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)
  · exact not_succWithin_merkleVC_positionBinding_of_collision keyDist Hconst leafValid
      (fun _ => 1) (fun _ => 1) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) rfl (by decide : ([false] : List Bool) ≠ [true]) rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ k => pure ⟨Hconst k [false], 0, [false], [true], [], []⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Non-vacuous Merkle concrete `Game.SuccWithin` bounds: `merkleDynamicAccumulator` with injective
-- `Hinj` and domain-restricted fixed-length `merkleVC` (`ℓ = 1`) under uniform `Fin 6` keys.
example :
    let keyDist : ℕ → PMF (List Bool) := fun _ => PMF.pure []
    let Hinj : List Bool → List Bool → List Bool := fun _ x => x
    let enc : ∀ _ : ℕ, Bool ↪ List Bool := fun _ => ⟨fun b => [b], fun _ _ h => by simpa using h⟩
    let vcKeyDist : ℕ → PMF (List Bool) :=
      fun _ => (PMF.uniformOfFintype (Fin 6)).map (fun r => List.replicate r.val false)
    let Hvc : List Bool → List Bool → List Bool := fun k x => [decide (k.length = merkleDomIdx x)]
    let leafSpace : ℕ → List Bool → Bool := fun _ x => x.length == 1
    Game.SuccWithin
        (fun (adv : ℕ → List Bool → ProbComp (MemForgery Bool MerkleMemWitness)) n =>
          (merkleDynamicAccumulator (keyDist n) Hinj (enc n)).memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → List Bool →
            ProbComp (PositionEquivocation 2 (List Bool) (List Bool) (List (List Bool)))) n =>
          (merkleVC (vcKeyDist n) Hvc (leafSpace 1) 1 2).positionBindingGame (adv n))
        (fun n (_ : Unit) adv => ∃ p, ∀ k,
          ProbComp.eval (merkleVCExtractCollision Hvc k <$> adv n k) = PMF.pure p)
        (fun _ _ => (5 : ℝ≥0) / 6) := by
  intro keyDist Hinj enc vcKeyDist Hvc leafSpace
  have hCR : Game.SuccWithin (collisionGameFor keyDist Hinj (fun _ _ _ => true))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro n _ adv _
    have h0 :
        Game.succProbability (collisionGameFor keyDist Hinj (fun _ _ _ => true) adv n) = 0 := by
      simp only [collisionGameFor, Game.withSetup, collisionExperiment]
      exact Game.succProbability_witnessSearch_eq_zero
        (fun k _ pair => Bool.eq_false_iff.mpr fun h => by
          simp [isCollisionFor, Hinj] at h)
        (adv n)
    exact h0.le
  refine ⟨succWithin_merkleDynamicAccumulator_memSoundness_of_collision keyDist Hinj enc hCR, ?_⟩
  refine succWithin_merkleVC_positionBinding_of_collision vcKeyDist Hvc leafSpace
    (fun _ => 1) (fun _ => 2) (fun _ _ _ _ => rfl)
    (Within := fun n (_ : Unit) adv => ∃ p, ∀ k, ProbComp.eval (adv n k) = PMF.pure p)
    (ε := fun _ _ => (5 : ℝ≥0) / 6) ?_
  intro n _ adv ⟨p, hp⟩
  rw [collisionGameFor, Game.withSetup, Game.succProbability]
  simp_rw [collisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure, hp, PMF.pure_bind]
  dsimp only [vcKeyDist]
  rw [PMF.bind_map, PMF.bind_apply]
  classical
  simp only [Function.comp_def, PMF.pure_apply, mul_ite, mul_one, mul_zero, eq_comm (a := true),
    isCollisionFor_eq_true_iff]
  by_cases hdom : merkleHashDomain leafSpace 1 p.1 = true ∧
      merkleHashDomain leafSpace 1 p.2 = true ∧ p.1 ≠ p.2
  · obtain ⟨hlt, hneIdx⟩ := merkleDomIdx_lt_and_inj hdom.1 hdom.2.1 hdom.2.2
    let r₀ : Fin 6 := ⟨merkleDomIdx p.1, hlt⟩
    have hle :
        ∑' r : Fin 6, (if merkleHashDomain leafSpace 1 p.1 = true ∧
            merkleHashDomain leafSpace 1 p.2 = true ∧ p.1 ≠ p.2 ∧
            Hvc (List.replicate r.val false) p.1 = Hvc (List.replicate r.val false) p.2
          then PMF.uniformOfFintype (Fin 6) r else 0) ≤ (((5 : ℝ≥0) / 6 : ℝ≥0) : ℝ≥0∞) := by
      calc _ ≤ ∑' r : Fin 6, (if r = r₀ then 0 else (6 : ℝ≥0∞)⁻¹) := by
            refine tsum_le_tsum fun r => ?_
            split_ifs with h1 h2 h2
            · subst h2
              simp [Hvc, r₀, hneIdx] at h1
            · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
              norm_num
            · exact zero_le
            · exact zero_le
        _ = (((5 : ℝ≥0) / 6 : ℝ≥0) : ℝ≥0∞) := by
            rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
              Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
              Fintype.card_fin]
            simp [div_eq_mul_inv]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)
  · have hzero :
        ∑' r : Fin 6, (if merkleHashDomain leafSpace 1 p.1 = true ∧
            merkleHashDomain leafSpace 1 p.2 = true ∧ p.1 ≠ p.2 ∧
            Hvc (List.replicate r.val false) p.1 = Hvc (List.replicate r.val false) p.2
          then PMF.uniformOfFintype (Fin 6) r else 0) = 0 := by
      rw [tsum_fintype,
        Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hdom ⟨h.1, h.2.1, h.2.2.1⟩]
    rw [hzero]
    simp

-- Non-vacuous Catalano–Fiore concrete `Game.SuccWithin` over `ℤˣ` (`-1` has no square root).
example :
    let pp₀ : CFParams ℤˣ 1 := ⟨-1, fun _ => 2⟩
    let setup : ℕ → PMF (CFParams ℤˣ 1) := fun _ => PMF.pure pp₀
    Game.SuccWithin
      (fun (adv : ℕ → CFParams ℤˣ 1 → ProbComp (PositionEquivocation 1 ℤ ℤˣ ℤˣ)) n =>
        (catalanoFioreVC (setup n)).positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro pp₀ setup
  refine succWithin_catalanoFioreVC_positionBinding_of_rootExtraction setup
    (Within := fun (_ : ℕ) (_ : Unit) _ => True) (ε := fun _ _ => 0)
    (fun _ pp hp => by
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by norm_num⟩)
    fun n _ solver _ => ?_
  have h0 : Game.succProbability
      (Game.witnessSearch (setup n) id
        (fun pp w => decide (w.root ^ pp.exponents w.index = pp.base)) (solver n)) = 0 :=
    Game.succProbability_witnessSearch_eq_zero
      (fun pp hp w => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        rcases Int.units_eq_one_or w.root with h | h <;> simp [pp₀, h])
      (solver n)
  exact h0.le

-- Non-vacuous `kzgTrapdoorGame` break (fixed `τ = 2`) and `SuccWithin` transfer (`kzgSubvectorVC`).
example :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let d : ℕ → ℕ := fun _ => 1
    let τPure : ℕ → PMF (ZMod (Pairing.primePairing.G₀.order desc5)) := fun _ => PMF.pure 2
    let τUnif : ℕ → PMF (ZMod (Pairing.primePairing.G₀.order desc5)) :=
      fun _ => PMF.uniformOfFintype (ZMod 5)
    let ω : ∀ _ : ℕ, Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) :=
      fun _ i => (i : ZMod 5)
    ¬ Game.SuccWithin (kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      Game.SuccWithin
        (fun (adv : ℕ → KZGSRS Pairing.primePairing desc5 1 →
            ProbComp (PositionEquivocation 2 (ZMod (Pairing.primePairing.G₀.order desc5))
              (Pairing.primePairing.G₀.Carrier desc5)
              (Pairing.primePairing.G₀.Carrier desc5))) n =>
          (kzgSubvectorVC Pairing.primePairing desc5 1 (τUnif n)
            (ω n)).toVectorCommitment.positionBindingGame (adv n))
        (fun n (_ : Unit) adv => ∃ w, ∀ srs,
          ProbComp.eval (kzgVCExtractTrapdoor (ω n) <$> adv n srs) = PMF.pure w)
        (fun _ _ => (1 : ℝ≥0) / 5) := by
  intro desc5 d τPure τUnif ω
  have hbreak :
      ¬ Game.SuccWithin (kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
    let solver : ∀ _ : ℕ, KZGSRS Pairing.primePairing desc5 1 →
        ProbComp (KZGTrapdoorWitness Pairing.primePairing desc5) :=
      fun _ _ => pure ⟨1, (1 : ZMod 5)⟩
    have hg : kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure solver 0 =
        PMF.pure true :=
      Game.witnessSearch_eq_pure_true (fun _ => ⟨1, (1 : ZMod 5)⟩)
        (fun τ hτ => by
          rw [PMF.mem_support_pure_iff] at hτ
          subst hτ
          have hgen : Pairing.primePairing.G₀.generator desc5 = (1 : ZMod 5) := rfl
          simp only [decide_eq_true_eq]
          refine ⟨by decide, ?_⟩
          change (1 : ZMod 5) = ((2 : ZMod 5) - 1)⁻¹ • Pairing.primePairing.G₀.generator desc5
          rw [hgen, show (2 : ZMod 5) - 1 = 1 by decide]
          simp)
        (fun _ _ => ProbComp.eval_pure _)
    exact Game.SuccWithin.not_of_lt 0 () solver trivial
      (by simpa [hg, Game.succProbability] using (by norm_num : (1 : ℝ≥0) / 2 < 1))
  refine ⟨hbreak, ?_⟩
  refine succWithin_kzgSubvectorVC_positionBinding_of_trapdoorSearch (d := d)
    (Within := fun n (_ : Unit) solver => ∃ w, ∀ srs, ProbComp.eval (solver n srs) = PMF.pure w)
    (ε := fun _ _ => (1 : ℝ≥0) / 5) τUnif ω ?_
  intro n _ solver ⟨w, hw⟩
  rw [kzgTrapdoorGame, Game.witnessSearch, Game.withSetup, Game.succProbability]
  simp_rw [ProbComp.eval_bind, ProbComp.eval_pure, hw, PMF.pure_bind]
  rw [PMF.bind_apply]
  classical
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero, eq_comm (a := true), decide_eq_true_eq]
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hle :
      ∑' τ : ZMod 5, (if τ ≠ w.point ∧
          w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5
        then τUnif n τ else 0) ≤ (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by
    have huniq : ∀ τ : ZMod 5,
        τ ≠ w.point ∧ w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5 →
        τ = w.point + w.witness⁻¹ := by
      intro τ h
      have hgen : Pairing.primePairing.G₀.generator desc5 = (1 : ZMod 5) := rfl
      have hw' : w.witness = (τ - w.point)⁻¹ := by simpa [hgen] using h.2
      calc τ = w.point + (τ - w.point) := by ring
        _ = w.point + ((τ - w.point)⁻¹)⁻¹ := by rw [inv_inv]
        _ = w.point + w.witness⁻¹ := by rw [hw']
    calc ∑' τ : ZMod 5, (if τ ≠ w.point ∧
            w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5
          then τUnif n τ else 0)
        ≤ ∑' τ : ZMod 5, (if τ = w.point + w.witness⁻¹ then (5 : ℝ≥0∞)⁻¹ else 0) := by
          refine tsum_le_tsum fun τ => ?_
          split_ifs with h1 h2 h2
          · dsimp only [τUnif]
            rw [PMF.uniformOfFintype_apply, ZMod.card]
            norm_num
          · exact absurd (huniq τ h1) h2
          · exact zero_le
          · rfl
      _ = (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by simp
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

-- Positive boundary witness: honest KZG subvector opening at `d = 2, q = 2` accepts both on
-- `Finset.univ` and on `{0}` with a padded vector differing off `{0}`.
example (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 2 (PMF.pure τ) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 2 τ
    let m : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := ![3, 1]
    let vals : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := ![3, 4]
    vc.verifySubvector srs (vc.commit srs m) Finset.univ m
        (vc.openSubvector srs m Finset.univ) = true ∧
      vc.verifySubvector srs (vc.commit srs m) {0} vals (vc.openSubvector srs m {0}) = true := by
  intro desc5 ω vc srs m vals
  have hω : Function.Injective ω := by decide
  have hcorr := (kzgSubvectorVC_subvectorCorrect (PMF.pure τ) hω le_rfl).2
  refine ⟨hcorr srs ⟨τ, rfl⟩ m (fun _ => trivial) Finset.univ m (fun _ _ => rfl),
    hcorr srs ⟨τ, rfl⟩ m (fun _ => trivial) {0} vals fun i hi => ?_⟩
  rcases Finset.mem_singleton.mp hi with rfl
  rfl

-- Negative in-regime witness: at `d = 2, q = 2` (`τ = 2`), a false subvector opening `![0, 1]`
-- with proof `0` against commitment `0` is rejected.
example :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 2 (PMF.pure 2) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 2 2
    vc.verifySubvector srs 0 Finset.univ ![0, 1] 0 = false := by
  intro desc5 ω vc srs
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hω : Function.Injective ω := by decide
  have hωI : Function.Injective (fun i : (Finset.univ : Finset (Fin 2)) => ω i.val) :=
    hω.comp Subtype.val_injective
  have hinterp : _root_.Lagrange.interpolate (Finset.univ.image ω) id
      (Function.extend (fun i : (Finset.univ : Finset (Fin 2)) => ω i.val)
        (fun i => (![0, 1] : Fin 2 → ZMod 5) i.val) (fun _ => 0)) = Polynomial.X := by
    have hdeg : (Polynomial.X : Polynomial (ZMod 5)).degree < (Finset.univ.image ω).card := by
      rw [Polynomial.degree_X, Finset.card_image_of_injective _ hω, Finset.card_univ,
        Fintype.card_fin]
      exact_mod_cast (by decide : 1 < 2)
    have heq := (_root_.Lagrange.eq_interpolate (f := (Polynomial.X : Polynomial (ZMod 5)))
      (s := Finset.univ.image ω) (v := id) Function.injective_id.injOn hdeg).symm
    refine (_root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun z hz => ?_).trans heq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hext := hωI.extend_apply
      (fun j : (Finset.univ : Finset (Fin 2)) => (![0, 1] : Fin 2 → ZMod 5) j.val)
      (fun _ => 0) ⟨i, hi⟩
    rw [hext, Polynomial.eval_X]
    rcases i with ⟨_ | _ | _, hlt⟩
    · rfl
    · rfl
    · omega
  rw [Bool.eq_false_iff]
  intro hv
  dsimp only [vc, kzgSubvectorVC] at hv
  rw [kzgVerifyMulti_eq_true_iff, hinterp,
    kzgCommit_setup (P := Pairing.primePairing) (desc := desc5) (d := 2)
      (by simp : (Polynomial.X : Polynomial (ZMod 5)).natDegree ≤ 2)] at hv
  have hpair := hv.2
  rw [Polynomial.eval_X, zero_sub, map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply,
    ← one_smul (ZMod (Pairing.primePairing.G₀.order desc5))
      (Pairing.primePairing.G₁.generator desc5),
    Pairing.primePairing.pair_smul_generator_smul_generator, mul_one, neg_eq_zero] at hpair
  have hgt : Pairing.primePairing.GT.generator desc5 = (1 : ZMod 5) := rfl
  rw [hgt, smul_eq_mul, mul_one] at hpair
  exact h2ne hpair

-- Negative boundary witness: the forged `q = d + 1` subvector equivocation
-- `⟨0, univ, univ, ![0, 0], ![0, 1], 0, g₀⟩` is rejected for every `τ` and wins with probability
-- `0`.
example (τDist : PMF (ZMod 5)) (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 1 τDist ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 1 τ
    let eqv : SubvectorEquivocation 2 (ZMod (Pairing.primePairing.G₀.order desc5))
        (Pairing.primePairing.G₀.Carrier desc5) (Pairing.primePairing.G₀.Carrier desc5) :=
      ⟨0, Finset.univ, Finset.univ, ![0, 0], ![0, 1], 0, Pairing.primePairing.G₀.generator desc5⟩
    vc.verifySubvector srs 0 Finset.univ ![0, 1] (Pairing.primePairing.G₀.generator desc5) = false ∧
      Game.succProbability (vc.subvectorBindingGame (fun _ => pure eqv)) = 0 := by
  intro desc5 ω vc srs eqv
  have hcard : ¬ (Finset.univ.image ω).card ≤ 1 := by
    have hω : Function.Injective ω := by decide
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ, Fintype.card_fin]
    omega
  have hrej (τ' : ZMod 5) :
      vc.verifySubvector (KZGSRS.setup Pairing.primePairing desc5 1 τ') 0 Finset.univ ![0, 1]
        (Pairing.primePairing.G₀.generator desc5) = false := by
    rw [Bool.eq_false_iff]
    intro hv
    dsimp only [vc, kzgSubvectorVC] at hv
    exact hcard ((kzgVerifyMulti_eq_true_iff ..).mp hv).1
  refine ⟨hrej τ, ?_⟩
  have hgame : vc.subvectorBindingGame (fun _ => pure eqv) = PMF.pure false := by
    have hfalse (τ' : ZMod 5) :
        vc.isSubvectorEquivocation (KZGSRS.setup Pairing.primePairing desc5 1 τ') eqv = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [vc.isSubvectorEquivocation_eq_true_iff] at h
      exact Bool.false_ne_true ((hrej τ').symm.trans h.2.2)
    simp only [SubvectorCommitment.subvectorBindingGame, Game.witnessSearch, Game.withSetup,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [show vc.setup = τDist.map (KZGSRS.setup Pairing.primePairing desc5 1) from rfl,
      PMF.bind_map]
    simp only [Function.comp_def, hfalse, PMF.bind_const]
  simp [hgame, Game.succProbability]

-- Negative boundary witness: at `|S| = d + 2` (`d = 1, q = 3` over `ZMod 5`), `m = ![0, 1, 4]`
-- (interpolating `X ^ 2`) commits to `0`, yet `verifySubvector` rejects `(C = 0, π = 0)`.
example (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 3 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 1 (PMF.pure τ) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 1 τ
    let m : Fin 3 → ZMod (Pairing.primePairing.G₀.order desc5) := ![0, 1, 4]
    vc.commit srs m = 0 ∧ vc.verifySubvector srs 0 Finset.univ m 0 = false := by
  intro desc5 ω vc srs m
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hω : Function.Injective ω := by decide
  have hinterp : _root_.Lagrange.interpolate Finset.univ ω m = Polynomial.X ^ 2 := by
    have hdeg : (Polynomial.X ^ 2 : Polynomial (ZMod 5)).degree <
        (Finset.univ : Finset (Fin 3)).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by decide : 2 < 3)
    have heq := (_root_.Lagrange.eq_interpolate (f := (Polynomial.X ^ 2 : Polynomial (ZMod 5)))
      (s := Finset.univ) (v := ω) hω.injOn hdeg).symm
    refine (_root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ => ?_).trans heq
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rfl
    · rfl
    · change (4 : ZMod 5) = (2 : ZMod 5) ^ 2
      norm_num
    · omega
  have hcomm : vc.commit srs m = 0 := by
    dsimp only [vc, kzgSubvectorVC]
    rw [hinterp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 2 := by omega
    simp [Polynomial.coeff_X_pow, hi]
  refine ⟨hcomm, Bool.eq_false_iff.mpr fun hv => ?_⟩
  dsimp only [vc, kzgSubvectorVC] at hv
  have hcard : (Finset.univ.image ω).card = 3 := by
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ, Fintype.card_fin]
  have hle := ((kzgVerifyMulti_eq_true_iff ..).mp hv).1
  omega

-- Regression witness: the two-slot scheme satisfies `CorrectOn`, `SubvectorCorrectOn`, and
-- `PerfectPositionBinding`, yet fails `PerfectSubvectorBinding` and loses `subvectorBindingGame`
-- with probability `1` on overlapping subsets `I₁ = {0}` and `I₂ = {0, 1}`.
example :
    let eqv : SubvectorEquivocation 2 Bool ((Fin 2 → Bool) × (Fin 2 → Bool)) Unit :=
      ⟨(fun _ => false, fun _ => true), {0}, {0, 1}, fun _ => false, fun _ => true, (), ()⟩
    twoSlotSubVC.toVectorCommitment.CorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      twoSlotSubVC.SubvectorCorrectOn (fun _ => True) (fun _ _ _ => True) ∧
      twoSlotSubVC.toVectorCommitment.PerfectPositionBinding ∧
      ¬ twoSlotSubVC.PerfectSubvectorBinding ∧
      Game.succProbability (twoSlotSubVC.subvectorBindingGame (fun _ => pure eqv)) = 1 := by
  intro eqv
  have heqv : twoSlotSubVC.IsSubvectorEquivocation () eqv := by
    refine ⟨⟨0, by decide, by decide⟩, by decide, by decide⟩
  have hgame : twoSlotSubVC.subvectorBindingGame (fun _ => pure eqv) = PMF.pure true :=
    Game.witnessSearch_eq_pure_true (fun _ => eqv)
      (fun pp _ => (twoSlotSubVC.isSubvectorEquivocation_eq_true_iff pp eqv).mpr heqv)
      (fun _ _ => ProbComp.eval_pure _)
  refine ⟨fun _ _ _ _ _ => decide_eq_true rfl,
    ⟨fun _ _ C I vals₁ vals₂ _ hvals =>
      decide_eq_decide.mpr (forall₂_congr fun i hi => by rw [hvals i hi]),
     fun _ _ m _ I vals hvals => decide_eq_true fun i hi => by
      simp [twoSlotSubVC, hvals i hi]⟩,
    fun _ _ e ⟨hne, hv₁, hv₂⟩ => by
      simp only [twoSlotSubVC, decide_eq_true_eq] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂),
    fun hbind => hbind () ((PMF.mem_support_pure_iff ..).mpr rfl) eqv heqv,
    by simp [hgame, Game.succProbability]⟩

-- Regression witness: a non-local verifier `verifySubvector _ C _ vals _ = decide (C = vals)`
-- fails `SubvectorCorrectOn` even though `verifySubvector` accepts when handed the full vector `m`.
example :
    ¬ nonLocalSubVC.SubvectorCorrectOn (fun _ => True) (fun _ _ _ => True) := by
  intro hcorr
  have hacc := hcorr.2 () trivial ![false, true] (fun _ => trivial) {0} ![false, false] (by decide)
  have hrej : nonLocalSubVC.verifySubvector () (nonLocalSubVC.commit () ![false, true])
      {0} ![false, false] (nonLocalSubVC.openSubvector () ![false, true] {0}) = false := by
    decide
  exact Bool.false_ne_true (hrej.symm.trans hacc)

-- Regression witness: `merkleVC` accepts honest fixed-digest openings and rejects out-of-domain
-- oversized siblings `[List.replicate (ℓ + 1) false]` and out-of-domain leaves.
example (H : List Bool → List Bool → List Bool) (leafValid : List Bool → Bool) (ℓ : ℕ)
    (k C msg badMsg : List Bool) (path : List (List Bool)) (hbad : leafValid badMsg = false) :
    let Hfixed : List Bool → List Bool → List Bool := fun _ x => [x.headD false]
    let vcHonest := merkleVC (PMF.pure []) Hfixed (fun x => x.length == 1) 1 2
    let m : Fin 2 → List Bool := ![[false], [true]]
    vcHonest.verify [] (vcHonest.commit [] m) 0 (m 0) (vcHonest.openAt [] m 0) = true ∧
      (merkleVC (PMF.pure []) H leafValid ℓ 2).verify k C 0 msg
        [List.replicate (ℓ + 1) false] = false ∧
      (merkleVC (PMF.pure []) H leafValid ℓ 2).verify k C 0 badMsg path = false := by
  intro Hfixed vcHonest m
  refine ⟨merkleVC_correct (PMF.pure []) Hfixed (fun x => x.length == 1) 1 2 [] (fun _ => rfl)
      m (fun i => by fin_cases i <;> rfl) 0,
    Bool.eq_false_iff.mpr fun hv => ?_,
    by simp [merkleVC, hbad]⟩
  simp only [merkleVC, Bool.and_eq_true, beq_iff_eq, merkleVerify_eq_true_iff] at hv
  have hlen := hv.2.2.2.1 (List.replicate (ℓ + 1) false) List.mem_cons_self
  rw [List.length_replicate, hv.1.2] at hlen
  omega

end CslibFrontierTests.Crypto.AccumulatorConcrete

end
