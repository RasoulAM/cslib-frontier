/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Benaloh.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Security and Nonvacuity Tests for Benaloh Encryption

Tests for `CslibFrontier.Crypto.Computational.Benaloh.KeyGen` and
`CslibFrontier.Crypto.Computational.Benaloh.Security`:

* Concrete `PrimeResiduosityDesc` witness `desc21` (`p = 7`, `q = 3`, `r = 3`, exercising the
  `q = 3` boundary), with `decide` checks on residuosity, key/ciphertext validation, message
  admissibility, bounded decryption, and ciphertext multiplication.
* Positive and negative discriminating tests for `isValidBenalohPK`, `isValidBenalohSK`,
  `isValidBenalohCiphertext`, `validMessages`, `encryptMsg`, `decryptNat`, `decrypt`, and
  `mulCiphertexts` (covering modular-shifted and trailing-`false`-padded ciphertexts, non-units,
  fallback base `y = 1`, `r`-th residue bases, malformed keys, and out-of-range messages).
* Client instantiations of `isPPTOn_keyGen`, `isValidBenalohPK_of_isNonRthResidue`,
  `isValidBenalohCiphertext_of_mem_support_encryptMsg`, `closeTo_decrypt_encryptMsg_keyGen`, and
  `decrypt_mulCiphertexts`.
* Nonvacuity theorem `not_higherResiduosityHard_const`: `HigherResiduosityHard` fails for every
  fixed `PrimeResiduosityDesc` via `HigherResiduosityHard.modulusFactoringHard`.
-/

namespace CslibFrontierTests.Crypto.BenalohSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Benaloh
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete PrimeResiduosityDesc witness (`q = 3` boundary) and `decide` checks -/

/-- Minimal valid Benaloh descriptor `N = 7 * 3 = 21`, `r = 3`, exercising the `q = 3`
boundary of `2 < q`. -/
private def desc21 : PrimeResiduosityDesc where
  p := 7
  q := 3
  r := 3
  prime_p := by norm_num
  prime_q := by norm_num
  p_ne_q := by decide
  two_lt_q := by decide
  prime_r := by norm_num
  r_dvd_p_sub_one := ⟨2, by decide⟩
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide

example : isNonRthResidue 21 4 2 = true := by decide
example : isNonRthResidue 21 4 8 = false := by decide
example : isNonRthResidue 35 8 2 = true := by decide

example : validMessages 0 (publicKey 21 3 2) 1 2 = true := by decide
example : validMessages 0 (publicKey 21 3 2) 2 3 = false := by decide

example :
    decrypt (secretKey 21 3 4 2)
      (encNat (powMod 21 2 2 * powMod 21 5 3 % 21)) = some 2 := by
  decide

example :
    decrypt (secretKey 35 3 8 2)
      (mulCiphertexts (publicKey 35 3 2)
        (encNat (powMod 35 2 1 * powMod 35 4 3 % 35))
        (encNat (powMod 35 2 2 * powMod 35 11 3 % 35))) = some 0 := by
  decide

/-! ### Client instantiations of PPT, correctness, and homomorphism -/

/-- Constant `PrimeResiduosityDesc` generator always returning `d`. -/
private noncomputable def constGen (d : PrimeResiduosityDesc) :
    ℕ → ProbComp PrimeResiduosityDesc :=
  fun _ => pure d

private theorem isPPTOn_constGen (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary PrimeResiduosityDesc.encPrimeResiduosityDesc (constGen d) :=
  (ComputableInPolyTime.const (encIn := encUnary)
    (encOut := PrimeResiduosityDesc.encPrimeResiduosityDesc) d).isPPTOn

example (d : PrimeResiduosityDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen (constGen d)) :=
  isPPTOn_keyGen (isPPTOn_constGen d)

example (n m : ℕ) (hm : m < 3) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen (constGen desc21) n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (some m)) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) :=
  closeTo_decrypt_encryptMsg_keyGen (constGen desc21) n m fun d hd => by
    simp only [constGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ hm

example :
    decrypt (secretKey 21 3 4 2)
      (mulCiphertexts (publicKey 21 3 2) (encNat 2) (encNat 4)) = some 0 :=
  decrypt_mulCiphertexts desc21 (y := 2) (ct₁ := encNat 2) (ct₂ := encNat 4) (m₁ := 1) (m₂ := 2)
    (by decide) (by decide)

/-! ### Discriminating validation and fail-closed rejection witnesses -/

/-- Independent positive and negative guard witnesses for `isValidBenalohPK`, `isValidBenalohSK`,
and `isValidBenalohCiphertext` (each conjunct isolated by a witness failing only that guard). -/
theorem validation_guards_independent_witnesses :
    isValidBenalohPK (publicKey 21 3 2) = true ∧
    isValidBenalohPK (publicKey 35 3 2) = true ∧
    isValidBenalohPK (publicKey 21 3 2 ++ [false]) = false ∧
    isValidBenalohPK [] = false ∧
    isValidBenalohPK [true] = false ∧
    isValidBenalohPK [false] = false ∧
    isValidBenalohPK (publicKey 21 1 2) = false ∧
    isValidBenalohPK (publicKey 21 4 2) = false ∧
    isValidBenalohPK (publicKey 5 5 2) = false ∧
    isValidBenalohPK (publicKey 21 3 1) = false ∧
    isValidBenalohPK (publicKey 21 3 20) = false ∧
    isValidBenalohPK (publicKey 21 3 3) = false ∧
    isValidBenalohSK (secretKey 21 3 4 2) = true ∧
    isValidBenalohSK (secretKey 35 3 8 2) = true ∧
    isValidBenalohSK (secretKey 21 3 4 2 ++ [false]) = false ∧
    isValidBenalohSK [] = false ∧
    isValidBenalohSK [true] = false ∧
    isValidBenalohSK [false] = false ∧
    isValidBenalohSK (secretKey 21 6 4 2) = false ∧
    isValidBenalohSK (secretKey 21 21 4 2) = false ∧
    isValidBenalohSK (secretKey 21 3 5 4) = false ∧
    isValidBenalohSK (secretKey 21 3 4 1) = false ∧
    isValidBenalohSK (secretKey 21 3 4 8) = false ∧
    isValidBenalohSK (secretKey 21 3 4 20) = false ∧
    isValidBenalohSK (secretKey 21 3 4 3) = false ∧
    isValidBenalohSK (secretKey 35 3 2 2) = false ∧
    isValidBenalohSK (secretKey 21 1 4 2) = false ∧
    isValidBenalohCiphertext (encNat 2) 35 = true ∧
    isValidBenalohCiphertext (encNat 1) 35 = true ∧
    isValidBenalohCiphertext (encNat 2 ++ [false]) 35 = false ∧
    isValidBenalohCiphertext (encNat (2 + 35)) 35 = false ∧
    isValidBenalohCiphertext [] 35 = false ∧
    isValidBenalohCiphertext (encNat 5) 35 = false ∧
    isValidBenalohCiphertext (encNat 7) 35 = false := by
  decide +kernel

/-- Concrete fail-closed rejection witnesses for `decrypt`, `decryptNat`, `validMessages`, and
`mulCiphertexts` at `N = 35` and `N = 21`: canonical acceptance alongside rejection of modular
shifts, trailing-`false` padding, non-units, fallback `y = 1`, `r`-th residue `y = 8`, malformed
keys, and ciphertext laundering through `mulCiphertexts`. -/
theorem concrete_fail_closed_witnesses :
    decrypt (secretKey 35 3 8 2) (encNat 2) = some 1 ∧
    decrypt (secretKey 35 3 8 2) (encNat (2 + 35)) = none ∧
    decrypt (secretKey 35 3 8 2) (encNat 2 ++ [false]) = none ∧
    decrypt (secretKey 35 3 8 2) [] = none ∧
    decrypt (secretKey 35 3 8 2) (encNat 5) = none ∧
    decrypt (secretKey 35 3 8 1) (encNat 2) = none ∧
    decrypt (secretKey 35 3 8 8) (encNat 2) = none ∧
    decrypt (secretKey 35 3 8 2 ++ [false]) (encNat 2) = none ∧
    decrypt [] (encNat 2) = none ∧
    decrypt [true] (encNat 2) = none ∧
    decrypt [false] (encNat 2) = none ∧
    decryptNat 35 3 8 2 37 = none ∧
    decryptNat 35 3 8 2 5 = none ∧
    decryptNat 35 3 8 1 2 = none ∧
    decryptNat 35 3 8 8 2 = none ∧
    decryptNat 35 3 2 2 2 = none ∧
    decryptNat 21 3 5 4 2 = none ∧
    decryptNat 21 6 4 2 2 = none ∧
    decryptNat 21 21 4 2 2 = none ∧
    validMessages 0 (publicKey 35 3 1) 0 1 = false ∧
    validMessages 0 (publicKey 35 3 34) 0 1 = false ∧
    validMessages 0 (publicKey 21 3 2 ++ [false]) 0 1 = false ∧
    validMessages 0 [] 0 1 = false ∧
    mulCiphertexts (publicKey 35 3 2) (encNat 2) (encNat (2 + 35)) = [] ∧
    mulCiphertexts (publicKey 35 3 2) (encNat 2) (encNat 2 ++ [false]) = [] ∧
    mulCiphertexts (publicKey 35 3 2) (encNat 2) [] = [] ∧
    mulCiphertexts (publicKey 35 3 2) (encNat 5) (encNat 2) = [] ∧
    mulCiphertexts (publicKey 35 3 1) (encNat 2) (encNat 4) = [] ∧
    mulCiphertexts (publicKey 35 3 2 ++ [false]) (encNat 2) (encNat 4) = [] ∧
    mulCiphertexts [] (encNat 2) (encNat 4) = [] := by
  decide +kernel

/-- Universal rejection of modular-shifted (`c + k * N`, `k ≥ 1`), trailing-`false`-padded
(`ct ++ [false]`), and empty (`[]`) ciphertexts under `decrypt`. -/
theorem decrypt_rejects_malleated_and_nil (sk ct : List Bool) (k : ℕ) (hk : 1 ≤ k) :
    decrypt sk (encNat (ofBits ct + k * skModulus sk)) = none ∧
    decrypt sk (ct ++ [false]) = none ∧
    decrypt sk [] = none := by
  refine ⟨?_, ?_, ?_⟩
  · refine decrypt_eq_none_of_invalid (Or.inr ?_)
    have hge : skModulus sk ≤ ofBits ct + k * skModulus sk :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)
    simp only [isValidBenalohCiphertext, ofBits_encNat, decide_eq_false (Nat.not_lt_of_ge hge),
      Bool.and_false, Bool.false_and]
  · refine decrypt_eq_none_of_invalid (Or.inr ?_)
    have hlen : (encNat (ofBits (ct ++ [false]))).length < (ct ++ [false]).length := by
      have hpad : ofBits (ct ++ [false]) = ofBits ct := by
        simp only [ofBits, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.bit_false,
          Nat.mul_zero]
      rw [hpad, List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_le (length_encNat_ofBits_le ct)
    have hne : encNat (ofBits (ct ++ [false])) ≠ ct ++ [false] :=
      fun heq => Nat.ne_of_lt hlen (congrArg List.length heq)
    simp only [isValidBenalohCiphertext, beq_eq_false_iff_ne.mpr hne, Bool.false_and]
  · by_cases hsk : isValidBenalohSK sk = false
    · exact decrypt_eq_none_of_invalid (Or.inl hsk)
    · refine decrypt_eq_none_of_invalid (Or.inr ?_)
      have hsk' : isValidBenalohSK sk = true := Bool.eq_true_of_not_eq_false hsk
      simp only [isValidBenalohSK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsk'
      have hN1 : 1 < skModulus sk := by
        have hnr := hsk'.1.2
        simp only [isNonRthResidue, Bool.and_eq_true, decide_eq_true_eq] at hnr
        omega
      have hgcd : Nat.gcd (ofBits []) (skModulus sk) ≠ 1 := by
        rw [show ofBits [] = 0 from rfl, Nat.gcd_zero_left]
        omega
      simp only [isValidBenalohCiphertext, beq_eq_false_iff_ne.mpr hgcd, Bool.and_false]

/-- Universal fail-closed rejection of the fallback base `y = 1` across `validMessages`,
`encryptMsg`, `decrypt`, and `mulCiphertexts`, plus out-of-range message rejection in `encryptMsg`
and canonical ciphertext support on valid keys. -/
theorem fallback_base_and_range_fail_closed (d : PrimeResiduosityDesc) (n m₀ m₁ : ℕ)
    (ct ct₁ ct₂ : List Bool) :
    let pk₁ := publicKey d.modulus d.r 1
    let sk₁ := secretKey d.modulus d.r d.decExp 1
    validMessages n pk₁ m₀ m₁ = false ∧
    encryptMsg n pk₁ m₀ = pure [] ∧
    decrypt sk₁ ct = none ∧
    mulCiphertexts pk₁ ct₁ ct₂ = [] ∧
    (∀ y, isNonRthResidue d.modulus d.decExp y = true →
      encryptMsg n (publicKey d.modulus d.r y) (d.r + m₀) = pure [] ∧
      ∀ c ∈ (ProbComp.eval (encryptMsg n (publicKey d.modulus d.r y) 0)).support,
        isValidBenalohCiphertext c d.modulus = true) := by
  intro pk₁ sk₁
  have hpk1 : isValidBenalohPK pk₁ = false := by
    simp only [isValidBenalohPK, pk₁, pkModulus_publicKey, pkBlockSize_publicKey, pkBase_publicKey,
      show ¬ (1 < (1 : ℕ)) by decide, decide_false, Bool.and_false, Bool.false_and]
  have hsk1 : isValidBenalohSK sk₁ = false := by
    have hpow : powMod d.modulus 1 d.decExp = 1 := by
      rw [powMod_of_ne_zero d.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt d.one_lt_modulus]
    have hnr : isNonRthResidue d.modulus d.decExp 1 = false := by
      simp only [isNonRthResidue, hpow, bne_self_eq_false, Bool.and_false]
    simp only [isValidBenalohSK, sk₁, skModulus_secretKey, skBlockSize_secretKey,
      skDecExp_secretKey, skBase_secretKey, hnr, Bool.and_false, Bool.false_and]
  refine ⟨by simp only [validMessages, hpk1, Bool.false_and],
    encryptMsg_eq_pure_nil_of_invalid n (Or.inl hpk1),
    decrypt_eq_none_of_invalid (Or.inl hsk1),
    mulCiphertexts_eq_nil_of_invalid (Or.inl hpk1),
    fun y hy => ⟨encryptMsg_eq_pure_nil_of_invalid n (Or.inr (by
          rw [pkBlockSize_publicKey]
          exact Nat.le_add_right d.r m₀)),
      fun c hc => by
        have h := isValidBenalohCiphertext_of_mem_support_encryptMsg
          (isValidBenalohPK_of_isNonRthResidue d hy)
          (by
            rw [pkBlockSize_publicKey]
            exact d.prime_r.pos) hc
        rwa [pkModulus_publicKey] at h⟩⟩

/-! ### Nonvacuity of HigherResiduosityHard -/

/-- **Nonvacuity of `HigherResiduosityHard`**: no fixed descriptor law
`fun _ => PMF.pure d` can satisfy `HigherResiduosityHard`, because the trivial factoring
algorithm returning `(d.p, d.q)` wins `modulusFactoringGame` with probability `1`. -/
private theorem not_higherResiduosityHard_const (d : PrimeResiduosityDesc) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro h
  have hneg := h.modulusFactoringHard (fun _ _ => pure (d.p, d.q))
    (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
      (encOut := encProd encNat encNat) (d.p, d.q)).isPPTOn
  have hone (n : ℕ) :
      Game.succProbability
        (modulusFactoringGame (fun _ => (PMF.pure d).map PrimeResiduosityDesc.modulus)
          (fun _ _ => pure (d.p, d.q)) n) = 1 := by
    simp only [modulusFactoringGame, PMF.pure_map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_pure, Game.succProbability,
      PMF.pure_apply]
    have hw : 1 < d.p ∧ 1 < d.q ∧ True := ⟨d.prime_p.one_lt, d.prime_q.one_lt, trivial⟩
    simp only [decide_eq_true hw, ↓reduceIte, ENNReal.toNNReal_one]
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

example : ¬ HigherResiduosityHard (fun _ => PMF.pure desc21) :=
  not_higherResiduosityHard_const desc21

end CslibFrontierTests.Crypto.BenalohSecurity
