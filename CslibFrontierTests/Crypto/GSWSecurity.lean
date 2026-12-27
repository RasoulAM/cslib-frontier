/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.GSW.CircuitEvaluation
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Security
import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import Mathlib.Logic.Equiv.Bool

/-!
# GSW Statistical Hiding and IND-CPA Security Tests

Consolidated regressions for GSW statistical hiding (non-universality counterexample,
composite moduli, repeated rows, adaptive state, empty boundaries) and the IND-CPA
security reduction (factor-two separation, inadmissible-pair boundary, PPT adaptive adversary).
-/

section

namespace CslibFrontierTests.GSWHiding

open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Homomorphic.GSW
open Cslib.BitString.SubsetSum
open scoped BigOperators Matrix

-- The row collision law works modulo 4, which is not a field.
example :
    (∑ A : Matrix (Fin 1) (Fin 1) (ZMod 4),
      if (fun _ : Fin 1 => (0 : ZMod 4)) ᵥ* A = (fun _ : Fin 1 => (1 : ZMod 4)) ᵥ* A then
        ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 4))) A).toReal else 0) = 1 / 4 := by
  simpa using vecMul_collision_probability (q := 4) (d := 1)
    (fun _ : Fin 1 => false) (fun _ => true) (by decide +kernel)

private def firstRows : Matrix (Fin 2) (Fin 1) Bool := fun _ _ => false
private def secondRows : Matrix (Fin 2) (Fin 1) Bool := fun i _ => i == 0

-- Kernel computation uses the actual modular matrix multiplication, independently of hashing.
private theorem whole_collision_iff (A : Matrix (Fin 1) (Fin 1) (ZMod 4)) :
    bitMatrix (ZMod 4) firstRows * A = bitMatrix (ZMod 4) secondRows * A ↔ A = 0 := by
  revert A
  decide +kernel

private theorem card_public : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 4)) = 4 := by
  rw [← Fintype.card_congr (Matrix.of : (Fin 1 → Fin 1 → ZMod 4) ≃ _)]
  simp

private theorem card_output : Fintype.card (Matrix (Fin 2) (Fin 1) (ZMod 4)) = 16 := by
  rw [← Fintype.card_congr (Matrix.of : (Fin 2 → Fin 1 → ZMod 4) ≃ _)]
  simp

private theorem whole_collision_probability :
    (∑ A : Matrix (Fin 1) (Fin 1) (ZMod 4),
      if bitMatrix (ZMod 4) firstRows * A = bitMatrix (ZMod 4) secondRows * A then
        ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 4))) A).toReal else 0) = 1 / 4 := by
  classical
  simp [whole_collision_iff, PMF.uniformOfFintype_apply, card_public]

-- Two output rows do not give a two-universal hash on entire matrices: 1/4 exceeds 1/16.
example : ¬ IsTwoUniversal (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 4)))
    (fun A (R : Matrix (Fin 2) (Fin 1) Bool) => bitMatrix (ZMod 4) R * A) := by
  intro h
  have hbad := h firstRows secondRows (by decide +kernel)
  norm_num [whole_collision_iff, PMF.uniformOfFintype_apply, card_public, card_output] at hbad

private theorem sqrt_sixtyFour : Real.sqrt (64 : ℝ) = 8 := by
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- The joint statement keeps the shared matrix and gives a genuinely subunit concrete bound.
example :
    dist
      ((PMF.uniformOfFintype (Matrix (Fin 8) (Fin 1) (ZMod 4))).bind (fun A =>
        (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 8) Bool)).map
          (fun R => (A, bitMatrix (ZMod 4) R * A))))
      ((PMF.uniformOfFintype (Matrix (Fin 8) (Fin 1) (ZMod 4))).bind (fun A =>
        (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 1) (ZMod 4))).map (A, ·))) ≤ 1 / 8 := by
  have h := dist_mul_le (q := 4) (m := 8) (d := 1) (Rows := Fin 2)
  norm_num [bitMatrix, Real.sqrt_div, sqrt_sixtyFour] at h ⊢
  exact h

-- Repeated rows occur in the actual uniform law; they are not excluded by a rank condition.
private def repeatedRows : Matrix (Fin 2) (Fin 2) Bool := fun _ j => j == 0

example : repeatedRows ∈ (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 2) Bool)).support := by
  rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  simp

example : ∀ A : Matrix (Fin 2) (Fin 1) (ZMod 4),
    (bitMatrix (ZMod 4) repeatedRows * A) 0 = (bitMatrix (ZMod 4) repeatedRows * A) 1 := by
  decide +kernel

-- No rows means exact equality, even with an empty source and a nontrivial modulus.
example :
    dist
      ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (ZMod 4))).bind (fun A =>
        (PMF.uniformOfFintype (Matrix (Fin 0) (Fin 0) Bool)).map
          (fun R => (A, bitMatrix (ZMod 4) R * A))))
      ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (ZMod 4))).bind (fun A =>
        (PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (ZMod 4))).map (A, ·))) = 0 := by
  apply le_antisymm _ dist_nonneg
  simpa [bitMatrix] using dist_mul_le (q := 4) (m := 0) (d := 1) (Rows := Fin 0)

private abbrev Public := Matrix (Fin 8) (Fin 1) (ZMod (2 ^ 2))
private abbrev Saved := Public × Bool

private def publicBit (A : Public) : Bool := (A 0 0).val % 2 == 1

-- Messages depend on the public matrix and a fresh random bit; the state retains both.
private noncomputable def choose (A : Public) : PMF ((Bool × Bool) × Saved) := do
  let nonce ← PMF.uniformOfFintype Bool
  let message := publicBit A ^^ nonce
  return ((message, !message), (A, nonce))

private noncomputable def guess (saved : Saved) (C : Ciphertext 0 2) : PMF Bool :=
  pure (C (0, 1) (0, 1) ^^ saved.2 ^^ publicBit saved.1)

example (A : Public) (nonce : Bool) :
    ((publicBit A ^^ nonce, !(publicBit A ^^ nonce)), (A, nonce)) ∈ (choose A).support := by
  simp only [choose, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff]
  refine ⟨nonce, ?_, ?_⟩
  · rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp
  · simp

example : publicBit (0 : Public) = false ∧ publicBit (fun _ _ => 1) = true := by
  decide +kernel

-- Instantiates both actual stages, including random saved state, at n=0,m=8,w=2.
example : |(uniformPublicGame choose guess false true).toReal -
    (uniformPublicGame choose guess true true).toReal| ≤ 1 / 4 := by
  have h := uniformPublicGame_advantage_le choose guess
  norm_num [Real.sqrt_div, sqrt_sixtyFour] at h
  exact h

-- The `ℝ≥0` `Game.advantage` hiding bound yields `1 / 4` directly on `choose`/`guess`.
example :
    Cslib.Crypto.Game.advantage
      (uniformPublicGame choose guess false) (uniformPublicGame choose guess true) ≤
        (1 / 4 : NNReal) := by
  have h := advantage_uniformPublicGame_le (n := 0) (m := 8) (w := 2) choose guess
  have hsqrt : NNReal.sqrt ((2 : NNReal) ^ ((0 + 1) * 2) / 2 ^ 8) = 1 / 8 := by
    rw [show ((2 : NNReal) ^ ((0 + 1) * 2) / 2 ^ 8) = (1 / 8) ^ 2 by norm_num, NNReal.sqrt_sq]
  have h' : Cslib.Crypto.Game.advantage
      (uniformPublicGame choose guess false) (uniformPublicGame choose guess true) ≤
        (((0 + 1) * 2 : ℕ) : NNReal) * (1 / 8) := by
    simpa only [hidingError, hsqrt] using h
  exact h'.trans (by norm_num)

private abbrev SmallPublic := Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1))
private abbrev SmallCoins := Matrix (Fin 1 × Fin 1) (Fin 1) Bool

private def smallPublicEquiv : Bool ≃ SmallPublic where
  toFun bit _ _ := if bit then 1 else 0
  invFun A := A 0 0 == 1
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by
    intro A
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    have h : ∀ x : ZMod 2, (if x == 1 then 1 else 0) = x := by decide +kernel
    exact h (A 0 0)

private def smallCoinsEquiv : Bool ≃ SmallCoins where
  toFun bit _ _ := bit
  invFun R := R (0, 0) 0
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by
    intro R
    ext i j
    have hi : i = (0, 0) := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    rfl

private noncomputable def smallChoose (A : SmallPublic) :
    PMF ((Bool × Bool) × (SmallPublic × Bool)) := do
  let nonce ← PMF.uniformOfFintype Bool
  let message := (A 0 0 == 1) ^^ nonce
  return ((message, !message), (A, nonce))

private noncomputable def smallGuess (saved : SmallPublic × Bool)
    (C : Ciphertext 0 1) : PMF Bool :=
  pure (C (0, 0) (0, 0) ^^ saved.2 ^^ (saved.1 0 0 == 1))

private theorem small_response (A : SmallPublic) (nonce bit : Bool) (R : SmallCoins) :
    (encryptWithCoins A (if bit then !((A 0 0 == 1) ^^ nonce) else (A 0 0 == 1) ^^ nonce) R
        (0, 0) (0, 0) ^^ nonce ^^ (A 0 0 == 1)) =
      (bit ^^ (R (0, 0) 0 && (A 0 0 == 1))) := by
  revert A nonce bit R
  decide +kernel

private theorem small_game (bit : Bool) :
    uniformPublicGame smallChoose smallGuess bit = (do
      let a ← PMF.uniformOfFintype Bool
      let r ← PMF.uniformOfFintype Bool
      pure (bit ^^ (r && a))) := by
  have hpublic := (PMF.uniformOfFintype_map_equiv smallPublicEquiv).symm
  have hcoins := (PMF.uniformOfFintype_map_equiv smallCoinsEquiv).symm
  simp only [uniformPublicGame, smallChoose, smallGuess, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, small_response]
  simp only [hpublic, hcoins, PMF.bind_map, Function.comp_def]
  simp only [PMF.bind_const]
  congr 1 with a : 1
  congr 1 with r : 1
  cases a <;> cases r <;> rfl

-- Exact acceptance probabilities check that retaining the correlated nonce matters.
example : (uniformPublicGame smallChoose smallGuess false true).toReal = 1 / 4 ∧
    (uniformPublicGame smallChoose smallGuess true true).toReal = 3 / 4 := by
  simp only [small_game, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply_toReal]
  norm_num [PMF.uniformOfFintype_apply, Fintype.sum_bool]

-- Infinite state is allowed, and width zero has exactly the same law as the common ideal.
example {State : Type} (choose : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 0)) →
    PMF ((Bool × Bool) × State)) (guess : State → Ciphertext 1 0 → PMF Bool) (bit : Bool) :
    uniformPublicGame choose guess bit = idealGame choose guess := by
  apply dist_le_zero.mp
  simpa using dist_uniformPublicGame_ideal_le choose guess bit

private noncomputable def emptyChoose
    (_ : Matrix (Fin 0) (Fin 1) (ZMod (2 ^ 1))) : PMF ((Bool × Bool) × Unit) :=
  pure ((false, true), ())

private noncomputable def emptyGuess (_ : Unit) (C : Ciphertext 0 1) : PMF Bool :=
  pure (C (0, 0) (0, 0))

private theorem empty_ciphertext_bit (μ : Bool)
    (A : Matrix (Fin 0) (Fin 1) (ZMod (2 ^ 1)))
    (R : Matrix (Fin 1 × Fin 1) (Fin 0) Bool) :
    encryptWithCoins A μ R (0, 0) (0, 0) = μ := by
  revert μ A R
  decide +kernel

-- Empty source coins need not hide the message. The theorem keeps its explicit entropy loss.
example (bit : Bool) : uniformPublicGame emptyChoose emptyGuess bit = PMF.pure bit := by
  cases bit <;> simp [uniformPublicGame, emptyChoose, emptyGuess, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, empty_ciphertext_bit, PMF.bind_const]

end CslibFrontierTests.GSWHiding

end

section

namespace CslibFrontierTests.GSWSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM
open scoped NNReal Encryption

private def revealingEncrypt (_ : ℕ) (_ : List Bool) (message : Bool) : ProbComp (List Bool) :=
  pure [message]

private def savedKeyAdversary : Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := pk }
  guess _ state ciphertext := pure (state.headD false ^^ ciphertext.headD false)

-- Losing the saved word or reversing the hidden-bit orientation changes this exact law.
private theorem saved_key_reduction (security : ℕ) (pk : List Bool) :
    ProbComp.eval (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary security pk) =
      PMF.pure (pk.headD false) := by
  simp [Encryption.keyDistinguisher, Encryption.keyDistinguisherOn, revealingEncrypt,
    savedKeyAdversary, PMF.map, Function.comp_def]

example :
    ProbComp.eval (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary 0 [true]) =
      PMF.pure true := saved_key_reduction 0 [true]

private noncomputable def idealTestKeys : PMF (List Bool) :=
  (PMF.uniformOfFintype Bool).map (fun bit => [bit])

private theorem test_distinguisher_real :
    distinguishingGame (PMF.pure [false])
      (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary 0) = PMF.pure false := by
  simp [distinguishingGame_eq_bind, saved_key_reduction]

private theorem test_distinguisher_ideal :
    distinguishingGame idealTestKeys
      (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary 0) =
        PMF.uniformOfFintype Bool := by
  simp [distinguishingGame_eq_bind, idealTestKeys, PMF.bind_map, saved_key_reduction,
    Function.comp_def]

private theorem test_public_game (bit : Bool) :
    Encryption.publicKeyGame (PMF.pure [false]) revealingEncrypt savedKeyAdversary bit 0 =
      PMF.pure bit := by
  cases bit <;> simp [Encryption.publicKeyGame, Encryption.publicKeyGameOn, revealingEncrypt,
    savedKeyAdversary, ProbComp.eval_pure]

private theorem test_ideal_game (bit : Bool) :
    Encryption.publicKeyGame idealTestKeys revealingEncrypt savedKeyAdversary bit 0 =
      PMF.uniformOfFintype Bool := by
  cases bit
  · simp [Encryption.publicKeyGame, Encryption.publicKeyGameOn, revealingEncrypt,
      savedKeyAdversary, idealTestKeys, ProbComp.eval_pure, PMF.map]
  · simpa [Encryption.publicKeyGame, Encryption.publicKeyGameOn, revealingEncrypt,
      savedKeyAdversary, idealTestKeys, ProbComp.eval_pure, PMF.map, Equiv.boolNot,
      Function.comp_def] using
      PMF.uniformOfFintype_map_equiv Equiv.boolNot

-- The factor two is attained: a chosen-message gap of one corresponds to a key gap of one half,
-- while the replacement world's chosen-message gap is zero.
example :
    Game.advantage
      (Encryption.publicKeyGame (PMF.pure [false]) revealingEncrypt savedKeyAdversary false 0)
      (Encryption.publicKeyGame (PMF.pure [false]) revealingEncrypt savedKeyAdversary true 0) = 1 ∧
    Game.advantage
      (distinguishingGame (PMF.pure [false])
        (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary 0))
      (distinguishingGame idealTestKeys
        (Encryption.keyDistinguisher revealingEncrypt savedKeyAdversary 0)) = 1 / 2 ∧
    Game.advantage
      (Encryption.publicKeyGame idealTestKeys revealingEncrypt savedKeyAdversary false 0)
      (Encryption.publicKeyGame idealTestKeys revealingEncrypt savedKeyAdversary true 0) = 0 := by
  rw [test_public_game, test_public_game, test_distinguisher_real, test_distinguisher_ideal,
    test_ideal_game, test_ideal_game]
  norm_num [Game.advantage, Game.succProbability, NNReal.nnDist_eq, ENNReal.toNNReal_ofNat]

-- On an inadmissible challenge pair both experiments output `false`, so the restricted reduction
-- returns its hidden bit, whatever the key.
example (pk : List Bool) :
    ProbComp.eval (Encryption.keyDistinguisherOn (fun _ _ _ _ => false) revealingEncrypt
      savedKeyAdversary 0 pk) = PMF.uniformOfFintype Bool := by
  simp [Encryption.keyDistinguisherOn, savedKeyAdversary]

-- This real client chooses messages as a function of the public key and retains its full word.
private def adaptiveAdversary : Encryption.Adversary where
  choose _ pk := pure { msg₀ := pk.headD false, msg₁ := !pk.headD false, state := pk }
  guess _ state ciphertext := pure (state.headD false ^^ ciphertext.headD false)

private theorem adaptiveAdversary_isPPT : adaptiveAdversary.IsPPT := by
  constructor <;> simp only [adaptiveAdversary] <;> ppt

-- No separate encryption-efficiency, security-of-encryption, or zero-noise premise is supplied.
example
    (hLWE : DecisionLWE Parameters.dimension Parameters.samples Parameters.width
      (fun k => LWE.noiseLaw (Parameters.width k) (Parameters.noise k))) :
    Negligible (fun k =>
      Game.advantage
        (ProbComp.eval (Encryption.game
          (fun k => LWE.keyGenSerialized (Parameters.dimension k) (Parameters.samples k)
            (Parameters.width k) (Parameters.noise k))
          (fun k => encryptSerialized (Parameters.dimension k) (Parameters.samples k)
            (Parameters.width k))
          adaptiveAdversary false k))
        (ProbComp.eval (Encryption.game
          (fun k => LWE.keyGenSerialized (Parameters.dimension k) (Parameters.samples k)
            (Parameters.width k) (Parameters.noise k))
          (fun k => encryptSerialized (Parameters.dimension k) (Parameters.samples k)
            (Parameters.width k))
          adaptiveAdversary true k))) :=
  Parameters.indCPA hLWE adaptiveAdversary adaptiveAdversary_isPPT

-- Honest `LWE.keyGen` and `LWE.keyGenSerialized` exclude all-zero public keys and always pass
-- `LWE.validPublicWord` whenever `0 < m` and `0 < w`.
example {n m w η : ℕ} (hm : 0 < m) (hw : 0 < w) :
    ((0 : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))), (0 : Fin n → ZMod (2 ^ w))) ∉
        (ProbComp.eval (LWE.keyGen n m w η)).support ∧
      (List.replicate (m * (n + 1) * w) false, List.replicate (n * w) false) ∉
        (ProbComp.eval (LWE.keyGenSerialized n m w η)).support ∧
      ∀ keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support,
        LWE.validPublicWord n m w keys.1 = true ∧ keys.1.length = m * (n + 1) * w := by
  refine ⟨fun h => LWE.fst_ne_zero_of_mem_support_keyGen hm hw h rfl, fun h => ?_,
    fun keys hkeys => ?_⟩
  · have hv := LWE.validPublicWord_of_mem_support_keyGenSerialized hm hw h
    simp [LWE.validPublicWord] at hv
  · have hv := LWE.validPublicWord_of_mem_support_keyGenSerialized hm hw hkeys
    have hlen : keys.1.length = m * (n + 1) * w := by
      simp only [LWE.validPublicWord, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv.1
    exact ⟨hv, hlen⟩

-- `encryptSerialized` rejects empty, all-zero, truncated, and trailing-suffix public keys with
-- `PMF.pure []`, while accepting canonical nonzero public keys with full-length ciphertexts.
example (n m w : ℕ) (μ : Bool) :
    ProbComp.eval (encryptSerialized n m w [] μ) = PMF.pure [] ∧
      ProbComp.eval (encryptSerialized n m w (List.replicate (m * (n + 1) * w) false) μ) =
        PMF.pure [] := by
  have hnil : LWE.validPublicWord n m w [] = false := by
    simp [LWE.validPublicWord]
  have hrep : LWE.validPublicWord n m w (List.replicate (m * (n + 1) * w) false) = false := by
    simp [LWE.validPublicWord]
  simp [eval_encryptSerialized, hnil, hrep]

example :
    let A : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := _root_.Matrix.of fun _ j =>
      if j.val = 0 then 1 else 3
    ProbComp.eval (encryptSerialized 1 1 2 (LWE.serializePublicMatrix A ++ [false]) true) =
        PMF.pure [] ∧
      ProbComp.eval (encryptSerialized 1 1 2 [true, false, true] true) = PMF.pure [] ∧
      ProbComp.eval (encryptSerialized 1 1 2 (LWE.serializePublicMatrix A) true) ≠
        PMF.pure [] := by
  intro A
  have hbad1 : LWE.validPublicWord 1 1 2 (LWE.serializePublicMatrix A ++ [false]) = false := by
    decide +kernel
  have hbad2 : LWE.validPublicWord 1 1 2 [true, false, true] = false := by decide +kernel
  refine ⟨by simp [eval_encryptSerialized, hbad1], by simp [eval_encryptSerialized, hbad2], ?_⟩
  intro heq
  have hne : A ≠ 0 := by decide +kernel
  have hsupp : serializeCiphertext (encryptWithCoins A true (fun _ _ => false)) ∈
      (ProbComp.eval (encryptSerialized 1 1 2 (LWE.serializePublicMatrix A) true)).support := by
    simp only [eval_encryptSerialized_serializePublicMatrix, hne, ↓reduceIte,
      PMF.mem_support_map_iff]
    exact ⟨_, (mem_support_encrypt_iff A true _).mpr ⟨fun _ _ => false, rfl⟩, rfl⟩
  rw [heq, PMF.mem_support_pure_iff] at hsupp
  have hlen := congrArg List.length hsupp
  simp [length_serializeCiphertext] at hlen

-- Boundary non-droppability checks on `0`, `1`, `2`, `[]`:
-- 1. Dropping `0 < m` (`m = 0`) or `0 < w` (`w = 0`) breaks `LWE.clampPublicMatrix_ne_zero`,
--    `LWE.fst_ne_zero_of_mem_support_keyGen`, and
--    `LWE.validPublicWord_of_mem_support_keyGenSerialized`, whereas dropping `m = 0 ∨ w = 0`
--    (`m = 1, w = 1`) breaks `LWE.clampPublicMatrix_eq_self_of_zero`.
example :
    LWE.clampPublicMatrix 1 0 1 0 = 0 ∧
      LWE.clampPublicMatrix 1 1 0 0 = 0 ∧
      LWE.clampPublicMatrix 0 1 1 0 ≠ 0 ∧
      (∃ keys ∈ (ProbComp.eval (LWE.keyGen 1 0 1 1)).support, keys.1 = 0) ∧
      (∃ keys ∈ (ProbComp.eval (LWE.keyGen 1 1 0 1)).support, keys.1 = 0) ∧
      (∃ keys ∈ (ProbComp.eval (LWE.keyGenSerialized 1 0 1 1)).support,
        LWE.validPublicWord 1 0 1 keys.1 = false) ∧
      (∃ keys ∈ (ProbComp.eval (LWE.keyGenSerialized 1 1 0 1)).support,
        LWE.validPublicWord 1 1 0 keys.1 = false) := by
  obtain ⟨k1, hk1⟩ := (ProbComp.eval (LWE.keyGen 1 0 1 1)).support_nonempty
  obtain ⟨k2, hk2⟩ := (ProbComp.eval (LWE.keyGen 1 1 0 1)).support_nonempty
  obtain ⟨s1, hs1⟩ := (ProbComp.eval (LWE.keyGenSerialized 1 0 1 1)).support_nonempty
  obtain ⟨s2, hs2⟩ := (ProbComp.eval (LWE.keyGenSerialized 1 1 0 1)).support_nonempty
  have hk10 : k1.1 = 0 := by ext i; exact i.elim0
  have hk20 : k2.1 = 0 := by
    have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    ext
    exact Subsingleton.elim _ _
  refine ⟨by ext i; exact i.elim0, ?_, LWE.clampPublicMatrix_ne_zero (by decide) (by decide) 0,
    ⟨k1, hk1, hk10⟩, ⟨k2, hk2, hk20⟩, ⟨s1, hs1, ?_⟩, ⟨s2, hs2, ?_⟩⟩
  · have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    ext
    exact Subsingleton.elim _ _
  · rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff] at hs1
    obtain ⟨t1, _, rfl⟩ := hs1
    have ht1 : t1.1 = 0 := by ext i; exact i.elim0
    simp [LWE.serializePublicMatrix, LWE.validPublicWord_toBinary, ht1]
  · rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff] at hs2
    obtain ⟨t2, _, rfl⟩ := hs2
    have ht2 : t2.1 = 0 := by
      have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
      ext
      exact Subsingleton.elim _ _
    simp [LWE.serializePublicMatrix, LWE.validPublicWord_toBinary, ht2]

-- 2. Dropping `0 < n` (`n = 0, m = 1, w = 1, η = 0`) breaks
--    `LWE.exists_keyInputs_of_mem_support_keyGen`, `keyGen_encrypt_correct`,
--    `keyGen_nand_correct`, `keyGenSerialized_encrypt_correct`,
--    `keyGenSerialized_nand_correct`, and `boundedError_encryptSerialized`.
example :
    ∃ keys ∈ (ProbComp.eval (LWE.keyGen 0 1 1 0)).support,
      (¬ ∃ inputs ∈ (ProbComp.eval (LWE.sampleKeyInputs 0 1 1 0)).support,
          keys = (LWE.publicMatrixInt inputs.publicPart inputs.secret inputs.error,
            inputs.secret)) ∧
      ∃ C ∈ (ProbComp.eval (encrypt keys.1 false)).support,
        decrypt keys.2 C ≠ false ∧
        decrypt keys.2 (nand C C) ≠ !(false && false) ∧
        ∃ skPk ∈ (ProbComp.eval (LWE.keyGenSerialized 0 1 1 0)).support,
          ∃ ct ∈ (ProbComp.eval (encryptSerialized 0 1 1 skPk.1 false)).support,
            decryptSerialized 0 1 skPk.2 ct ≠ false ∧
            decryptSerialized 0 1 skPk.2 (nandSerialized 0 1 ct ct) ≠ !(false && false) ∧
            ¬ BoundedError 0 1 skPk.2 (1 * 0) false ct := by
  let fk := (LWE.clampPublicMatrix 0 1 1 0, LWE.fallbackSecret 0 1)
  have hfk : fk ∈ (ProbComp.eval (LWE.keyGen 0 1 1 0)).support := by
    simp only [LWE.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨⟨0, 0, 0⟩, (LWE.mem_support_sampleKeyInputs_iff 0 1 1 0 _).mpr (by decide),
      by decide +kernel⟩
  have hno : ¬ ∃ inputs ∈ (ProbComp.eval (LWE.sampleKeyInputs 0 1 1 0)).support,
      fk = (LWE.publicMatrixInt inputs.publicPart inputs.secret inputs.error, inputs.secret) := by
    rintro ⟨inputs, hinputs, heq⟩
    have herr := (LWE.mem_support_sampleKeyInputs_iff 0 1 1 0 inputs).mp hinputs 0
    have he0 : inputs.error 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero herr)
    have hB0 : inputs.publicPart = 0 := by ext _ j; exact j.elim0
    have hzero : LWE.publicMatrixInt inputs.publicPart inputs.secret inputs.error 0 0 = 0 := by
      simp [LWE.publicMatrixInt, LWE.publicMatrix, hB0, he0]
    have hfst : fk.1 = LWE.publicMatrixInt inputs.publicPart inputs.secret inputs.error :=
      congrArg Prod.fst heq
    have hone : fk.1 0 0 = 1 := by decide +kernel
    rw [hfst, hzero] at hone
    exact absurd hone (by decide)
  let C : Ciphertext 0 1 := encryptWithCoins fk.1 false (fun _ _ => true)
  have hC : C ∈ (ProbComp.eval (encrypt fk.1 false)).support :=
    (mem_support_encrypt_iff fk.1 false C).mpr ⟨fun _ _ => true, rfl⟩
  have hdec : decrypt fk.2 C ≠ false := by decide +kernel
  have hnand : decrypt fk.2 (nand C C) ≠ !(false && false) := by decide +kernel
  let skPk := (LWE.serializePublicMatrix fk.1, LWE.serializeSecret fk.2)
  have hskPk : skPk ∈ (ProbComp.eval (LWE.keyGenSerialized 0 1 1 0)).support := by
    rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff]
    exact ⟨fk, hfk, rfl⟩
  have hfk_ne : fk.1 ≠ 0 :=
    LWE.clampPublicMatrix_ne_zero (m := 1) (w := 1) (by decide) (by decide) 0
  have hct : serializeCiphertext C ∈
      (ProbComp.eval (encryptSerialized 0 1 1 skPk.1 false)).support := by
    simp only [skPk, eval_encryptSerialized_serializePublicMatrix, hfk_ne, ↓reduceIte,
      PMF.mem_support_map_iff]
    exact ⟨C, hC, rfl⟩
  refine ⟨fk, hfk, hno, C, hC, hdec, hnand, skPk, hskPk, serializeCiphertext C, hct, ?_, ?_, ?_⟩
  · simpa only [skPk, decryptSerialized_serialize] using hdec
  · simpa only [skPk, nandSerialized_serialize, decryptSerialized_serialize] using hnand
  · intro hbe
    exact hdec (by
      simpa only [skPk, decryptSerialized_serialize] using
        hbe.decryptSerialized_eq (by decide) (by decide))

-- 3. Dropping `0 < m` (`m = 0, n = 1, w = 2, η = 0`) breaks `keyGenSerialized_encrypt_correct`,
--    `keyGenSerialized_nand_correct`, `boundedError_encryptSerialized`, and
--    `evaluateCircuit_correct` because `encryptSerialized` rejects the 0-bit public key `[]` with
--    ciphertext `[]`; meanwhile `boundedError_encryptSerialized` holds at `w = 0` without `0 < w`.
example :
    ∃ skPk ∈ (ProbComp.eval (LWE.keyGenSerialized 1 0 2 0)).support,
      ∃ ct ∈ (ProbComp.eval (encryptSerialized 1 0 2 skPk.1 true)).support,
        decryptSerialized 1 2 skPk.2 ct ≠ true ∧
        decryptSerialized 1 2 skPk.2 (nandSerialized 1 2 ct ct) ≠ !(true && true) ∧
        ¬ BoundedError 1 2 skPk.2 (0 * 0) true ct ∧
        (evaluateCircuit 1 2 ⟨1, Cslib.Circuits.Circuit.wiring
          Cslib.Circuits.Boolean.signature (fun _ => 0)⟩ [ct]).length ≠ ((1 + 1) * 2) ^ 2 := by
  obtain ⟨skPk, hskPk⟩ := (ProbComp.eval (LWE.keyGenSerialized 1 0 2 0)).support_nonempty
  have hinv : LWE.validPublicWord 1 0 2 skPk.1 = false := by
    cases h : skPk.1 <;> rfl
  have hct : ([] : List Bool) ∈ (ProbComp.eval (encryptSerialized 1 0 2 skPk.1 true)).support := by
    simp [eval_encryptSerialized, hinv]
  have hdec0 : decryptSerialized 1 2 skPk.2 [] = false := by
    rw [decryptSerialized_eq]
    have hc0 : decodeCiphertext 1 2 [] = ⟨0⟩ := by decide +kernel
    rw [hc0]
    have hp : decryptionPhase (LWE.decodeSecret 1 2 skPk.2) ⟨0⟩ (0, ⟨1, by decide⟩) = 0 := by
      simp [decryptionPhase, recomposeMatrix, bitCompose, show (0 : Bool) = false from rfl]
    rw [decrypt_eq_decode_decryptionPhase (by decide), hp]
    decide +kernel
  have hnand1 : decryptSerialized 1 2 skPk.2 (nandSerialized 1 2 [] []) = true := by
    have hn : nandSerialized 1 2 [] [] = constSerialized 1 2 true := by decide +kernel
    rw [hn, constSerialized_eq, decryptSerialized_eq, decode_serializeCiphertext]
    exact decrypt_eq_of_hasError (by decide) _ _ true 0 (constCiphertext_hasError _ true)
      fun _ => show 4 * (0 : ℤ).natAbs < 2 ^ 2 by decide
  refine ⟨skPk, hskPk, [], hct, by simp [hdec0], by simp [hnand1], fun hbe => ?_, by decide +kernel⟩
  exact absurd hbe.1 (by decide)

example {keys ct}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized 1 1 0 1)).support)
    (hct : ct ∈ (ProbComp.eval (encryptSerialized 1 1 0 keys.1 true)).support) :
    BoundedError 1 0 keys.2 (1 * 1) true ct :=
  boundedError_encryptSerialized (by decide) (by decide) hkeys true hct

example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => LWE.validPublicWord (p.1 + 1) (p.1 + 2) (p.1 + 1) p.2)
      (encProd encUnary encBits) encBool := by
  fun_prop

private theorem clampPublicWord_nil_mem_support_keyGenSerialized (n m w η : ℕ) :
    (LWE.clampPublicWord n m w [], LWE.secretSerialized n w [1]) ∈
      (ProbComp.eval (LWE.keyGenSerialized n m w η)).support := by
  have h0in : LWE.serializeKeyInputs (⟨0, 0, 0⟩ : LWE.KeyInputs n m w) ∈
      (ProbComp.eval (LWE.sampleKeyInputsSerialized n m w η)).support := by
    rw [LWE.eval_sampleKeyInputsSerialized, PMF.mem_support_map_iff]
    exact ⟨⟨0, 0, 0⟩, (LWE.mem_support_sampleKeyInputs_iff _ _ _ _ _).mpr fun _ => Nat.zero_le η,
      rfl⟩
  simp only [LWE.keyGenSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨_, h0in, by simp [LWE.publicMatrixSerialized_serializeKeyInputs,
    LWE.serializePublicMatrix, Cslib.Matrix.any_toBinary_eq_decide_ne_zero]⟩

-- Fixed fallback key checks: for every `0 < n`, `0 < m`, `0 < w`, the deterministic publicly
-- known fallback key pair `(LWE.clampPublicWord n m w [], LWE.secretSerialized n w [1])` lies in
-- `LWE.keyGenSerialized.support` with a nonzero secret key, and `encryptSerialized` flips bit `0`
-- to `!μ` for some coin draw in the ciphertext support (while anyone knowing the public fallback
-- secret `LWE.secretSerialized n w [1]` can still decrypt).
example {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : 0 < w) (μ : Bool) :
    let fbKeys := (LWE.clampPublicWord n m w [], LWE.secretSerialized n w [1])
    fbKeys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support ∧
      fbKeys.2 ≠ List.replicate (n * w) false ∧
      ∃ ct ∈ (ProbComp.eval (encryptSerialized n m w fbKeys.1 μ)).support,
        ct.headD false = !μ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨n', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero hw.ne' with ⟨w', rfl⟩
  refine ⟨clampPublicWord_nil_mem_support_keyGenSerialized _ m _ η, ?_, ?_⟩
  · intro hsk
    rw [show (n' + 1) * (w' + 1) = (n' * w' + n' + w') + 1 by ring, List.replicate_succ] at hsk
    have hhead := congrArg (fun l => l.headD false) hsk
    simp [LWE.secretSerialized, List.range_succ_eq_map, BitString.lowBits] at hhead
  · let Afb := LWE.clampPublicMatrix (n' + 1) m (w' + 1) 0
    let R : Matrix (Fin ((n' + 1) + 1) × Fin (w' + 1)) (Fin m) Bool :=
      fun _ r => decide (r.val = 0)
    have hpk : LWE.clampPublicWord (n' + 1) m (w' + 1) [] = LWE.serializePublicMatrix Afb := by
      have h0 := LWE.clampPublicWord_toBinary
        (0 : Matrix (Fin m) (Fin ((n' + 1) + 1)) (ZMod (2 ^ (w' + 1))))
      rw [LWE.clampPublicWord, LWE.validPublicWord_toBinary] at h0
      simpa [LWE.clampPublicWord, LWE.validPublicWord, LWE.serializePublicMatrix, Afb] using h0
    have hne : Afb ≠ 0 := LWE.clampPublicMatrix_ne_zero hm (Nat.succ_pos w') 0
    refine ⟨serializeCiphertext (encryptWithCoins Afb μ R), ?_, ?_⟩
    · simp only [hpk, eval_encryptSerialized_serializePublicMatrix, hne, ↓reduceIte,
        PMF.mem_support_map_iff]
      exact ⟨_, (mem_support_encrypt_iff Afb μ _).mpr ⟨R, rfl⟩, rfl⟩
    · rw [← encryptWithCoinsSerialized_serialize, show
        (encryptWithCoinsSerialized (n' + 1) m (w' + 1) (LWE.serializePublicMatrix Afb) μ
          (serializeCoins R)).headD false =
        (encryptEntry (n' + 1) m (w' + 1) (LWE.serializePublicMatrix Afb) μ
          (serializeCoins R) 0 0 0).testBit 0 by
          simp [encryptWithCoinsSerialized, List.range_succ_eq_map, List.flatMap_cons,
            List.append_assoc, BitString.lowBits]]
      have hent := encryptEntry_eq (n' + 1) m (w' + 1) (LWE.serializePublicMatrix Afb) μ
        (serializeCoins R) 0 ⟨0, Nat.succ_pos w'⟩ 0
      simp only [Fin.val_zero, decode_serializeCoins, LWE.serializePublicMatrix,
        Cslib.Matrix.ofBinary_toBinary, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
        gadgetMatrix_apply, ↓reduceIte, pow_zero, smul_eq_mul, mul_one, _root_.Matrix.mul_apply,
        bitMatrix_apply] at hent
      have hsum : (∑ r : Fin m,
          ((R (0, ⟨0, Nat.succ_pos w'⟩) r).toNat : ZMod (2 ^ (w' + 1))) * Afb r 0) =
          (LWE.fallbackEntry (w' + 1) : ZMod (2 ^ (w' + 1))) := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp [R, Afb, LWE.clampPublicMatrix]
        · exact fun r _ hr => by simp [R, show r.val ≠ 0 from fun h => hr (Fin.ext h)]
        · exact fun hmem => (hmem (Finset.mem_univ _)).elim
      rw [hsum, show (μ.toNat : ZMod (2 ^ (w' + 1))) + (LWE.fallbackEntry (w' + 1) : ZMod _) =
        ((μ.toNat + LWE.fallbackEntry (w' + 1) : ℕ) : ZMod (2 ^ (w' + 1))) by push_cast; rfl,
        ZMod.val_natCast] at hent
      rw [LWE.serializePublicMatrix, hent, Nat.testBit_mod_two_pow]
      simp only [Nat.succ_pos, decide_true, Bool.true_and, LWE.fallbackEntry]
      by_cases hw2 : w' + 1 ≤ 2
      · simp only [hw2, ↓reduceIte]
        cases μ <;> decide
      · rcases w' with _ | w''
        · omega
        · simp only [hw2, ↓reduceIte, Nat.add_sub_cancel, pow_succ, Nat.testBit_zero]
          cases μ <;> simp [Nat.add_mod]

-- Concrete fallback-key checks across widths `w = 1, 2, 4`: under the fixed publicly known
-- fallback key pair, decrypting with `[]` or the all-zero secret key fails to recover `μ`
-- (returning `!μ` on non-trivial coins for both `μ = false` and `μ = true`), while the known
-- fallback secret key recovers `μ` whenever the decoding margin holds.
example :
    ∀ μ : Bool,
      let ct1 := encryptWithCoinsSerialized 1 1 1 (LWE.clampPublicWord 1 1 1 []) μ
        (serializeCoins (n := 1) (m := 1) (w := 1) fun _ _ => true)
      let ct2 := encryptWithCoinsSerialized 1 1 2 (LWE.clampPublicWord 1 1 2 []) μ
        (serializeCoins (n := 1) (m := 1) (w := 2) fun _ _ => true)
      let ct4 := encryptWithCoinsSerialized 1 1 4 (LWE.clampPublicWord 1 1 4 []) μ
        (serializeCoins (n := 1) (m := 1) (w := 4) fun _ _ => true)
      ct1.headD false = !μ ∧ decryptSerialized 1 1 [] ct1 = !μ ∧
        decryptSerialized 1 1 [false] ct1 = !μ ∧
        decryptSerialized 1 1 (LWE.secretSerialized 1 1 [1]) ct1 = μ ∧
      ct2.headD false = !μ ∧ decryptSerialized 1 2 [] ct2 = !μ ∧
        decryptSerialized 1 2 [false, false] ct2 = !μ ∧
        decryptSerialized 1 2 (LWE.secretSerialized 1 2 [1]) ct2 = μ ∧
      ct4.headD false = !μ ∧ decryptSerialized 1 4 [] ct4 = !μ ∧
        decryptSerialized 1 4 (List.replicate 4 false) ct4 = !μ ∧
        decryptSerialized 1 4 (LWE.secretSerialized 1 4 [1]) ct4 = μ := by
  decide +kernel

end CslibFrontierTests.GSWSecurity

end
