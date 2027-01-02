/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
import CslibFrontier.Crypto.Computational.CramerShoup.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Malleability
import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Basic
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Malleability
import CslibFrontier.Crypto.Computational.WatersIBE.Concrete
import CslibFrontier.Crypto.Protocols.ElGamalMixnet.Concrete
import CslibFrontierTests.Crypto.IdentityBased
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Security and non-vacuity tests for PKE, IBE, mix-nets, and bootstrapping

Consolidated security tests, CCA malleability witnesses, malformed-secret decoder checks,
ElGamal mix-net and IBE boundaries, and finite-control `#5285` non-vacuity checks.
-/

set_option linter.privateModule false

/-! ## BlumGoldwasserSecurity -/

section BlumGoldwasserSecuritySection

namespace CslibFrontierTests.Crypto.BlumGoldwasserSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BlumGoldwasser Encryption
open Turing.MultiTapeTM

/-! ### Concrete Blum-modulus arithmetic and stream round-trip -/

/-- The Blum modulus `21 = 3 * 7`. -/
def d21 : BlumDesc where
  p := 3
  q := 7
  hp := by norm_num
  hq := by norm_num
  hp3 := by decide
  hq3 := by decide
  hpq := by decide

/-- The Blum modulus `77 = 7 * 11`. -/
def d77 : BlumDesc where
  p := 7
  q := 11
  hp := by norm_num
  hq := by norm_num
  hp3 := by decide
  hq3 := by decide
  hpq := by decide

example : d21.modulus = 21 := rfl
example : d77.modulus = 77 := rfl

/-- Multi-bit Goldreich–Levin Blum–Goldwasser stream encryption and decryption round-trip for
`N = 21 = 3 * 7`. -/
example :
    let mask := [true, false, true, false, true]
    let m := [true, false, true, true]
    let res := bgStream 21 mask (powMod 21 2 2) m
    decryptNat 3 7 mask res.1 res.2 = some m := by
  decide

/-- Empty-message round-trip for `N = 21 = 3 * 7`. -/
example :
    let mask := [true, false, true, false, true]
    let res := bgStream 21 mask (powMod 21 5 2) []
    decryptNat 3 7 mask res.1 res.2 = some [] := by
  decide

/-- Multi-bit Goldreich–Levin Blum–Goldwasser stream round-trip for `N = 77 = 7 * 11`. -/
example :
    let mask := [true, true, false, true, false, false, true]
    let m := [false, true, true]
    let res := bgStream 77 mask (powMod 77 3 2) m
    decryptNat 7 11 mask res.1 res.2 = some m := by
  decide

/-- Admissibility predicate `validMessages 4` accepts 4-bit pairs and rejects mismatched lengths. -/
example : validMessages 4 1 (encNat 21) [true, false, true, false] [false, true, false, true] =
    true := by
  decide

example : validMessages 4 1 (encNat 21) [true, false, true] [false, true, false, true] =
    false := by
  decide

/-! ### Nonvacuity of efficiency, correctness, and reduction certificates -/

/-- Constant Blum-modulus generator always outputting `d21`. -/
noncomputable def constGen : ℕ → ProbComp BlumDesc := fun _ => pure d21

/-- The constant Blum-modulus generator is uniform strict PPT. -/
theorem isPPTOn_constGen : IsPPTOn encUnary encBlumDesc constGen :=
  (ComputableInPolyTime.const d21).isPPTOn

/-- Key generation over `constGen` is uniform strict PPT. -/
example : IsPPTOn encUnary (encProd encBits encBits) (keyGen constGen) :=
  isPPTOn_keyGen isPPTOn_constGen

/-- The key pair `(encNat 21, encProd encNat encNat (3, 7))` is in the support of `keyGen`. -/
theorem mem_support_keyGen_constGen (n : ℕ) :
    (encNat 21, encProd encNat encNat (3, 7)) ∈
      (ProbComp.eval (keyGen constGen n)).support := by
  simp only [keyGen, constGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.support_pure, Set.mem_singleton_iff]
  rfl

/-- Every non-aborted encryption of a multi-bit message under `N = 21` decrypts back to the
message. -/
example (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat 21) [true, false, true, true])).support)
    (hne : ct ≠ []) :
    decrypt (encProd encNat encNat (3, 7)) ct = some [true, false, true, true] := by
  have h := decrypt_encrypt (gen := constGen) (keys := (encNat 21, encProd encNat encNat (3, 7)))
    (mem_support_keyGen_constGen n) [true, false, true, true] (ct := ct)
  dsimp only at h
  exact h hct hne

/-- Concrete uniform strict-PPT word adversary choosing two 4-bit messages. -/
noncomputable def constAdversary : WordAdversary where
  choose := fun _ _ => pure
    { msg₀ := [true, false, true, false], msg₁ := [false, true, false, true], state := [] }
  guess := fun _ _ _ => pure true

/-- `constAdversary` is uniform strict PPT. -/
theorem isPPT_constAdversary : constAdversary.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

/-- The hybrid-step Rabin parity predictor for `constAdversary` is uniform strict PPT. -/
example : IsPPTOn encRabinPredictorInput encBool
    (fun input => bgStepPredictor 4 0 constAdversary false input.1 input.2) :=
  isPPTOn_bgStepPredictor 4 0 isPPT_constAdversary false

/-- The Goldreich–Levin Rabin inverter for a trivial deterministic evaluator is uniform strict
PPT. -/
example : IsPPTOn encModulusChallengeInput encNat
    (fun input => rabinGLInverter (fun _ _ => false) 1 1 2 input.1 input.2) :=
  isPPTOn_rabinGLInverter (ComputableInPolyTime.const false) 1 1 2

end CslibFrontierTests.Crypto.BlumGoldwasserSecurity

end BlumGoldwasserSecuritySection

/-! ## CCAMalleability -/

section CCAMalleabilitySection

namespace CslibFrontierTests.Crypto.CCAMalleability

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

/-! ### Goldwasser–Micali -/

section GoldwasserMicali

open GoldwasserMicali

/-- The Blum modulus `21 = 3 * 7`. -/
def d21 : ModulusDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

/-- The constant generator of the Blum modulus `21`. -/
noncomputable def constBlumGen : ℕ → ProbComp ModulusDesc := fun _ => pure d21

theorem isBlum_constBlumGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (constBlumGen n)).support, IsBlumModulus d.p d.q := by
  intro d hd
  simp only [constBlumGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  have h37 : IsBlumModulus 3 7 := ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, by decide⟩
  exact hd ▸ h37

-- Under quadratic residuosity, Blum Goldwasser–Micali is IND-CPA, yet it is neither 1CCA nor
-- interleaved-CCA secure.
example {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    INDCPA (blumKeyGen gen) encrypt ∧ ¬ INDCCA2 (blumKeyGen gen) encrypt decryptOpt ∧
      ¬ INDCCA2Interleaved (blumKeyGen gen) encrypt decryptOpt :=
  ⟨indcpa_blumGoldwasserMicali hblum hQR, not_indcca2_blumGoldwasserMicali hblum,
    not_indcca2Interleaved_blumGoldwasserMicali hblum⟩

-- The Blum hypothesis holds for the constant generator of `21`, where `flipAdversary` has
-- advantage exactly `1` at every parameter.
example : ¬ INDCCA2 (blumKeyGen constBlumGen) encrypt decryptOpt :=
  not_indcca2_blumGoldwasserMicali isBlum_constBlumGen

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (cca2Game encBool (blumKeyGen constBlumGen) encrypt decryptOpt
        flipAdversary false n))
      (ProbComp.eval (cca2Game encBool (blumKeyGen constBlumGen) encrypt decryptOpt
        flipAdversary true n)) = 1 :=
  advantage_cca2Game_blum_flipAdversary (isBlum_constBlumGen n)

example : flipAdversary.IsPPT := isPPT_flipAdversary

-- Over any generator of valid key descriptions, Goldwasser–Micali is not 1CCA secure.
example (gen : ℕ → ProbComp KeyDesc) : ¬ INDCCA2 (keyGen gen) encrypt decryptOpt :=
  not_indcca2_goldwasserMicali gen

-- A concrete flip modulo `21` with public nonresidue `20 = -1`: the ciphertexts of both bits with
-- randomness `2` flip to ciphertexts of the negated bits.
example : ∀ b : Bool,
    decrypt (encProd encNat encNat (3, 7))
      (flipCiphertext (encProd encNat encNat (21, 20)) (encNat (ciphertext 21 20 b 2))) =
      some !b := by
  decide

-- External `module` callers can unfold the four concrete textbook key-gen games by `rfl`.
example (p n : ℕ) :
    qnrSampleFailGame p n =
      (ProbComp.eval (sampleNonresidueModPrime n p)).map Option.isNone :=
  rfl

example (gen : ℕ → ProbComp ModulusDesc) (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    textbookDecryptErrorGame gen chooseMsg n =
      ProbComp.eval do
        let keys ← textbookKeyGen gen n
        let m ← chooseMsg n keys.1
        let ct ← encrypt n keys.1 m
        return decide (decrypt keys.2 ct ≠ some m) :=
  rfl

example (gen : ℕ → ProbComp ModulusDesc) (chooseWord : ℕ → List Bool → ProbComp (List Bool))
    (n : ℕ) :
    textbookWordDecryptErrorGame gen chooseWord n =
      ProbComp.eval do
        let keys ← textbookKeyGen gen n
        let bits ← chooseWord n keys.1
        let ct ← encryptWord n keys.1 bits
        return decide (decryptWord keys.2 ct ≠ some bits) :=
  rfl

example (d : ModulusDesc) (z : ℕ) (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    fixedKeyDecryptErrorGame d z chooseMsg n =
      ProbComp.eval do
        let pk := encProd encNat encNat (d.p * d.q, z)
        let sk := encProd encNat encNat (d.p, d.q)
        let m ← chooseMsg n pk
        let ct ← encrypt n pk m
        return decide (decrypt sk ct ≠ some m) :=
  rfl

end GoldwasserMicali

/-! ### Paillier -/

section Paillier

open Paillier

/-- Four-bit numbers have `Nat.size` four. -/
theorem size_eq_four {m : ℕ} (h₁ : 2 ^ 3 ≤ m) (h₂ : m < 2 ^ 4) : m.size = 4 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

/-- The balanced modulus `143 = 11 * 13`. -/
def d143 : BalancedModulus.Desc :=
  ⟨(11, 13), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num,
    (size_eq_four (by norm_num) (by norm_num)).trans
      (size_eq_four (by norm_num) (by norm_num)).symm⟩⟩

/-- The constant generator of the balanced modulus `143`. -/
noncomputable def constGen : ℕ → ProbComp BalancedModulus.Desc := fun _ => pure d143

-- Under DCR, Paillier is IND-CPA, yet it is neither 1CCA nor interleaved-CCA secure, for every
-- modulus generator.
example {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt ∧
      ¬ INDCCA2On validMessages encNat encBits (keyGen gen) encrypt decryptOpt ∧
      ¬ INDCCA2InterleavedOn validMessages encNat encBits (keyGen gen) encrypt decryptOpt :=
  ⟨DCR.indcpaOn_paillier hsize hDCR, not_indcca2On_paillier gen,
    not_indcca2InterleavedOn_paillier gen⟩

-- At the constant modulus `143`, `incrementAdversary` is strict oracle PPT and has advantage
-- exactly `1` at every parameter.
example : incrementAdversary.IsPPT encNat := isPPT_incrementAdversary

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (cca2GameOn validMessages encBits (keyGen constGen) encrypt decryptOpt
        incrementAdversary false n))
      (ProbComp.eval (cca2GameOn validMessages encBits (keyGen constGen) encrypt decryptOpt
        incrementAdversary true n)) = 1 :=
  advantage_cca2GameOn_incrementAdversary constGen n

-- A concrete increment modulo `143 ^ 2`: the encryption of `5` with randomness `2` increments to
-- a ciphertext that decrypts to `6` under the secret key `⟨143, φ(143) = 120⟩`.
example :
    decrypt (encProd encNat encNat (143, 120))
      (incrementCiphertext (encNat 143) (encNat (ciphertext 143 5 2))) = some (encNat 6) := by
  decide

end Paillier

end CslibFrontierTests.Crypto.CCAMalleability

end CCAMalleabilitySection

/-! ## Bootstrapping -/

section BootstrappingSection

namespace CslibFrontierTests.Bootstrapping

open Cslib.Crypto.Homomorphic

private def malformedSecret : List Bool := [true, true, true, true]

-- The four-bit word has the required total length but no terminating frame marker. Its
-- decoded endpoints have lengths two and zero, not the base scheme's required one and one.
example : malformedSecret.length = 4 ∧
    Leveled.secretKeyDecoder.decode malformedSecret = ([true, true], []) := by
  decide +kernel


end CslibFrontierTests.Bootstrapping

end BootstrappingSection

/-! ## ConcreteIdentityBased -/

section ConcreteIdentityBasedSection

namespace CslibFrontierTests.Crypto.ConcreteIdentityBased

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open Turing.MultiTapeTM

private def allValid {Msg : Type} (_ : ℕ) (_ : List Bool) (_ _ : List Bool × Msg) : Bool := true

/-- Test-only intentionally broken scheme (`decrypt := none`) witnessing the `¬ Correct` converse of
`IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero`. -/
private def brokenDecryptFixture : IBE (List Bool) (List Bool) (List Bool) (List Bool) Bool
    (List Bool) where
  setup := pure ([true], [])
  keyGen := fun _ _ => pure []
  encrypt := fun _ _ m => pure [m]
  decrypt := fun _ _ => none

/-- Test-only `IBE.Correct` scheme with distinct `mpk = [false]` and `(n + 1)`-bit
`msk = List.replicate (n + 1) true`: `keyGen` emits `msk`, `encrypt` masks with `true`, and
`decrypt` checks both the key length `n + 1` and leading bit. -/
private def aliasPadFixture : WordIBE Bool := fun n =>
  { setup := pure ([false], List.replicate (n + 1) true)
    keyGen := fun msk _ => pure msk
    encrypt := fun _ _ m => pure [xor true m]
    decrypt := fun sk ct =>
      if sk.length = n + 1 then some (xor (sk.headD false) (ct.headD false)) else none }

private theorem aliasPadFixture_correct (n : ℕ) : (aliasPadFixture n).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
  subst hkeys hsk hct
  cases m <;> simp [aliasPadFixture, List.replicate_succ]

/-- Exercises `IBE.decryptionErrorGame` on `IdentityBased.cleartext` and `aliasPadFixture`
(`0`-error `SuccWithin`) together with `brokenDecryptFixture` (`¬ Correct` converse with an
`mpk`-aware selector). -/
private theorem ibe_decryptionError_correct_and_converse :
    Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool × Bool)) n =>
          (CslibFrontierTests.Crypto.IdentityBased.cleartext n).decryptionErrorGame (A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool × Bool)) n =>
          (aliasPadFixture n).decryptionErrorGame (A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ brokenDecryptFixture.Correct ∧
      Game.succProbability
        (brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true))) = 1 := by
  have h1 : Game.succProbability
      (brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true))) = 1 := by
    have heq : brokenDecryptFixture.decryptionErrorGame (fun mpk => pure (mpk, true)) =
        PMF.pure true := by
      simp [IBE.decryptionErrorGame, brokenDecryptFixture]
    rw [heq]
    simp [Game.succProbability]
  refine ⟨IBE.succWithin_decryptionErrorGame_of_correct
      CslibFrontierTests.Crypto.IdentityBased.cleartext_correct _,
    IBE.succWithin_decryptionErrorGame_of_correct aliasPadFixture_correct _,
    fun hcorr => ?_, h1⟩
  have h0 := (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr
    (fun mpk => pure (mpk, true))
  rw [h1] at h0
  exact one_ne_zero h0

/-- Prefix-sensitive predicate requiring the full `(n + 1)`-bit key length (catching a regression
that keeps only `1` bit) and XORing its head bit with the ciphertext bit. -/
private def aliasPadPred (n : ℕ) (sk ct : List Bool) : Bool :=
  xor ((sk.length == n + 1) && sk.headD false) (ct.headD false)

private theorem aliasPadPred_polyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => aliasPadPred x.1 x.2.1 x.2.2)
      encGuessInput encBool := by
  have hlen : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.length)
      encGuessInput encUnary :=
    ComputableInPolyTime.length_bits.comp (by fun_prop)
  have hsucc : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.1 + 1)
      encGuessInput encUnary := by
    fun_prop
  have heq : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.length == x.1 + 1)
      encGuessInput encBool :=
    ComputableInPolyTime.beq (encB := encUnary) hlen hsucc
  have hhead : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1.headD false)
      encGuessInput encBool := by
    fun_prop
  have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2.headD false)
      encGuessInput encBool := by
    fun_prop
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encProd encBool encBool) encBool := by
    fun_prop
  exact hxor.comp ((heq.bool_and' hhead).prod hct)

/-- Exercises `keyQuerySemanticAdv` with `n`-dependent `keyLen n := n + 1` on `aliasPadFixture`:
* `(1, 0)` queries (preserved by `toPrivate`) and `IsPPT`;
* direct prefix-length regression checks (`n = 0` vs `n = 2`, plus `1`-bit truncation fails);
* log-guard `0`-advantage check on a self-query (`queryId = targetId` in `privateIBEGameOn`);
* exact `1` alias-query advantage at `n = 0` and `n = 2` and `¬ IBESemanticOn`. -/
private theorem aliasPadFixture_selfQuery_zero_and_aliasQuery_breaks :
    let selfAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [false]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) aliasPadPred
    let aliasAdv := keyQuerySemanticAdv (fun _ => [false]) (fun _ => [true]) (fun _ => false)
      (fun _ => true) (fun n => n + 1) aliasPadPred
    (aliasAdv.toPrivate.choose 2 []).IsQueryBounded 1 ∧
      aliasAdv.IsPPT encBool ∧
      aliasPadPred 2 [true] [true] ≠ aliasPadPred 2 [true, true, true] [true] ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture selfAdv.toPrivate true 2)) = 0 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 0))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 0)) = 1 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 2))
        (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 2)) = 1 ∧
      ¬ IBESemanticOn allValid encBool aliasPadFixture := by
  intro selfAdv aliasAdv
  have h0_one : Game.advantage
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 0))
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 0)) =
      1 := by
    refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one allValid aliasPadFixture _ _ _ _ _ _ 0
      (by decide) (fun _ _ => rfl) ?_ ?_
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
  have h2_one : Game.advantage
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate false 2))
      (ProbComp.eval (privateIBEGameOn allValid aliasPadFixture aliasAdv.toPrivate true 2)) =
      1 := by
    refine advantage_privateIBEGameOn_aliasKeyQuery_eq_one allValid aliasPadFixture _ _ _ _ _ _ 2
      (by decide) (fun _ _ => rfl) ?_ ?_
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
    · intro keys hkeys sk hsk ct hct
      simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; decide
  refine ⟨aliasAdv.isQueryBounded_toPrivate_choose_iff.mpr
      (isQueryBounded_keyQuerySemanticAdv _ _ _ _ _ _ 2 [] [] []).1,
    isPPT_keyQuerySemanticAdv encBool (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) aliasPadPred_polyTime,
    by decide,
    advantage_privateIBEGameOn_challengeKeyQuery_zero allValid aliasPadFixture _ _ _ _ _ _ 2 rfl,
    h0_one, h2_one, ?_⟩
  refine not_ibeSemanticOn_aliasKey (targetId := fun _ => [false]) (queryId := fun _ => [true])
    (m₀ := fun _ => false) (m₁ := fun _ => true) (keyLen := fun n => n + 1)
    (pred := aliasPadPred)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    aliasPadPred_polyTime ?_
  refine Filter.Frequently.of_forall fun n => ⟨by decide, fun _ _ => rfl, ?_, ?_⟩
  · intro keys hkeys sk hsk ct hct
    simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    simp [aliasPadPred, List.replicate_succ]
  · intro keys hkeys sk hsk ct hct
    simp only [aliasPadFixture, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
    subst hkeys hsk hct
    simp [aliasPadPred, List.replicate_succ]

/-- Selective adversary whose stage-1 query count depends on the passed target state `tState`:
`0` queries when `tState = []`, and `1` query otherwise. Because `target n` emits `([], [])`,
`isQueryBounded_toAdaptive_choose` establishes a `0`-query bound for `toAdaptive.choose` even
though `choose n [true] []` makes `1` query. -/
private def stateDepSelectiveAdv : SelectiveIBEAdversaryOf Bool where
  target _ := pure ([], [])
  choose _ tState _ :=
    if tState.isEmpty then pure { msg₀ := false, msg₁ := true, state := [] }
    else do
      let _ ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
      pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ ct := pure (ct.headD false)

private theorem stateDepSelectiveAdv_toAdaptive_zero_queries :
    (stateDepSelectiveAdv.toAdaptive.choose 0 []).IsQueryBounded 0 ∧
      ¬ (stateDepSelectiveAdv.choose 0 [true] []).IsQueryBounded 0 := by
  refine ⟨stateDepSelectiveAdv.isQueryBounded_toAdaptive_choose fun t ht => ?_, ?_⟩
  · simp only [stateDepSelectiveAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ht
    subst ht
    simpa [stateDepSelectiveAdv] using OracleComp.IsCostBounded.pure _ 0
  · intro h
    simp only [stateDepSelectiveAdv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp at hle

end CslibFrontierTests.Crypto.ConcreteIdentityBased

end ConcreteIdentityBasedSection

/-! ## ConcreteElGamalMixnet -/

section ConcreteElGamalMixnetSection

namespace CslibFrontierTests.Crypto.ConcreteElGamalMixnet

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.ElGamalMixnet
open scoped NNReal

/-! ### `ElGamalMixnet.Concrete` adaptive oracle and non-vacuity checks -/

/-- Adaptive `2`-query distinguisher for `shuffleOracleGame` over `ZMod 23` branching on the first
output ciphertext's `c₁` coordinate. -/
private def adaptiveShuffleDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
    if (out₁ 0).c₁ = 0 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Adaptive `2`-query malformed-pair distinguisher for `shuffleChallengeOracle` exercising the
deterministic fallback branch across both queries under `OracleComp.evalWith`. -/
private def adaptiveShuffleFallbackDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
    if (out₁ 0).c₁ = 2 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₁], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 11))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Exact `0`-advantage adaptive `2`-query `shuffleOracleGame` unlinkability (`Game.WithinQueries`)
and deterministic `OracleComp.evalWith` evaluation of `adaptiveShuffleFallbackDist` over
`ZMod 23` (`g = 1`, `sk = 7`). -/
private theorem elgamalShuffle_adaptive_23_exact (n : ℕ) (b : Bool) :
    Game.advantage
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 false req.query)
          (adaptiveShuffleDist n []))
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 true req.query)
          (adaptiveShuffleDist n [])) = 0 ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
          shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 b req.query)
        (adaptiveShuffleFallbackDist n []) = PMF.pure true := by
  have hqb : ∀ k, Game.WithinQueries k 2 adaptiveShuffleDist := fun k => by
    change (adaptiveShuffleDist k []).IsQueryBounded 2
    rw [adaptiveShuffleDist]
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
      (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_).mono (by decide)
    split_ifs <;> exact (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hsurj : ∀ (_ : ℕ), Function.Surjective fun c : ZMod 23 => c • (1 : ZMod 23) := fun _ y =>
    ⟨y, by simp⟩
  have hadv : Game.advantage
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) false
        adaptiveShuffleDist n)
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) true
        adaptiveShuffleDist n) ≤ 0 :=
    shuffleOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
      (fun _ => 7) hsurj Game.WithinQueries n 2 adaptiveShuffleDist (hqb n)
  have hne : ∀ c : Ciphertext (ZMod 23), dec (7 : ZMod 23) c ≠ dec (7 : ZMod 23) ⟨0, 0⟩ →
      ¬ ∃ σ : Equiv.Perm (Fin 1), ∀ i : Fin 1,
        dec (7 : ZMod 23) ((![c] : Fin 1 → Ciphertext (ZMod 23)) i) =
          dec (7 : ZMod 23) ((![⟨0, 0⟩] : Fin 1 → Ciphertext (ZMod 23)) (σ i)) := by
    rintro c hc ⟨σ, hσ⟩
    have h0 := hσ 0
    have hfin : σ 0 = 0 := Fin.ext (by omega)
    rw [hfin] at h0
    exact hc h0
  have hne₁ := hne ⟨2, 5⟩ (by decide)
  have hne₂ := hne ⟨11, 17⟩ (by decide)
  have hbranch : ((![⟨2, 5⟩] : Fin 1 → Ciphertext (ZMod 23)) 0).c₁ = 2 := rfl
  refine ⟨le_antisymm (by simpa [shuffleOracleGame] using hadv) bot_le, ?_⟩
  simp only [adaptiveShuffleFallbackDist, OracleComp.evalWith_bind, ProbOracleComp.query,
    OracleComp.evalWith_query, OracleComp.sumHandler, shuffleChallengeOracle, hne₁, ↓reduceIte,
    PMF.pure_bind, hbranch]
  simp only [hne₂, ↓reduceIte, PMF.pure_bind]
  rfl

/-- Arbitrary-`(Within, ε)` refutations of `reEncGame` when `g = 0` (`advantage = 1`) or when
`dec 7 ct₀ ≠ dec 7 ct₁` (`advantage = 1`) over `ZMod 23`. -/
private theorem elgamalReEnc_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨0, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨1, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 2⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 3⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        Within ε := by
  have hzero := advantage_reEncGame_zeroGen (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (n := n) (by decide : (1 : ZMod 23) ≠ 0)
  have hdec := advantage_reEncGame_ne_dec (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (fun _ => (7 : ZMod 23)) (fun _ => ⟨0, 2⟩) (fun _ => ⟨0, 3⟩) (n := n)
    (by decide : dec (7 : ZMod 23) (⟨0, 2⟩ : Ciphertext (ZMod 23)) ≠
      dec (7 : ZMod 23) (⟨0, 3⟩ : Ciphertext (ZMod 23)))
  exact ⟨Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hzero.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hdec.symm)⟩

/-- Matched-input `1`-query distinguisher exercising the `then` branch of
`shuffleChallengeOracle` inside `shuffleOracleGame` when `g = 0` and `sk = 0`. Both length-`2`
input vectors decrypt to `0` at every slot, while only `cts₀` has a nonzero `c₁` coordinate. -/
private def adaptiveShuffleZeroGenDist :
    ℕ → List Bool →
      ProbOracleComp
        (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
          Fin req.query.size → Ciphertext (ZMod 23))
        Bool :=
  fun _ _ => do
    let out ← ProbOracleComp.query ⟨0, {
      size := 2
      cts₀ := ![⟨0, 0⟩, ⟨1, 0⟩]
      cts₁ := ![⟨0, 0⟩, ⟨0, 0⟩] }⟩
    pure (decide ((out 0).c₁ = 0 ∧ (out 1).c₁ = 0))

/-- **Matched-input (`then`-branch) and `g = 0` refutation witness (`shuffleOracleGame`):**
on a pair of length-`2` ciphertexts both decrypting to `0` under `sk = 0`,
`adaptiveShuffleZeroGenDist` makes at most `1` oracle query (`Game.WithinQueries`), exercises the
`then` branch of `shuffleChallengeOracle`, separates `false` from `true` with exact advantage
`1`, and refutes `Game.IndistinguishableWithin` for any `(Within, ε)` with
`Within n r adaptiveShuffleZeroGenDist` and `ε n r < 1`. -/
private theorem elgamalShuffle_zeroGen_advantage_one_and_not_indistinguishable {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool →
        ProbOracleComp
          (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            Fin req.query.size → Ciphertext (ZMod 23))
          Bool) →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r adaptiveShuffleZeroGenDist) (hε : ε n r < 1) :
    Game.WithinQueries n 1 adaptiveShuffleZeroGenDist ∧
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        false adaptiveShuffleZeroGenDist n = PMF.pure false ∧
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        true adaptiveShuffleZeroGenDist n = PMF.pure true ∧
      Game.advantage
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          false adaptiveShuffleZeroGenDist n)
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          true adaptiveShuffleZeroGenDist n) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
            (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23)) false)
          (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
            (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23)) true)
          Within ε := by
  have hqb : Game.WithinQueries n 1 adaptiveShuffleZeroGenDist :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hmatch :
      ∃ σ : Equiv.Perm (Fin 2), ∀ i : Fin 2,
        dec (0 : ZMod 23) ((![⟨0, 0⟩, ⟨1, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) i) =
          dec (0 : ZMod 23) ((![⟨0, 0⟩, ⟨0, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) (σ i)) := by
    refine ⟨Equiv.refl _, fun i => ?_⟩
    fin_cases i <;> simp [dec, ElGamal.decrypt, Ciphertext.equivProd]
  have hc₁ : ∀ (pk : ZMod 23) (cts : Fin 2 → Ciphertext (ZMod 23))
      (π : Equiv.Perm (Fin 2)) (r : Fin 2 → ZMod 23) (i : Fin 2),
      (shuffle (0 : ZMod 23) pk π r cts i).c₁ = (cts (π i)).c₁ := by
    intro pk cts π r i
    change (cts (π i)).c₁ + r i • (0 : ZMod 23) = (cts (π i)).c₁
    rw [smul_zero, add_zero]
  have hfalse :
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        false adaptiveShuffleZeroGenDist n = PMF.pure false := by
    rw [shuffleOracleGame, adaptiveShuffleZeroGenDist]
    simp only [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, OracleComp.evalWith_pure, shuffleChallengeOracle, hmatch, ↓reduceIte,
      Bool.false_eq_true]
    rw [← PMF.bind_const (shuffleDist 23 (0 : ZMod 23) (0 • (0 : ZMod 23))
      ![⟨0, 0⟩, ⟨1, 0⟩]) (PMF.pure false),
      ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    congr 1
    funext out hout
    rw [shuffleDist, PMF.mem_support_bind_iff] at hout
    obtain ⟨π, -, hout⟩ := hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨rvec, -, rfl⟩ := hout
    obtain ⟨j, hj⟩ := π.surjective 1
    refine congrArg PMF.pure (decide_eq_false ?_)
    fin_cases j
    · rintro ⟨h0, -⟩
      change π 0 = (1 : Fin 2) at hj
      rw [hc₁ _ _ _ _ _, hj] at h0
      exact absurd h0 (by decide)
    · rintro ⟨-, h1⟩
      change π 1 = (1 : Fin 2) at hj
      rw [hc₁ _ _ _ _ _, hj] at h1
      exact absurd h1 (by decide)
  have htrue :
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        true adaptiveShuffleZeroGenDist n = PMF.pure true := by
    rw [shuffleOracleGame, adaptiveShuffleZeroGenDist]
    simp only [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, OracleComp.evalWith_pure, shuffleChallengeOracle, hmatch, ↓reduceIte]
    rw [← PMF.bind_const (shuffleDist 23 (0 : ZMod 23) (0 • (0 : ZMod 23))
      ![⟨0, 0⟩, ⟨0, 0⟩]) (PMF.pure true),
      ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    have hc₁_zero :
        ∀ k : Fin 2, ((![⟨0, 0⟩, ⟨0, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) k).c₁ = 0 := by
      intro k
      fin_cases k <;> rfl
    congr 1
    funext out hout
    rw [shuffleDist, PMF.mem_support_bind_iff] at hout
    obtain ⟨π, -, hout⟩ := hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨rvec, -, rfl⟩ := hout
    refine congrArg PMF.pure (decide_eq_true ?_)
    rw [hc₁ _ _ _ _ _, hc₁ _ _ _ _ _]
    exact ⟨hc₁_zero _, hc₁_zero _⟩
  have hadv :
      Game.advantage
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          false adaptiveShuffleZeroGenDist n)
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          true adaptiveShuffleZeroGenDist n) = 1 := by
    rw [hfalse, htrue, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  exact ⟨hqb, hfalse, htrue, hadv,
    Game.IndistinguishableWithin.not_of_lt n r adaptiveShuffleZeroGenDist hw
      (hε.trans_eq hadv.symm)⟩

end CslibFrontierTests.Crypto.ConcreteElGamalMixnet

end ConcreteElGamalMixnetSection

/-! ## ConcretePkeSuite -/

section ConcretePkeSuiteSection

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Explicit odd prime pair `(127, 131)` with bit lengths `7` and `8`. -/
private def d127 : ModulusDesc where
  p := 127
  q := 131
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by norm_num
  two_lt_p := by norm_num
  two_lt_q := by norm_num

/-! ### Ciphertext-reading two-stage callers with distinct `(choose, guess)` budgets -/

/-- Canonical ciphertext-first-bit adversary emitting fixed distinct challenge messages `(m₀, m₁)`
and outputting `ct.getD 0 false` in `guess`. -/
private def firstBitAdv {Msg : Type} (m₀ m₁ : Msg) : Encryption.AdversaryOf Msg where
  choose _ _ := pure { msg₀ := m₀, msg₁ := m₁, state := [] }
  guess _ _ ct := pure (ct.getD 0 false)

private abbrev gmFirstBitAdv : Encryption.Adversary :=
  firstBitAdv false true

private abbrev paillierFirstBitAdv : Encryption.AdversaryOf ℕ :=
  firstBitAdv 0 1

private theorem firstBitAdv_ct_sensitive :
    gmFirstBitAdv.guess 0 [] [true] = pure true ∧
      gmFirstBitAdv.guess 0 [] [false] = pure false ∧
      paillierFirstBitAdv.guess 0 [] [true] = pure true ∧
      paillierFirstBitAdv.guess 0 [] [false] = pure false :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem firstBitAdv_stageControl {Msg : Type} (encMsg : Msg ↪ List Bool) (m₀ m₁ : Msg) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      B.choose.tapes ≠ B.guess.tapes ∧ B.choose.states ≠ B.guess.states ∧
      (∀ n, Encryption.WithinStageControl encMsg n B (firstBitAdv m₀ m₁)) ∧
      ∀ (c d : ℕ) {maxLen : ℕ → ℕ}, PolynomiallyBounded maxLen →
        ∃ (makeBudget : ℕ → Encryption.StageControlBudgets),
          (∀ n, (makeBudget n).choose.tapes ≠ (makeBudget n).guess.tapes ∧
            (makeBudget n).choose.states ≠ (makeBudget n).guess.states ∧
            (makeBudget n).choose.tapes = (makeBudget 0).choose.tapes ∧
            (makeBudget n).guess.tapes = (makeBudget 0).guess.tapes ∧
            (makeBudget n).choose.states = (makeBudget 0).choose.states ∧
            (makeBudget n).guess.states = (makeBudget 0).guess.states ∧
            Encryption.WithinStageControlUpTo encMsg
              (fun k => gluePoly c d (maxLen k))
              (fun k tC => Encryption.stageGuessControlLen c d tC (maxLen k))
              n (makeBudget n) (firstBitAdv m₀ m₁)) ∧
          ∀ kGlue sGlue, PolynomiallyBounded fun n =>
            (Encryption.twoStageWrapperControlBudget kGlue sGlue c d (makeBudget n)
              (maxLen n)).steps := by
  have hchoose : ComputableInPolyTime
      (fun _ : ℕ × List Bool =>
        ({ msg₀ := m₀, msg₁ := m₁, state := [] } : Encryption.ChoiceOut Msg))
      (encProd encUnary encBits) (Encryption.encChoiceOut encMsg) :=
    ComputableInPolyTime.const _
  have hguess : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.getD 0 false)
      Encryption.encGuessInput encBool := by
    fun_prop
  obtain ⟨t₁, s₁, c₁, d₁, -, -, hc₁⟩ := exists_pure_controlTime hchoose
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hc₂⟩ := exists_pure_controlTime hguess
  let bChoose : ControlProfile := ⟨t₁, s₁, gluePoly c₁ d₁⟩
  let bGuess : ControlProfile := ⟨t₁ + t₂ + 1, s₁ + s₂ + 1, gluePoly c₂ d₂⟩
  have hc₂' := hc₂.mono (tapes₂ := t₁ + t₂ + 1) (states₂ := s₁ + s₂ + 1)
    (by omega) (by omega) fun _ => le_rfl
  have hsub : ∀ n, Encryption.WithinStageControl encMsg n ⟨bChoose, bGuess⟩
      (firstBitAdv m₀ m₁) := fun _ => ⟨hc₁, hc₂'⟩
  refine ⟨⟨bChoose, bGuess⟩, polynomiallyBounded_gluePoly c₁ d₁,
    polynomiallyBounded_gluePoly c₂ d₂,
    by dsimp [bChoose, bGuess]; omega, by dsimp [bChoose, bGuess]; omega, hsub,
    fun c d {maxLen} hmax => ?_⟩
  let makeBudget : ℕ → Encryption.StageControlBudgets := fun n =>
    let bc : StageControlBudget := ⟨t₁, s₁, gluePoly c₁ d₁ (gluePoly c d (maxLen n))⟩
    let bg : StageControlBudget :=
      ⟨t₁ + t₂ + 1, s₁ + s₂ + 1,
        gluePoly c₂ d₂ (Encryption.stageGuessControlLen c d bc.steps (maxLen n))⟩
    ⟨bc, bg⟩
  refine ⟨makeBudget, fun n => ⟨by dsimp [makeBudget]; omega, by dsimp [makeBudget]; omega,
    rfl, rfl, rfl, rfl,
    ⟨gluePoly c₁ d₁, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₁⟩,
    ⟨gluePoly c₂ d₂, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₂'⟩⟩, fun kGlue sGlue => ?_⟩
  have hgm : PolynomiallyBounded (fun n => gluePoly c d (maxLen n)) :=
    (polynomiallyBounded_gluePoly c d).comp hmax
  have hcS : PolynomiallyBounded (fun n => (makeBudget n).choose.steps) :=
    (polynomiallyBounded_gluePoly c₁ d₁).comp hgm
  have hstep1 : PolynomiallyBounded fun n =>
      Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps) (maxLen n) := by
    simp only [Encryption.twoStageStep1, stepEnvelope_const]
    exact (((PolynomiallyBounded.const 3).mul hgm).add hcS).add (.const 4)
  have hs1 : PolynomiallyBounded (fun n => seqTime
      (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
      (fun k => 2 * gluePoly c d k) (maxLen n)) := by
    simp only [seqTime]
    exact (((PolynomiallyBounded.const 2).mul hstep1).add
      ((PolynomiallyBounded.const 2).mul ((polynomiallyBounded_gluePoly c d).comp hstep1))).add
      (.const 4)
  have hgS : PolynomiallyBounded (fun n => (makeBudget n).guess.steps) := by
    dsimp only [makeBudget, Encryption.stageGuessControlLen]
    exact (polynomiallyBounded_gluePoly c₂ d₂).comp ((polynomiallyBounded_gluePoly c d).comp hs1)
  have hstep2 : PolynomiallyBounded (fun n =>
      Encryption.twoStageStep1 c d (fun _ => (makeBudget n).guess.steps)
        (seqTime (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
          (fun k => 2 * gluePoly c d k) (maxLen n))) := by
    simp only [Encryption.twoStageStep1, stepEnvelope_const]
    exact (((PolynomiallyBounded.const 3).mul
      ((polynomiallyBounded_gluePoly c d).comp hs1)).add hgS).add (.const 4)
  have hs12 : PolynomiallyBounded (fun n => seqTime
      (seqTime (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
        (fun k => 2 * gluePoly c d k))
      (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).guess.steps)) (maxLen n)) := by
    simp only [seqTime]
    exact (((PolynomiallyBounded.const 2).mul hs1).add hstep2).add (.const 4)
  have hwrap : PolynomiallyBounded fun n =>
      (Encryption.twoStageWrapperControlBudget kGlue sGlue c d (makeBudget n)
        (maxLen n)).steps := by
    simp only [Encryption.twoStageWrapperControlBudget, Encryption.twoStageWrapperSteps, seqTime]
    exact (((PolynomiallyBounded.const 2).mul hs12).add
      ((polynomiallyBounded_gluePoly c d).comp hs12)).add (.const 4)
  exact hwrap

/-! ### Checked `WithinCramerShoupControlResources` witness -/

/-- Ciphertext-first-bit 1CCA adversary making zero decryption queries (`q1 = 0`, `q2 = 0`). -/
private def csFirstBitAdv : Encryption.WordCCA2Adversary where
  choose _ _ := pure { msg₀ := [], msg₁ := [], state := [] }
  guess _ _ ct := pure (ct.getD 0 false)

private theorem csFirstBitAdv_ct_sensitive :
    csFirstBitAdv.guess 0 [] [true] = pure true ∧
      csFirstBitAdv.guess 0 [] [false] = pure false :=
  ⟨rfl, rfl⟩

/-- Keyed test hash on `schnorrGroups.withKey` appending the hash key and message tuple. -/
private def csTestHash : schnorrGroups.withKey.Desc × List Bool → List Bool :=
  fun ((_, hk), x) => hk ++ x

private theorem computableInPolyTime_csTestHash :
    ComputableInPolyTime csTestHash (encProd schnorrGroups.withKey.encDesc encBits) encBits :=
  ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

private theorem csFirstBitAdv_isPPT : csFirstBitAdv.IsPPT := by
  refine ⟨(ComputableInPolyTime.const
    ({ msg₀ := [], msg₁ := [], state := [] } :
      Encryption.ChoiceOut (List Bool))).isOraclePPTOn.isOraclePPT, ?_⟩
  have hguess : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.getD 0 false)
      Encryption.encGuessInput encBool := by
    fun_prop
  exact hguess.isOraclePPTOn

private theorem csFirstBitAdv_honestBounds (setup : ℕ → PMF schnorrGroups.withKey.Desc)
    (H : schnorrGroups.withKey.Desc × List Bool → List Bool) (n : ℕ) :
    schnorrGroups.withKey.HonestPhase1QueryBound setup csFirstBitAdv.toADUnit n 0 ∧
      schnorrGroups.withKey.HonestPhase2QueryBound false (fun _ => []) setup H
        (schnorrGroups.isElemWithKey SchnorrGroup.isElem) csFirstBitAdv.toADUnit n 0 := by
  refine ⟨fun _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .pure _ 0⟩
  simp only [Encryption.CCA2AdversaryOf.toADUnit, csFirstBitAdv, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff]
  exact .pure _ 0

private def combineControlProfile (a b : ControlProfile) : ControlProfile where
  tapes := a.tapes + b.tapes
  states := a.states + b.states
  profile m := a.profile m + b.profile m

private theorem csFirstBitAdv_withinCramerShoup
    {H : schnorrGroups.withKey.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd schnorrGroups.withKey.encDesc encBits) encBits) :
    ∃ r : PrimeOrderGroupFamily.CramerShoupControlResources,
      r.q1 = 0 ∧ r.q2 = 0 ∧
      PolynomiallyBounded r.ddh.profile ∧ PolynomiallyBounded r.collision.profile ∧
      ∀ setup n,
        schnorrGroups.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          setup H (schnorrGroups.isElemWithKey SchnorrGroup.isElem) n r csFirstBitAdv.toADUnit := by
  have hencMsg : ComputableInPolyTime
      (Prod.snd : schnorrGroups.withKey.Desc × List Bool → List Bool)
      (encProd schnorrGroups.withKey.encDesc encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hencAD : ComputableInPolyTime (fun _ : schnorrGroups.withKey.Desc × Unit => ([] : List Bool))
      (encProd schnorrGroups.withKey.encDesc (encFinEnum Unit)) encBits :=
    .const []
  have hisElem := schnorrGroups.computableInPolyTime_isElemWithKey
    SchnorrGroup.computableInPolyTime_isElem
  have hA := csFirstBitAdv_isPPT.toADUnit
  have hDDH (bit : Bool) := schnorrGroups.withKey.isPPT_cramerShoupMsgToDDHDistinguisher false
    hencMsg hencAD hH hisElem hA bit
  have hCR (bit : Bool) := schnorrGroups.withKey.isPPTOn_cramerShoupMsgToCollisionFinder false
    hencMsg hencAD hH hisElem hA bit
  obtain ⟨bD0, hbD0, hwD0⟩ := exists_withinControlProfile_of_isPPTOn (hDDH false)
  obtain ⟨bD1, hbD1, hwD1⟩ := exists_withinControlProfile_of_isPPTOn (hDDH true)
  obtain ⟨bC0, hbC0, hwC0⟩ := exists_withinControlProfile_of_isPPTOn (hCR false)
  obtain ⟨bC1, hbC1, hwC1⟩ := exists_withinControlProfile_of_isPPTOn (hCR true)
  let r : PrimeOrderGroupFamily.CramerShoupControlResources :=
    ⟨0, 0, combineControlProfile bD0 bD1, combineControlProfile bC0 bC1⟩
  refine ⟨r, rfl, rfl, hbD0.add hbD1, hbC0.add hbC1, fun setup n => ?_⟩
  have hq := csFirstBitAdv_honestBounds setup H n
  refine ⟨hq.1, hq.2, fun bit => ?_, fun bit => ?_⟩
  · cases bit
    · exact (hwD0 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
    · exact (hwD1 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
  · cases bit
    · exact (hwC0 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
    · exact (hwC1 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]

example :
    ∃ r : PrimeOrderGroupFamily.CramerShoupControlResources,
      r.q1 = 0 ∧ r.q2 = 0 ∧
      PolynomiallyBounded r.ddh.profile ∧ PolynomiallyBounded r.collision.profile ∧
      ∀ setup n,
        schnorrGroups.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          setup csTestHash (schnorrGroups.isElemWithKey SchnorrGroup.isElem) n r
          csFirstBitAdv.toADUnit :=
  csFirstBitAdv_withinCramerShoup computableInPolyTime_csTestHash

/-! ### Finite-control `#5285` non-vacuity and sharp refutation -/

/-- Zero control states cannot satisfy `ComputesInControlTimeOn`, `WithinQRControl`,
`WithinDCRControl`, `WithinDDHControl`, `WithinCollisionControl`, or `WithinStageControl`. -/
private theorem zero_states_nonvacuity
    {α β Param : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (encParam : Param ↪ List Bool) (t : α → ℕ) (prog : α → ProbComp β)
    (b : ControlProfile) (hb : b.states = 0)
    (n : ℕ) (Dqr : ℕ → ℕ × ℕ → ProbComp Bool) (Ddcr : ℕ → ℕ × ℕ → ProbComp Bool)
    (Dddh : schnorrGroups.DDHDistinguisher) (finder : CollisionFinderFor Param)
    (B : Encryption.StageControlProfile) (hB : B.choose.states = 0)
    (adv : Encryption.Adversary) :
    ¬ ComputesInControlTimeOn input output b.tapes 0 t prog ∧
      ¬ WithinQRControl n b Dqr ∧
      ¬ Paillier.WithinDCRControl n b Ddcr ∧
      ¬ PrimeOrderGroupFamily.WithinDDHControl schnorrGroups n b Dddh ∧
      ¬ WithinCollisionControl encParam n b finder ∧
      ¬ Encryption.WithinStageControl encBool n B adv :=
  ⟨not_computesInControlTimeOn_zero_states,
    fun h => by rw [WithinQRControl, WithinControlProfile,
                  WithinGlobalControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [Paillier.WithinDCRControl, WithinControlProfile,
                  WithinGlobalControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [PrimeOrderGroupFamily.WithinDDHControl, WithinControlProfile,
                  WithinGlobalControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [WithinCollisionControl, WithinControlProfile,
                  WithinGlobalControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun ⟨h, _⟩ => by rw [WithinControlProfile, WithinGlobalControlProfile, hB] at h
                     exact not_computesInControlTimeOn_zero_states h⟩

/-- Fixed modulus `d127` breaks finite-control `WithinQRControl` security at threshold `1 / 2` via
`factorToQR` and `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem qrControlWithin_not_indistinguishableWithin_half :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n, WithinQRControl n b
        (factorToQR fun _ _ => pure (d127.p, d127.q))) ∧
      ¬ Game.IndistinguishableWithin (qrRealGame fun _ => PMF.pure d127)
        (qrIdealGame fun _ => PMF.pure d127) WithinQRControl
        (fun _ _ => 1 / 2) := by
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun _ => (pure (d127.p, d127.q) : ProbComp (ℕ × ℕ))) :=
    (ComputableInPolyTime.const (d127.p, d127.q)).isPPTOn
  have hppt : IsPPTOn encQRInput encBool
      (fun x => factorToQR (fun _ _ => pure (d127.p, d127.q)) x.1 x.2) :=
    isPPTOn_factorToQR hF
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hppt
  refine ⟨b, hb, hw, Game.IndistinguishableWithin.not_of_lt 0 b
    (factorToQR fun _ _ => pure (d127.p, d127.q)) (hw 0) ?_⟩
  rw [advantage_qrGame_factorToQR]
  have hev : modulusFactoringGame (fun _ => (PMF.pure d127).map ModulusDesc.modulus)
      (fun _ _ => pure (d127.p, d127.q)) 0 = PMF.pure true := by
    simp [modulusFactoringGame, ModulusDesc.modulus, d127.prime_p.one_lt, d127.prime_q.one_lt]
  rw [hev]
  have hsucc : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [hsucc]
  norm_num

private example :
    ¬ QuadraticResiduosityHard fun _ => PMF.pure d127 :=
  not_quadraticResiduosityHard_of_factoringOracle
    (factorN := fun _ => (d127.p, d127.q))
    (ComputableInPolyTime.const (d127.p, d127.q)) fun _ d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    rw [hd]
    exact ⟨d127.prime_p.one_lt, d127.prime_q.one_lt, rfl⟩


end CslibFrontierTests.Crypto.ConcretePkeSuite

end ConcretePkeSuiteSection

/-! ## ChoiceOutEnc -/

section ChoiceOutEncSection

namespace CslibFrontierTests.Crypto.ChoiceOutEnc

open Cslib.Crypto.Encryption Turing.MultiTapeTM

/-- `encChoiceOut` reproduces the exact left-grouped bitstring layout of the former
`encProd (encProd encMsg encMsg) encBits` tuple encoding by `rfl`. -/
example {Msg : Type} (encMsg : Msg ↪ List Bool) (c : ChoiceOut Msg) :
    encChoiceOut encMsg c =
      encProd (encProd encMsg encMsg) encBits ((c.msg₀, c.msg₁), c.state) :=
  rfl

/-- Computable `DecidableEq` instance on `ChoiceOut` checks fieldwise equality by `decide`. -/
example :
    ({ msg₀ := false, msg₁ := true, state := [true] } : ChoiceOut Bool) ≠
      { msg₀ := false, msg₁ := true, state := [false] } := by
  decide

end CslibFrontierTests.Crypto.ChoiceOutEnc

end ChoiceOutEncSection

/-! ## WatersIBE -/

section WatersIBESection

namespace CslibFrontierTests.Crypto.WatersIBE

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Crypto.WatersIBE
open Cslib.Probability Cslib.Probability.ControlTime
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

private abbrev idLen2 : ℕ → ℕ := fun n => n + 2

private abbrev isElem7 : PrimeDesc × List Bool → Bool
  | (p, bits) => (ofBits bits < p.val) && (bits == (ofBits bits).bits)

private abbrev primeGTCM : CanonicalElemMembership biDecodablePrimePairing.GT.toFamily :=
  primeDecodableFields.toCanonicalElemMembership

private def cofactor2GTCM : CanonicalElemMembership cofactor2PairingFamily.GT.toFamily where
  isElem d w := cofactor2PairingFamily.GT.toFamily.isScalarWord d w
  isElem_iff d w := by
    rw [PrimeOrderGroupFamily.isScalarWord_eq_true_iff]
    rfl
  computableInPolyTime_isElem :=
    PrimeOrderGroupFamily.computableInPolyTime_isScalarWord
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

private abbrev d5C2 : Cofactor2OddPrime := ⟨5, by norm_num, by decide⟩

-- Concrete ZMod 7 setup scalars: a = 2, b = 3, zHead = 4, zTail = [1, 5],
-- ident = [true, false] (watersScalarHash = 5), identWrong = [false, true] (hash = 2).
private def skGood7 : List Bool :=
  packSK (biDecodablePrimePairing.G₀.encode d7 4) (biDecodablePrimePairing.G₀.encode d7 1)

-- r = 2 on wrong identity [false, true]: d1 = (2*3 + 2*2) mod 7 = 3, d2 = 2.
private def skWrong7 : List Bool :=
  packSK (biDecodablePrimePairing.G₀.encode d7 3) (biDecodablePrimePairing.G₀.encode d7 2)

-- Encryption with t = 2: a*b*t mod 7 = 5, c1 = 2, c2 = (2*5) mod 7 = 3.
-- false -> c0 = 5; true -> c0 = 6; bad plaintext 2 -> c0 = 0.
private def ctFalse7 : List Bool :=
  packCT (biDecodablePrimePairing.GT.encode d7 5) (biDecodablePrimePairing.G₁.encode d7 2)
    (biDecodablePrimePairing.G₁.encode d7 3)

private def ctTrue7 : List Bool :=
  packCT (biDecodablePrimePairing.GT.encode d7 6) (biDecodablePrimePairing.G₁.encode d7 2)
    (biDecodablePrimePairing.G₁.encode d7 3)

private def ctBadMsg7 : List Bool :=
  packCT (biDecodablePrimePairing.GT.encode d7 0) (biDecodablePrimePairing.G₁.encode d7 2)
    (biDecodablePrimePairing.G₁.encode d7 3)

private def ctWord7 : List Bool := true :: Encoding.encList encBits [ctFalse7, ctTrue7]

private theorem watersDecryptEncoded_mod7 (d1 d2 c0 c1 c2 : ZMod 7) :
    watersDecryptEncoded biDecodablePrimePairing primeGTCM (fun _ => d7) 0
      (packSK (biDecodablePrimePairing.G₀.encode d7 d1)
        (biDecodablePrimePairing.G₀.encode d7 d2))
      (packCT (biDecodablePrimePairing.GT.encode d7 c0)
        (biDecodablePrimePairing.G₁.encode d7 c1)
        (biDecodablePrimePairing.G₁.encode d7 c2)) =
      some (biDecodablePrimePairing.GT.encode d7 (c0 - d1 * c1 + d2 * c2)) := by
  have h := watersDecryptEncoded_encode biDecodablePrimePairing primeGTCM (fun _ => d7) 0
    ⟨d1, d2⟩ ⟨c0, c1, c2⟩
  dsimp only [TypedSK.encode, TypedCiphertext.encode, typedDecrypt, Option.map_some] at h
  rw [h]
  rfl

private theorem bit7_good_false :
    watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 ctFalse7 =
      some false := by
  rw [watersDecryptBit, skGood7, ctFalse7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_good_true :
    watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 ctTrue7 =
      some true := by
  rw [watersDecryptBit, skGood7, ctTrue7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_wrong_false :
    watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skWrong7 ctFalse7 =
      none := by
  rw [watersDecryptBit, skWrong7, ctFalse7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_bad_msg :
    watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 ctBadMsg7 =
      none := by
  rw [watersDecryptBit, skGood7, ctBadMsg7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

example :
    watersDecryptEncoded biDecodablePrimePairing primeGTCM (fun _ => d7) 0
      (TypedSK.encode (P := biDecodablePrimePairing.toPairingGroupFamily) (d := d7) ⟨4, 1⟩)
      (TypedCiphertext.encode (P := biDecodablePrimePairing.toPairingGroupFamily) (d := d7)
        ⟨5, 2, 3⟩) =
      some (biDecodablePrimePairing.GT.encode d7 0) := by
  rw [watersDecryptEncoded_encode, typedDecrypt]
  simp only [Option.map_some]
  rfl

example :
    watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skWrong7 ctTrue7 = none := by
  rw [watersDecryptBit, skWrong7, ctTrue7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

example :
    watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 ctWord7 =
      some [false, true] :=
  (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
    ctWord7 [false, true]).mpr
    ⟨⟨⟨4, 1⟩, rfl⟩, [ctFalse7, ctTrue7], rfl,
      List.Forall₂.cons bit7_good_false (List.Forall₂.cons bit7_good_true List.Forall₂.nil)⟩

example :
    watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 [true] =
      some [] :=
  (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
    [true] []).mpr ⟨⟨⟨4, 1⟩, rfl⟩, [], rfl, List.Forall₂.nil⟩

example :
    watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skWrong7 ctWord7 =
      none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro msg hmsg
  obtain ⟨_, cts, hct, hfa⟩ :=
    (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skWrong7
      ctWord7 msg).mp hmsg
  have hcts : cts = [ctFalse7, ctTrue7] :=
    (Encoding.encList encBits).injective (List.cons.inj hct).2.symm
  subst hcts
  cases hfa with
  | cons h0 _ => simp [bit7_wrong_false] at h0

example : watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
    (false :: Encoding.encList encBits [ctFalse7, ctTrue7]) = none := by
  decide

example : watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 [] ctWord7 =
    none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro msg hmsg
  obtain ⟨⟨skT, hsk⟩, _⟩ :=
    (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 []
      ctWord7 msg).mp hmsg
  exact packSK_ne_nil _ _ hsk.symm

example : watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
    (true :: Encoding.encList encBits [ctFalse7, []]) = none := by
  have hnil :
      watersDecryptBit biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7 [] = none := by
    simp [watersDecryptBit, watersDecryptEncoded_eq_none_of_isEmpty]
  rw [Option.eq_none_iff_forall_ne_some]
  intro msg hmsg
  obtain ⟨_, cts, hct, hfa⟩ :=
    (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
      _ msg).mp hmsg
  have hcts : cts = [ctFalse7, []] :=
    (Encoding.encList encBits).injective (List.cons.inj hct).2.symm
  subst hcts
  cases hfa with
  | cons _ hrest =>
    cases hrest with
    | cons h1 _ => simp [hnil] at h1

example : watersDecryptWord biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
    (true :: Encoding.encList encBits [ctFalse7, ctBadMsg7]) = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro msg hmsg
  obtain ⟨_, cts, hct, hfa⟩ :=
    (watersDecryptWord_eq_some_iff biDecodablePrimePairing primeGTCM (fun _ => d7) 0 skGood7
      _ msg).mp hmsg
  have hcts : cts = [ctFalse7, ctBadMsg7] :=
    (Encoding.encList encBits).injective (List.cons.inj hct).2.symm
  subst hcts
  cases hfa with
  | cons _ hrest =>
    cases hrest with
    | cons h1 _ => simp [bit7_bad_msg] at h1

/-! ### Subgroup membership, canonical `G_T`, and canonical framing regressions -/

-- Concrete positive baseline on `cofactor2PairingFamily` (`q = 5`): honest `TypedSK` and
-- `TypedCiphertext` decrypt cleanly across `watersDecryptEncoded`, `watersDecryptBit`, and
-- `watersDecryptWord`.
example :
    let P2 := cofactor2PairingFamily
    let sk5 := TypedSK.encode (P := P2.toPairingGroupFamily) (d := d5C2) ⟨(3 : ZMod 5), 1⟩
    let ct5F := TypedCiphertext.encode (P := P2.toPairingGroupFamily) (d := d5C2)
      ⟨(4 : ZMod 5), 1, 2⟩
    let ct5T := TypedCiphertext.encode (P := P2.toPairingGroupFamily) (d := d5C2)
      ⟨(3 : ZMod 5), 1, 2⟩
    watersDecryptEncoded P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5F =
        some (bitToGTWord P2.toPairingGroupFamily d5C2 false) ∧
      watersDecryptBit P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5F = some false ∧
      watersDecryptBit P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5T = some true ∧
      watersDecryptWord P2 cofactor2GTCM (fun _ => d5C2) 0 sk5
          (true :: Encoding.encList encBits [ct5F, ct5T]) = some [false, true] := by
  intro P2 sk5 ct5F ct5T
  have hp (a b : ZMod 5) : P2.pair d5C2 a b = (a * b) • P2.GT.generator d5C2 := by
    have h := P2.pair_smul_generator_smul_generator (d := d5C2) a b
    change P2.pair d5C2 (a • (1 : ZMod 5)) (b • (1 : ZMod 5)) = _ at h
    simpa only [smul_eq_mul, mul_one] using h
  have hF : watersDecryptEncoded P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5F =
      some (bitToGTWord P2.toPairingGroupFamily d5C2 false) := by
    rw [watersDecryptEncoded_encode, typedDecrypt, Option.map_some]
    dsimp only [bitToGTWord]
    congr 2
    rw [hp, hp]
    decide
  have hT : watersDecryptEncoded P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5T =
      some (bitToGTWord P2.toPairingGroupFamily d5C2 true) := by
    rw [watersDecryptEncoded_encode, typedDecrypt, Option.map_some]
    dsimp only [bitToGTWord]
    congr 2
    rw [hp, hp]
    decide
  have hbF : watersDecryptBit P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5F = some false := by
    simp [watersDecryptBit, hF]
  have hbT : watersDecryptBit P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 ct5T = some true := by
    have hne : bitToGTWord P2.toPairingGroupFamily d5C2 true ≠
        bitToGTWord P2.toPairingGroupFamily d5C2 false := by
      simp only [bitToGTWord, ↓reduceIte, Bool.false_eq_true, ne_eq,
        (P2.GT.encode_injective d5C2).eq_iff]
      exact P2.GT.generator_ne_zero d5C2
    simp [watersDecryptBit, hT, hne]
  refine ⟨hF, hbF, hbT, ?_⟩
  exact (watersDecryptWord_eq_some_iff P2 cofactor2GTCM (fun _ => d5C2) 0 sk5 _ _).mpr
    ⟨⟨⟨(3 : ZMod 5), 1⟩, rfl⟩, [ct5F, ct5T], rfl,
      List.Forall₂.cons hbF (List.Forall₂.cons hbT List.Forall₂.nil)⟩

-- Universal cofactor-2 torsion ciphertext regression: non-subgroup `(uT, uT)` is rejected across
-- `watersDecryptEncoded`, `watersDecryptBit`, and `watersDecryptWord` for all `d`, `n`, `sk`, `b`.
example (d : ℕ → Cofactor2OddPrime) (n : ℕ) (sk : List Bool) (b : Bool) :
    let P2 := cofactor2PairingFamily
    let uT := cofactor2TorsionWord (d n)
    let ct := packCT (bitToGTWord P2.toPairingGroupFamily (d n) b) uT uT
    watersDecryptEncoded P2 cofactor2GTCM d n sk ct = none ∧
      watersDecryptBit P2 cofactor2GTCM d n sk ct = none ∧
      watersDecryptWord P2 cofactor2GTCM d n sk (true :: Encoding.encList encBits [ct]) = none := by
  intro P2 uT ct
  have hEnc : watersDecryptEncoded P2 cofactor2GTCM d n sk ct = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ :=
      (watersDecryptEncoded_eq_some_iff P2 cofactor2GTCM d n sk ct out).mp hout
    have hp := (Encoding.encProd encBits (Encoding.encProd encBits encBits)).injective hct
    have hc1 : uT = P2.G₁.encode (d n) ctT.c1 := (Prod.mk.inj (Prod.mk.inj hp).2).1
    have his : P2.isElem₁ (d n, uT) = true := hc1 ▸ P2.G₁Dec.isElem_encode (d n) ctT.c1
    rw [(cofactor2TorsionWord_spec (d n)).2] at his
    cases his
  have hBit : watersDecryptBit P2 cofactor2GTCM d n sk ct = none := by
    simp [watersDecryptBit, hEnc]
  refine ⟨hEnc, hBit, ?_⟩
  rw [Option.eq_none_iff_forall_ne_some]
  intro msg hmsg
  obtain ⟨_, cts, hctEq, hfa⟩ :=
    (watersDecryptWord_eq_some_iff P2 cofactor2GTCM d n sk _ msg).mp hmsg
  have hcts : cts = [ct] := (Encoding.encList encBits).injective (List.cons.inj hctEq).2.symm
  subst hcts
  cases hfa with
  | cons h0 _ => simp [hBit] at h0

-- Universal cofactor-2 coset-shifted `c₁` and `c₂` regression: shifting either `c₁` or `c₂` out of
-- `G₁` independently causes `watersDecryptEncoded` and `watersDecryptBit` to return `none`.
example (d : ℕ → Cofactor2OddPrime) (n : ℕ) (sk c0 : List Bool) (c1 c2 : ZMod (d n).val) :
    let P2 := cofactor2PairingFamily
    let ctShift1 := packCT c0 (cofactor2ShiftedWord (d n) c1) (P2.G₁.encode (d n) c2)
    let ctShift2 := packCT c0 (P2.G₁.encode (d n) c1) (cofactor2ShiftedWord (d n) c2)
    watersDecryptEncoded P2 cofactor2GTCM d n sk ctShift1 = none ∧
      watersDecryptBit P2 cofactor2GTCM d n sk ctShift1 = none ∧
      watersDecryptEncoded P2 cofactor2GTCM d n sk ctShift2 = none ∧
      watersDecryptBit P2 cofactor2GTCM d n sk ctShift2 = none := by
  intro P2 ctShift1 ctShift2
  have hEnc1 : watersDecryptEncoded P2 cofactor2GTCM d n sk ctShift1 = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ :=
      (watersDecryptEncoded_eq_some_iff P2 cofactor2GTCM d n sk ctShift1 out).mp hout
    have hp := (Encoding.encProd encBits (Encoding.encProd encBits encBits)).injective hct
    have hc1 : cofactor2ShiftedWord (d n) c1 = P2.G₁.encode (d n) ctT.c1 :=
      (Prod.mk.inj (Prod.mk.inj hp).2).1
    have his : P2.isElem₁ (d n, cofactor2ShiftedWord (d n) c1) = true :=
      hc1 ▸ P2.G₁Dec.isElem_encode (d n) ctT.c1
    rw [(cofactor2ShiftedWord_spec (d n) c1).2] at his
    cases his
  have hEnc2 : watersDecryptEncoded P2 cofactor2GTCM d n sk ctShift2 = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ :=
      (watersDecryptEncoded_eq_some_iff P2 cofactor2GTCM d n sk ctShift2 out).mp hout
    have hp := (Encoding.encProd encBits (Encoding.encProd encBits encBits)).injective hct
    have hc2 : cofactor2ShiftedWord (d n) c2 = P2.G₁.encode (d n) ctT.c2 :=
      (Prod.mk.inj (Prod.mk.inj hp).2).2
    have his : P2.isElem₁ (d n, cofactor2ShiftedWord (d n) c2) = true :=
      hc2 ▸ P2.G₁Dec.isElem_encode (d n) ctT.c2
    rw [(cofactor2ShiftedWord_spec (d n) c2).2] at his
    cases his
  exact ⟨hEnc1, by simp [watersDecryptBit, hEnc1], hEnc2, by simp [watersDecryptBit, hEnc2]⟩

-- Universal cofactor-2 non-subgroup secret-key regression: torsion `d₁` or coset-shifted `d₂` is
-- rejected in `watersDecryptEncoded` and `watersDecryptWord` (even on empty message `[true]`).
example (d : ℕ → Cofactor2OddPrime) (n : ℕ) (d1 d2 : ZMod (d n).val) (ct : List Bool) :
    let P2 := cofactor2PairingFamily
    let skBad1 := packSK (cofactor2TorsionWord (d n)) (P2.G₀.encode (d n) d2)
    let skBad2 := packSK (P2.G₀.encode (d n) d1) (cofactor2ShiftedWord (d n) d2)
    watersDecryptEncoded P2 cofactor2GTCM d n skBad1 ct = none ∧
      watersDecryptWord P2 cofactor2GTCM d n skBad1 [true] = none ∧
      watersDecryptEncoded P2 cofactor2GTCM d n skBad2 ct = none ∧
      watersDecryptWord P2 cofactor2GTCM d n skBad2 [true] = none := by
  intro P2 skBad1 skBad2
  have hBad1 : ¬ ∃ skT : TypedSK P2.toPairingGroupFamily (d n), skBad1 = skT.encode := by
    rintro ⟨skT, hsk⟩
    have hd1 : cofactor2TorsionWord (d n) = P2.G₀.encode (d n) skT.d1 :=
      (Prod.mk.inj ((Encoding.encProd encBits encBits).injective hsk)).1
    have his : P2.isElem₀ (d n, cofactor2TorsionWord (d n)) = true :=
      hd1 ▸ P2.toDecodableG₀.isElem_encode (d n) skT.d1
    have hnot : P2.isElem₀ (d n, cofactor2TorsionWord (d n)) = false :=
      (cofactor2TorsionWord_spec (d n)).2
    rw [hnot] at his
    cases his
  have hBad2 : ¬ ∃ skT : TypedSK P2.toPairingGroupFamily (d n), skBad2 = skT.encode := by
    rintro ⟨skT, hsk⟩
    have hd2 : cofactor2ShiftedWord (d n) d2 = P2.G₀.encode (d n) skT.d2 :=
      (Prod.mk.inj ((Encoding.encProd encBits encBits).injective hsk)).2
    have his : P2.isElem₀ (d n, cofactor2ShiftedWord (d n) d2) = true :=
      hd2 ▸ P2.toDecodableG₀.isElem_encode (d n) skT.d2
    have hnot : P2.isElem₀ (d n, cofactor2ShiftedWord (d n) d2) = false :=
      (cofactor2ShiftedWord_spec (d n) d2).2
    rw [hnot] at his
    cases his
  have hRej (sk : List Bool)
      (hno : ¬ ∃ skT : TypedSK P2.toPairingGroupFamily (d n), sk = skT.encode) :
      watersDecryptEncoded P2 cofactor2GTCM d n sk ct = none ∧
        watersDecryptWord P2 cofactor2GTCM d n sk [true] = none := by
    constructor
    · rw [Option.eq_none_iff_forall_ne_some]
      intro out hout
      obtain ⟨skT, _, hsk, _⟩ :=
        (watersDecryptEncoded_eq_some_iff P2 cofactor2GTCM d n sk ct out).mp hout
      exact hno ⟨skT, hsk⟩
    · rw [Option.eq_none_iff_forall_ne_some]
      intro msg hmsg
      exact hno ((watersDecryptWord_eq_some_iff P2 cofactor2GTCM d n sk [true] msg).mp hmsg).1
  exact ⟨(hRej skBad1 hBad1).1, (hRej skBad1 hBad1).2,
    (hRej skBad2 hBad2).1, (hRej skBad2 hBad2).2⟩

-- Universal non-canonical `packCT` and `packSK` framing regression across every
-- `BiDecodablePairingGroupFamily`: `[true]` and `[false]` fail `packCT` framing, and `[true]`
-- fails `packSK` framing (including on the empty-message ciphertext `[true]`).
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    watersDecryptEncoded P cm d n sk [true] = none ∧
      watersDecryptEncoded P cm d n sk [false] = none ∧
      watersDecryptBit P cm d n sk [true] = none ∧
      watersDecryptBit P cm d n sk [false] = none ∧
      watersDecryptEncoded P cm d n [true] ct = none ∧
      watersDecryptWord P cm d n [true] [true] = none := by
  have hctNe (w : List Bool) (hlen : w.length < 2) :
      ¬ ∃ ctT : TypedCiphertext P.toPairingGroupFamily (d n), w = ctT.encode := by
    rintro ⟨ctT, hw⟩
    have hL := congrArg List.length hw
    simp only [TypedCiphertext.encode, packCT, length_encProd] at hL
    omega
  have hskTrue : ¬ ∃ skT : TypedSK P.toPairingGroupFamily (d n), [true] = skT.encode := by
    rintro ⟨skT, hsk⟩
    have hL := congrArg List.length hsk
    simp only [TypedSK.encode, packSK, length_encProd, encBits_apply, List.length_singleton] at hL
    have h0 : (P.G₀.encode (d n) skT.d1).length = 0 := by omega
    have h1 : (P.G₀.encode (d n) skT.d2).length = 0 := by omega
    simp only [TypedSK.encode, packSK, List.length_eq_zero_iff.mp h0,
      List.length_eq_zero_iff.mp h1] at hsk
    exact absurd hsk (by decide)
  have hT : watersDecryptEncoded P cm d n sk [true] = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ := (watersDecryptEncoded_eq_some_iff P cm d n sk [true] out).mp hout
    exact hctNe [true] (by decide) ⟨ctT, hct⟩
  have hF : watersDecryptEncoded P cm d n sk [false] = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ := (watersDecryptEncoded_eq_some_iff P cm d n sk [false] out).mp hout
    exact hctNe [false] (by decide) ⟨ctT, hct⟩
  refine ⟨hT, hF, by simp [watersDecryptBit, hT], by simp [watersDecryptBit, hF], ?_, ?_⟩
  · rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨skT, _, hsk, _⟩ := (watersDecryptEncoded_eq_some_iff P cm d n [true] ct out).mp hout
    exact hskTrue ⟨skT, hsk⟩
  · rw [Option.eq_none_iff_forall_ne_some]
    intro msg hmsg
    exact hskTrue ((watersDecryptWord_eq_some_iff P cm d n [true] [true] msg).mp hmsg).1

-- Universal non-canonical `encList` framing regression in `watersDecryptWord`: `[true, true]`
-- and delimiter-dropped or delimiter-flipped encodings of any non-empty ciphertext `c` are
-- rejected across every `BiDecodablePairingGroupFamily`.
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (d : ℕ → P.G₀.Desc) (n : ℕ) (sk c : List Bool) :
    let payload := c.flatMap fun b => [true, b]
    watersDecryptWord P cm d n sk [true, true] = none ∧
      (c ≠ [] → watersDecryptWord P cm d n sk (true :: payload) = none) ∧
      watersDecryptWord P cm d n sk (true :: (payload ++ [true])) = none := by
  intro payload
  have hDelEven : ∀ x : List Bool, (delimit (encBits x))[2 * x.length]? = some false := by
    intro x
    induction x with
    | nil => rfl
    | cons b bs ih =>
      have hidx : 2 * (b :: bs).length = 2 * bs.length + 2 := by
        rw [List.length_cons]
        omega
      rw [hidx]
      exact ih
  have hEncEvenFalse : ∀ (x : List Bool) (xs : List (List Bool)),
      (Encoding.encList encBits (x :: xs))[2 * x.length]? = some false := by
    intro x xs
    rw [Encoding.encList_cons]
    have hlt : 2 * x.length < (delimit (encBits x)).length := by
      simp only [length_delimit, encBits_apply]
      omega
    rw [List.getElem?_append_left hlt]
    exact hDelEven x
  have hNoEvenFalse (rest : List Bool) (hne : rest ≠ [])
      (heven : ∀ k, rest[2 * k]? ≠ some false) :
      watersDecryptWord P cm d n sk (true :: rest) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro msg hmsg
    obtain ⟨_, cts, hct, _⟩ := (watersDecryptWord_eq_some_iff P cm d n sk _ msg).mp hmsg
    have hrest : rest = Encoding.encList encBits cts := (List.cons.inj hct).2
    cases cts with
    | nil => exact hne hrest
    | cons x xs => exact heven x.length (hrest ▸ hEncEvenFalse x xs)
  have hPayEven : ∀ (xs : List Bool) (tail : List Bool) (ht : ∀ k, tail[2 * k]? ≠ some false)
      (k : ℕ), ((xs.flatMap fun b => [true, b]) ++ tail)[2 * k]? ≠ some false := by
    intro xs tail ht
    induction xs with
    | nil => exact ht
    | cons b bs ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.getElem?_cons_succ] using ih k
  refine ⟨hNoEvenFalse [true] (by decide) fun k => by cases k <;> simp,
    fun hc => hNoEvenFalse payload (by
      cases c with
      | nil => exact absurd rfl hc
      | cons _ _ => simp [payload])
      (by simpa only [List.append_nil] using hPayEven c [] (fun k => by simp)),
    hNoEvenFalse (payload ++ [true]) (by simp)
      (hPayEven c [true] (fun k => by cases k <;> simp))⟩

-- Concrete `ZMod 7` non-canonical ciphertext component guard isolation: trailing-zero and
-- unreduced (`≥ 7`) `c₀` (`G_T`) and `c₁`/`c₂` (`G₁`) words fail closed independently.
example :
    let P := biDecodablePrimePairing
    let c0Trail := biDecodablePrimePairing.GT.encode d7 5 ++ [false]
    let c0Over := (12 : ℕ).bits
    let ctBadC0Trail := packCT c0Trail (P.G₁.encode d7 2) (P.G₁.encode d7 3)
    let ctBadC0Over := packCT c0Over (P.G₁.encode d7 2) (P.G₁.encode d7 3)
    let ctBadC1 := packCT (P.GT.encode d7 5) (9 : ℕ).bits (P.G₁.encode d7 3)
    let ctBadC2 := packCT (P.GT.encode d7 5) (P.G₁.encode d7 2) (P.G₁.encode d7 3 ++ [false])
    watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skGood7 ctBadC0Trail = none ∧
      watersDecryptBit P primeGTCM (fun _ => d7) 0 skGood7 ctBadC0Trail = none ∧
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skGood7 ctBadC0Over = none ∧
      watersDecryptBit P primeGTCM (fun _ => d7) 0 skGood7 ctBadC0Over = none ∧
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skGood7 ctBadC1 = none ∧
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skGood7 ctBadC2 = none := by
  intro P c0Trail c0Over ctBadC0Trail ctBadC0Over ctBadC1 ctBadC2
  have hBadCT (w0 w1 w2 : List Bool)
      (hbad : primeGTCM.isElem d7 w0 = false ∨ P.isElem₁ (d7, w1) = false ∨
        P.isElem₁ (d7, w2) = false) :
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skGood7 (packCT w0 w1 w2) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro out hout
    obtain ⟨_, ctT, _, hct, _⟩ :=
      (watersDecryptEncoded_eq_some_iff P primeGTCM (fun _ => d7) 0 skGood7 _ out).mp hout
    rcases Prod.mk.inj
      ((Encoding.encProd encBits (Encoding.encProd encBits encBits)).injective hct) with
      ⟨h0, hp12⟩
    rcases Prod.mk.inj hp12 with ⟨h1, h2⟩
    rcases hbad with hbad | hbad | hbad
    · have he : primeGTCM.isElem d7 w0 = true := by
        rw [h0]
        exact primeGTCM.isElem_encode d7 ctT.c0
      exact Bool.noConfusion (he.symm.trans hbad)
    · have he : P.isElem₁ (d7, w1) = true := by
        rw [h1]
        exact P.G₁Dec.isElem_encode d7 ctT.c1
      exact Bool.noConfusion (he.symm.trans hbad)
    · have he : P.isElem₁ (d7, w2) = true := by
        rw [h2]
        exact P.G₁Dec.isElem_encode d7 ctT.c2
      exact Bool.noConfusion (he.symm.trans hbad)
  have hC0Trail := hBadCT c0Trail (P.G₁.encode d7 2) (P.G₁.encode d7 3) (Or.inl (by decide))
  have hC0Over := hBadCT c0Over (P.G₁.encode d7 2) (P.G₁.encode d7 3) (Or.inl (by decide))
  have hC1 := hBadCT (P.GT.encode d7 5) (9 : ℕ).bits (P.G₁.encode d7 3)
    (Or.inr (Or.inl (by decide)))
  have hC2 := hBadCT (P.GT.encode d7 5) (P.G₁.encode d7 2) (P.G₁.encode d7 3 ++ [false])
    (Or.inr (Or.inr (by decide)))
  exact ⟨hC0Trail, by simp [watersDecryptBit, ctBadC0Trail, hC0Trail], hC0Over,
    by simp [watersDecryptBit, ctBadC0Over, hC0Over], hC1, hC2⟩

-- Concrete `ZMod 7` non-canonical secret-key guard isolation: unreduced (`≥ 7`) `d₁` and
-- trailing-zero `d₂` words fail closed in `watersDecryptEncoded` and `watersDecryptWord`.
example :
    let P := biDecodablePrimePairing
    let skBadD1 := packSK (11 : ℕ).bits (P.G₀.encode d7 1)
    let skBadD2 := packSK (P.G₀.encode d7 4) (P.G₀.encode d7 1 ++ [false])
    watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skBadD1 ctFalse7 = none ∧
      watersDecryptWord P primeGTCM (fun _ => d7) 0 skBadD1 [true] = none ∧
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 skBadD2 ctFalse7 = none ∧
      watersDecryptWord P primeGTCM (fun _ => d7) 0 skBadD2 [true] = none := by
  intro P skBadD1 skBadD2
  have hBadSK (w1 w2 : List Bool)
      (hbad : P.isElem₀ (d7, w1) = false ∨ P.isElem₀ (d7, w2) = false) :
      watersDecryptEncoded P primeGTCM (fun _ => d7) 0 (packSK w1 w2) ctFalse7 = none ∧
        watersDecryptWord P primeGTCM (fun _ => d7) 0 (packSK w1 w2) [true] = none := by
    have hno : ¬ ∃ skT : TypedSK P.toPairingGroupFamily d7, packSK w1 w2 = skT.encode := by
      rintro ⟨skT, hsk⟩
      rcases Prod.mk.inj ((Encoding.encProd encBits encBits).injective hsk) with ⟨h1, h2⟩
      rcases hbad with hbad | hbad
      · have he : P.isElem₀ (d7, w1) = true := by
          rw [h1]
          exact P.toDecodableG₀.isElem_encode d7 skT.d1
        exact Bool.noConfusion (he.symm.trans hbad)
      · have he : P.isElem₀ (d7, w2) = true := by
          rw [h2]
          exact P.toDecodableG₀.isElem_encode d7 skT.d2
        exact Bool.noConfusion (he.symm.trans hbad)
    constructor
    · rw [Option.eq_none_iff_forall_ne_some]
      intro out hout
      obtain ⟨skT, _, hsk, _⟩ :=
        (watersDecryptEncoded_eq_some_iff P primeGTCM (fun _ => d7) 0 _ _ out).mp hout
      exact hno ⟨skT, hsk⟩
    · rw [Option.eq_none_iff_forall_ne_some]
      intro msg hmsg
      exact hno ((watersDecryptWord_eq_some_iff P primeGTCM (fun _ => d7) 0 _ _ msg).mp hmsg).1
  obtain ⟨hD1E, hD1W⟩ := hBadSK (11 : ℕ).bits (P.G₀.encode d7 1) (Or.inl (by decide))
  obtain ⟨hD2E, hD2W⟩ := hBadSK (P.G₀.encode d7 4) (P.G₀.encode d7 1 ++ [false])
    (Or.inr (by decide))
  exact ⟨hD1E, hD1W, hD2E, hD2W⟩

example : watersValidWord idLen2 0 [] ([true], [false]) ([true], [false]) = false := by
  decide

example : watersValidWord idLen2 0 [] ([true, false], [false])
    ([true, false], [false, true]) = false := by
  decide

example : watersValidEncoded primePairing (fun _ => d7) idLen2 isElem7 0 []
    ([true, false], Nat.bits 7) ([true, false], Nat.bits 1) = false := by
  decide

example : watersKeyGen primePairing (fun _ => d7) idLen2 0 [] [true] = pure [] := by
  simp [watersKeyGen]

example : watersEncryptWord primePairing (fun _ => d7) idLen2 0 [] [true] [false, true] =
    pure [] := by
  simp [watersEncryptWord]

/-! ### Concrete `(t, q, ε)` regimes, finite-control DBDH, and `0`-query refutations -/

private def decodeG1ExpPrime : PrimeDesc × List Bool → ℕ :=
  fun (_, bits) => Decoder.nat.decode bits

private theorem decodeG1ExpPrime_correct (dn : PrimeDesc)
    (s : ZMod (biDecodablePrimePairing.G₀.order dn)) :
    (decodeG1ExpPrime (dn,
      biDecodablePrimePairing.G₁.encode dn (s • biDecodablePrimePairing.G₁.generator dn)) :
        ZMod (biDecodablePrimePairing.G₀.order dn)) = s := by
  have : NeZero dn.val := ⟨dn.property.ne_zero⟩
  simp only [decodeG1ExpPrime, biDecodablePrimePairing, primeDecodablePairing,
    primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, smul_eq_mul, mul_one]
  change (Decoder.nat.decode (encNat s.val) : ZMod dn.val) = s
  rw [Decoder.nat.decode_enc, ZMod.natCast_zmod_val]

private theorem computableInPolyTime_decodeG1ExpPrime :
    ComputableInPolyTime decodeG1ExpPrime
      (encProd biDecodablePrimePairing.G₀.encDesc encBits) encNat :=
  Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_constD7 :
    ComputableInPolyTime (fun _ : ℕ => d7) encUnary biDecodablePrimePairing.G₀.encDesc :=
  ComputableInPolyTime.const d7

private theorem computableInPolyTime_idLen2 :
    ComputableInPolyTime idLen2 encUnary encUnary :=
  ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 2)

-- Non-vacuous `< 1` regime witnesses for the encoded, single-bit, and word concrete bounds.
example : watersEncodedConcreteError 1 2 0 1 7 < 1 :=
  watersEncodedConcreteError_lt_one (by decide) (by decide)

example : watersEncodedConcreteBound 1 2 0 1 7 (1 / 64) < 1 := by
  have h1 : Probability.dyadicSize 1 = 2 := by decide
  have h2 : Probability.dyadicSize 2 = 4 := by decide
  exact watersEncodedConcreteBound_lt_one (by rw [h1, h2]; norm_num) (by decide) (by decide)

example : watersWordConcreteBound 1 1 4 0 1 9 (1 / 256) < 1 := by
  have h1 : Probability.dyadicSize 1 = 2 := by decide
  have h4 : Probability.dyadicSize 4 = 8 := by decide
  exact watersWordConcreteBound_lt_one (by rw [h1, h4]; norm_num) (by decide) (by decide)

-- Finite-control `WithinDBDHControl` non-vacuity and existential distinguisher extraction on
-- `biDecodablePrimePairing` / `d7`.
example (n : ℕ) (b : ControlProfile) (hb : b.states = 0)
    (D : biDecodablePrimePairing.toPairingGroupFamily.DBDHDistinguisher) :
    ¬ WithinDBDHControl biDecodablePrimePairing.toPairingGroupFamily n b D := fun h => by
  rw [WithinDBDHControl, WithinControlProfile, WithinGlobalControlProfile, hb] at h
  exact not_computesInControlTimeOn_zero_states h

example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n bit, WithinDBDHControl biDecodablePrimePairing.toPairingGroupFamily n B
        (watersDBDHDistinguisher biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7) idLen2
          (fun _ => 2) (fun p => (primeDecode p.1 p.2).isSome)
          (watersWordZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
            (fun _ => d7) idLen2 decodeG1ExpPrime)
          bit) :=
  exists_withinDBDHControl_watersDBDHDistinguisher biDecodablePrimePairing.toPairingGroupFamily
    computableInPolyTime_constD7 computableInPolyTime_idLen2 (ComputableInPolyTime.const 2)
    computableInPolyTime_primeIsElem
    (isPPT_watersWordZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
      computableInPolyTime_constD7 computableInPolyTime_idLen2
      computableInPolyTime_decodeG1ExpPrime)

-- Exact advantage `1` and concrete/asymptotic `0`-query refutations across encoded, single-bit,
-- and word Waters IBE on `biDecodablePrimePairing` / `d7`.
example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn
        (watersValidEncoded biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7) idLen2
          (fun p => (primeDecode p.1 p.2).isSome))
        (watersEncodedIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2
          (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn false)
          (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn true)
          decodeG1ExpPrime).toPrivate
        false n))
      (ProbComp.eval (Encryption.privateIBEGameOn
        (watersValidEncoded biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7) idLen2
          (fun p => (primeDecode p.1 p.2).isSome))
        (watersEncodedIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2
          (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn false)
          (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn true)
          decodeG1ExpPrime).toPrivate
        true n)) = 1 :=
  advantage_watersZeroQueryDLogAdversary_eq_one biDecodablePrimePairing primeGTCM (fun _ => d7)
    idLen2 (fun p => (primeDecode p.1 p.2).isSome)
    (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn false)
    (fun dn => bitToGTWord biDecodablePrimePairing.toPairingGroupFamily dn true)
    n (decodeG1ExpPrime_correct d7)
    ⟨by
      dsimp only [bitToGTWord, biDecodablePrimePairing, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self]
      decide,
      by
      dsimp only [bitToGTWord, biDecodablePrimePairing, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self]
      decide⟩
    ⟨0, biDecodablePrimePairing.GT.generator d7,
      (biDecodablePrimePairing.GT.generator_ne_zero d7).symm, rfl, rfl⟩

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValid idLen2)
        (watersBitIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersBitZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2 decodeG1ExpPrime).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValid idLen2)
        (watersBitIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersBitZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2 decodeG1ExpPrime).toPrivate true n)) = 1 :=
  advantage_watersBitZeroQueryDLogAdversary_eq_one biDecodablePrimePairing primeGTCM (fun _ => d7)
    idLen2 n (decodeG1ExpPrime_correct d7)

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord idLen2)
        (watersWordIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersWordZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2 decodeG1ExpPrime).toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord idLen2)
        (watersWordIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
        (watersWordZeroQueryDLogAdversary biDecodablePrimePairing.toPairingGroupFamily
          (fun _ => d7) idLen2 decodeG1ExpPrime).toPrivate true n)) = 1 :=
  advantage_watersWordZeroQueryDLogAdversary_eq_one biDecodablePrimePairing primeGTCM (fun _ => d7)
    idLen2 n (decodeG1ExpPrime_correct d7)

example :
    ¬ Game.IndistinguishableWithin
      (fun (A : Encryption.IBEAdversaryOf (List Bool)) k =>
        ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord idLen2)
          (watersWordIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
          A.toPrivate false k))
      (fun (A : Encryption.IBEAdversaryOf (List Bool)) k =>
        ProbComp.eval (Encryption.privateIBEGameOn (watersValidWord idLen2)
          (watersWordIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2)
          A.toPrivate true k))
      (fun k (q : ℕ) (A : Encryption.IBEAdversaryOf (List Bool)) =>
        ∀ mpk st ct, (A.choose k mpk).IsQueryBounded q ∧ (A.guess k st ct).IsQueryBounded q)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_watersWordIBE_indistinguishableWithin_of_zeroQueryDLog biDecodablePrimePairing primeGTCM
    (fun _ => d7) idLen2 (decodeG1ExpPrime_correct d7) (n := 0) (r := 0)
    (fun mpk st ct => isQueryBounded_watersWordZeroQueryDLogAdversary
      biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7) idLen2 decodeG1ExpPrime
      0 mpk st ct)
    (by norm_num)

example :
    ¬ Encryption.IBESemanticOn
      (watersValidEncoded biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7) idLen2
        (fun p => (primeDecode p.1 p.2).isSome))
      encBits (watersEncodedIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2) :=
  not_ibeSemanticOn_watersEncodedIBE_of_zeroQueryDLog biDecodablePrimePairing primeGTCM
    (fun p => (primeDecode p.1 p.2).isSome) computableInPolyTime_constD7
    computableInPolyTime_idLen2
    (computableInPolyTime_bitToGTWord biDecodablePrimePairing.toPairingGroupFamily |>.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const false)))
    (computableInPolyTime_bitToGTWord biDecodablePrimePairing.toPairingGroupFamily |>.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const true)))
    computableInPolyTime_decodeG1ExpPrime (fun _ => decodeG1ExpPrime_correct d7)
    (fun _ => ⟨by
      dsimp only [Function.comp_def, bitToGTWord, biDecodablePrimePairing, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self]
      decide,
      by
      dsimp only [Function.comp_def, bitToGTWord, biDecodablePrimePairing, primeDecodablePairing,
        primeDecodableFields, primeFields, PrimeOrderGroupFamily.self]
      decide⟩)
    (fun _ => ⟨0, biDecodablePrimePairing.GT.generator d7,
      (biDecodablePrimePairing.GT.generator_ne_zero d7).symm, rfl, rfl⟩)

example :
    ¬ Encryption.IBESemanticOn (watersValid idLen2) encBool
      (watersBitIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2) :=
  not_ibeSemanticOn_watersBitIBE_of_zeroQueryDLog biDecodablePrimePairing primeGTCM
    computableInPolyTime_constD7 computableInPolyTime_idLen2
    computableInPolyTime_decodeG1ExpPrime (fun _ => decodeG1ExpPrime_correct d7)

example :
    ¬ Encryption.IBESemanticOn (watersValidWord idLen2) encBits
      (watersWordIBE biDecodablePrimePairing primeGTCM (fun _ => d7) idLen2) :=
  not_ibeSemanticOn_watersWordIBE_of_zeroQueryDLog biDecodablePrimePairing primeGTCM
    computableInPolyTime_constD7 computableInPolyTime_idLen2
    computableInPolyTime_decodeG1ExpPrime (fun _ => decodeG1ExpPrime_correct d7)

end CslibFrontierTests.Crypto.WatersIBE

end WatersIBESection
