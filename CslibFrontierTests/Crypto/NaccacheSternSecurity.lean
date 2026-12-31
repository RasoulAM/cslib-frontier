/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.HigherResiduosity.Concrete
import CslibFrontier.Crypto.Computational.NaccacheStern.Security
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Non-Vacuity Tests for Naccache–Stern and `HigherResiduosityHard`

Consolidates executable CRT decryption, homomorphic wraparound, negative key boundaries, and
`HigherResiduosityHard` non-vacuity (`not_higherResiduosityHard_const`) for `NaccacheStern` and
`HigherResiduosity`.
-/

namespace CslibFrontierTests.Crypto.NaccacheSternSecurity

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Probability Turing.MultiTapeTM

/-! ### 1. Executable 2-prime (`N = 77`) and 3-prime (`N = 713`) checks and negative boundaries -/

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let r₁ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₂ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 5 (by decide)
    ValidKey 7 11 2 ![3, 5] g ∧
    msgModulus ![3, 5] = 15 ∧
    (∀ m : Fin 15, dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g m.val r₁) = some m.val) ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 9 r₂) = some 5 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ ^ 4) = some 14 ∧
    (enc 7 11 ![3, 5] g 0 r₁) ^ 4 = 1 ∧
    (enc 7 11 ![3, 5] g 7 r₁) ^ 4 ≠ 1 ∧
    (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 4 r₂) ^ 4 = 1 := by
  decide +kernel

example :
    let g : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₁ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 5 (by decide)
    let r₂ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 7 (by decide)
    ValidKey 23 31 3 ![3, 5, 11] g ∧
    msgModulus ![3, 5, 11] = 165 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 101 r₁) = some 101 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 100 r₁ * enc 23 31 ![3, 5, 11] g 82 r₂) =
      some 17 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 50 r₁ ^ 4) = some 35 := by
  decide +kernel

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let gBad : (ZMod (7 * 11))ˣ := g ^ 3
    let r : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 15 r) = some 0 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 19 r) = some 4 ∧
    ¬ ValidKey 7 11 2 ![3, 5] gBad ∧
    dec 7 11 ![3, 5] gBad (enc 7 11 ![3, 5] gBad 5 r) = some 0 ∧
    (∀ u : (ZMod (7 * 13))ˣ, ¬ ValidKey 7 13 1 ![3] u) ∧
    ¬ ValidKey 7 11 2 ![3, 3] g ∧
    dec 7 11 ![3, 3] g (enc 7 11 ![3, 3] g 1 r) = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel⟩
  intro u
  exact not_validKey_of_dvd_both (p := 7) (q := 13) (k := 1) (s := ![3]) (g := u) 0
    (by decide) (by decide)

/-! ### 2. `HigherResiduosityHard` non-vacuity (`desc77`) -/

private theorem coprime_2_77 : Nat.Coprime 2 (7 * 11) := by decide

private theorem validKey_77 :
    ValidKey 7 11 [3, 5].length (listFactors [3, 5]) (ZMod.unitOfCoprime 2 coprime_2_77) := by
  decide

private def desc77 : KeyDesc where
  p := 7
  q := 11
  s := [3, 5]
  gVal := 2
  g_lt := by decide
  g_coprime := coprime_2_77
  validKey := validKey_77

/-- Non-vacuity of `HigherResiduosityHard`: any fixed key descriptor with `1 < d.sigma` fails
`HigherResiduosityHard`. -/
private theorem not_higherResiduosityHard_const (d : KeyDesc) (hσ : 1 < d.sigma) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro hhr
  have hfac : ModulusFactoringHard (fun _ => PMF.pure d.modulus) := by
    refine (hhr.modulusFactoringHard ?_).congr fun n => by simp
    exact Filter.Eventually.of_forall fun _ d' hd' => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd'
      subst hd'
      exact hσ
  have hneg := hfac (fun _ _ => pure (d.p, d.q)) (ComputableInPolyTime.const _).isPPTOn
  have hsucc : ∀ n, Game.succProbability
      (modulusFactoringGame (fun _ => PMF.pure d.modulus) (fun _ _ => pure (d.p, d.q)) n) =
      1 := fun n => by
    have hk := d.validKey
    simp [modulusFactoringGame, Game.succProbability, hk.p_prime.one_lt, hk.q_prime.one_lt]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

example : ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) :=
  not_higherResiduosityHard_const desc77 (by decide)

/-! ### 3. Word-level message-admissibility boundary (`desc77`) -/

example :
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 0 14 = true ∧
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 15 0 = false ∧
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 0 15 = false := by
  simp only [validMessages, isValidNaccacheSternPK_encPK, Bool.true_and, pkSigma_encPK]
  decide

/-! ### 3a. Canonical ciphertext, public-key, message-range, and unit-sampling regressions -/

-- Universal rejection of modular-shifted (`c + k * N`), trailing-`false`-padded (`ct ++ [false]`),
-- and non-coprime (`0`, `d.p`, `d.q`) ciphertexts in `decryptDesc`.
example (d : KeyDesc) (c k : ℕ) (hk : 1 ≤ k) :
    decryptDesc d (encNat (c + k * d.modulus)) = none ∧
    decryptDesc d (encNat c ++ [false]) = none ∧
    decryptDesc d (encNat 0) = none ∧
    decryptDesc d (encNat d.p) = none ∧
    decryptDesc d (encNat d.q) = none := by
  have hN1 : 1 < d.modulus := d.one_lt_modulus
  have hp1 : 1 < d.p := d.validKey.p_prime.one_lt
  have hq1 : 1 < d.q := d.validKey.q_prime.one_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine decryptDesc_eq_none_of_not_canonical d (Or.inr (Or.inl ?_))
    rw [ofBits_encNat]
    nlinarith
  · refine decryptDesc_eq_none_of_not_canonical d (Or.inl fun h => ?_)
    have hpad : ofBits (encNat c ++ [false]) = c := by
      simp only [ofBits, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.bit_false,
        mul_zero]
      exact ofBits_encNat c
    rw [hpad] at h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hl
    omega
  · refine decryptDesc_eq_none_of_not_canonical d (Or.inr (Or.inr ?_))
    rw [ofBits_encNat, Nat.coprime_zero_left]
    omega
  · refine decryptDesc_eq_none_of_not_canonical d (Or.inr (Or.inr ?_))
    rw [ofBits_encNat, Nat.Coprime, Nat.gcd_eq_left ⟨d.q, rfl⟩]
    omega
  · refine decryptDesc_eq_none_of_not_canonical d (Or.inr (Or.inr ?_))
    rw [ofBits_encNat, Nat.Coprime, Nat.gcd_eq_left ⟨d.p, mul_comm d.p d.q⟩]
    omega

-- Concrete `desc77` discrimination of each `decryptDesc` guard independently (honest canonical
-- round-trip vs range-only shift, canonical-encoding-only trailing `false`, and coprimality-only
-- `0`, `7`, `11`).
example :
    let ct := encNat (ciphertext desc77.modulus desc77.sigma desc77.gVal 9 2)
    decryptDesc desc77 ct = some 9 ∧
    decryptDesc desc77 (encNat (ofBits ct + desc77.modulus)) = none ∧
    decryptDesc desc77 (ct ++ [false]) = none ∧
    decryptDesc desc77 (encNat 0) = none ∧
    decryptDesc desc77 (encNat 7) = none ∧
    decryptDesc desc77 (encNat 11) = none := by
  decide +kernel

-- Concrete discrimination of each `isValidNaccacheSternPK` guard independently (canonical framing,
-- `2 < N`, `0 < σ`, `σ < N`, `gVal < N`, `Nat.gcd gVal N = 1` at `gVal = 7` and `gVal = 0`, and
-- malformed words).
example (n m m₀ m₁ : ℕ) :
    let pk77 := encPK (desc77.modulus, desc77.sigma, desc77.gVal)
    isValidNaccacheSternPK pk77 = true ∧
    isValidNaccacheSternPK (pk77 ++ [false]) = false ∧
    validMessages n (pk77 ++ [false]) 0 14 = false ∧
    encrypt n (pk77 ++ [false]) m = pure [] ∧
    isValidNaccacheSternPK (encPK (2, 1, 1)) = false ∧
    isValidNaccacheSternPK (encPK (77, 0, 2)) = false ∧
    isValidNaccacheSternPK (encPK (77, 77, 2)) = false ∧
    isValidNaccacheSternPK (encPK (77, 15, 0)) = false ∧
    isValidNaccacheSternPK (encPK (77, 15, 79)) = false ∧
    isValidNaccacheSternPK (encPK (77, 15, 7)) = false ∧
    (∀ pk ∈ ([[], [true], [false], [false, false]] : List (List Bool)),
      isValidNaccacheSternPK pk = false ∧
      validMessages n pk m₀ m₁ = false ∧
      encrypt n pk m = pure []) := by
  intro pk77
  have hpad : isValidNaccacheSternPK (pk77 ++ [false]) = false := by decide
  refine ⟨isValidNaccacheSternPK_encPK desc77, hpad, by simp [validMessages, hpad],
    encrypt_eq_pure_nil_of_invalid n (Or.inl hpad), by decide, by decide, by decide, by decide,
    by decide, by decide, fun pk hpk => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
  rcases hpk with rfl | rfl | rfl | rfl
  · have h : isValidNaccacheSternPK [] = false := by decide
    exact ⟨h, by simp [validMessages, h], encrypt_eq_pure_nil_of_invalid n (Or.inl h)⟩
  · have h : isValidNaccacheSternPK [true] = false := by decide
    exact ⟨h, by simp [validMessages, h], encrypt_eq_pure_nil_of_invalid n (Or.inl h)⟩
  · have h : isValidNaccacheSternPK [false] = false := by decide
    exact ⟨h, by simp [validMessages, h], encrypt_eq_pure_nil_of_invalid n (Or.inl h)⟩
  · have h : isValidNaccacheSternPK [false, false] = false := by decide
    exact ⟨h, by simp [validMessages, h], encrypt_eq_pure_nil_of_invalid n (Or.inl h)⟩

-- Universal rejection of out-of-range message overflow `m + k * d.sigma` (`k ≥ 1`): `encrypt`
-- fails closed to `pure []` and every ciphertext in support decrypts to `none`.
example (d : KeyDesc) (n : ℕ) {m k : ℕ} (hm : m < d.sigma) (hk : 1 ≤ k) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal))
      (m + k * d.sigma))).support) :
    encrypt n (encPK (d.modulus, d.sigma, d.gVal)) (m + k * d.sigma) = pure [] ∧
    ct = [] ∧ decryptDesc d ct = none := by
  have hsig_pos : 0 < d.sigma := lt_of_le_of_lt (Nat.zero_le m) hm
  have hge : pkSigma (encPK (d.modulus, d.sigma, d.gVal)) ≤ m + k * d.sigma := by
    rw [pkSigma_encPK]
    nlinarith
  have henc := encrypt_eq_pure_nil_of_invalid n (Or.inr hge)
  rw [henc, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
  subst hct
  refine ⟨henc, rfl, decryptDesc_eq_none_of_not_canonical d (Or.inr (Or.inr ?_))⟩
  rw [show ofBits [] = 0 from rfl, Nat.coprime_zero_left]
  exact Nat.ne_of_gt d.one_lt_modulus

-- Universal exclusion of `{0, 1, d.p, d.q}` from `sampleNontrivialUnit` support, plus concrete
-- `isValidNontrivialUnit` checks on `desc77` and non-deterministic encryption exclusion of
-- `encNat (powMod d₀.modulus d₀.gVal 0)` on `KeyDesc.trivialOneSigma`.
example (d : KeyDesc) (n : ℕ) :
    (∀ r ∈ ([0, 1, d.p, d.q] : List ℕ),
      isValidNontrivialUnit d.modulus r = false ∧
      some r ∉ (ProbComp.eval (sampleNontrivialUnit n d.modulus)).support) ∧
    isValidNontrivialUnit desc77.modulus 2 = true ∧
    isValidNontrivialUnit desc77.modulus 76 = true ∧
    isValidNontrivialUnit desc77.modulus 77 = false ∧
    let d₀ := KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)
    encNat (powMod d₀.modulus d₀.gVal 0) ∉
      (ProbComp.eval (encrypt n (encPK (d₀.modulus, d₀.sigma, d₀.gVal)) 0)).support := by
  have hmem : ∀ r ∈ ([0, 1, d.p, d.q] : List ℕ), isValidNontrivialUnit d.modulus r = false := by
    have hp1 : 1 < d.p := d.validKey.p_prime.one_lt
    have hq1 : 1 < d.q := d.validKey.q_prime.one_lt
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [isValidNontrivialUnit]
    · simp [isValidNontrivialUnit]
    · simp only [isValidNontrivialUnit, decide_eq_false_iff_not]
      intro h
      have hgcd : Nat.gcd d.p d.modulus = d.p := Nat.gcd_eq_left ⟨d.q, rfl⟩
      omega
    · simp only [isValidNontrivialUnit, decide_eq_false_iff_not]
      intro h
      have hgcd : Nat.gcd d.q d.modulus = d.q := Nat.gcd_eq_left ⟨d.p, mul_comm d.p d.q⟩
      omega
  refine ⟨fun r hr => ⟨hmem r hr, fun hsupp => by
      have ht := isValidNontrivialUnit_of_some_mem_support hsupp
      rw [hmem r hr] at ht
      exact Bool.false_ne_true ht⟩,
    by decide, by decide, by decide, ?_⟩
  intro d₀ hsupp
  simp only [encrypt, isValidNaccacheSternPK_encPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
    show 0 < d₀.sigma by decide, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hsupp
  obtain ⟨r?, hr?, hct⟩ := hsupp
  cases r? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hct
    exact absurd hct (by decide)
  | some r =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hct
    have hr := isValidNontrivialUnit_of_some_mem_support hr?
    have hr5 : r = 5 := by
      simp only [isValidNontrivialUnit, decide_eq_true_eq] at hr
      have hmod : d₀.modulus = 6 := by decide
      rw [hmod] at hr
      obtain ⟨hr1, hr6, hcop⟩ := hr
      interval_cases r <;> simp_all
    subst hr5
    exact absurd hct (by decide)

-- Exercise `decryptDesc_encrypt`, `encrypt_abort_prob_le`, and `closeTo_sampleNontrivialUnit`
-- directly on `desc77`.
example (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encPK (desc77.modulus, desc77.sigma, desc77.gVal))
      7)).support) (hne : ct ≠ []) :
    decryptDesc desc77 ct = some 7 ∧
    ProbComp.eval (encrypt n (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 7) [] ≤
      ((1 / 2 ^ (n + 1) : NNReal)) ∧
    CloseTo (ProbComp.eval (sampleNontrivialUnit n desc77.modulus))
      ((PMF.uniformOfFintype (ZMod desc77.modulus)ˣ).map fun u => some u.val.val)
      ((1 / 2 ^ (n + 1) + 1 / (desc77.totient : NNReal) : NNReal)) :=
  ⟨decryptDesc_encrypt hct hne,
    encrypt_abort_prob_le desc77 n (by decide),
    closeTo_sampleNontrivialUnit desc77 n⟩

/-! ### 4. Finite-control concrete bounds, degeneracy, and refutations -/

section ConcreteBounds

open scoped ENNReal NNReal

private theorem closeFactors_77 : HasCloseFactors 77 := by
  refine ⟨7, 11, by decide, by decide, ⟨9, rfl⟩, ?_, by decide⟩
  norm_num
  have hlt : (4 : ℝ) ^ 4 < (2 * (77 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((77 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra! hle
  exact hlt.not_ge (pow_le_pow_left₀ (by positivity) hle 4)

private theorem one_sub_inv_15 : (1 - ((15 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) = 14 / 15 := by
  rw [← NNReal.coe_inj, NNReal.coe_sub
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by decide : 1 ≤ 15)))]
  push_cast
  norm_num

-- Concrete cofactor-test probabilities and advantage on `desc77` (`σ = 15`, `77 = 7 * 11`).
example :
    Experiment.advantage (hrRealExperiment desc77 (hrCofactorTest desc77))
        (hrRandomExperiment desc77 (hrCofactorTest desc77)) = 14 / 15 ∧
    higherResiduosityRealGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0 = PMF.pure true ∧
    higherResiduosityRandomGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0 true = ((15 : ℕ) : ℝ≥0∞)⁻¹ ∧
    Game.succProbability (higherResiduosityRandomGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0) ≤ ((15 : ℕ) : ℝ≥0)⁻¹ ∧
    (14 / 15 : ℝ≥0) ≤ Game.advantage
      (higherResiduosityRealGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0)
      (higherResiduosityRandomGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0) := by
  have hσ_desc : desc77.sigma = 15 := by decide
  have hσ : ∀ d ∈ (PMF.pure desc77).support, 1 < d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hle : ∀ d ∈ (PMF.pure desc77).support, 15 ≤ d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hfac : ∀ d ∈ (PMF.pure desc77).support,
      ∀ ab ∈ (ProbComp.eval (pure (7, 11) : ProbComp (ℕ × ℕ))).support,
        1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus := fun d hd ab hab => by
    simp only [PMF.support_pure, Set.mem_singleton_iff, ProbComp.eval_pure] at hd hab
    subst hd hab
    decide
  have hge := advantage_hrGame_factorToHigherResiduosity_ge
    (fun _ => PMF.pure desc77) (fun _ _ => pure (7, 11)) 0 15 (by decide) hle hfac
  rw [one_sub_inv_15] at hge
  refine ⟨?_, higherResiduosityRealGame_factorToHigherResiduosity_eq_pure_true _ _ 0 hσ hfac, ?_,
    succProbability_hrRandomGame_factorToHigherResiduosity_le _ _ 0 15 (by decide) hle, hge⟩
  · rw [hrAdvantage_hrCofactorTest, hσ_desc, one_sub_inv_15]
  · rw [higherResiduosityRandomGame_factorToHigherResiduosity_apply_true _ _ 0 hσ hfac,
      tsum_eq_single desc77 (fun d hd => by simp [PMF.pure_apply, hd])]
    simp [hσ_desc]

-- Concrete `WithinHigherResiduosityControl` key-mass refutation (`13 / 15 < 14 / 15`) with
-- explicit `B` witness conjunct.
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fun _ _ => pure (desc77.p, desc77.q))) ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 13 / 15) := by
  obtain ⟨B, hB, hw, href⟩ := not_hrControlWithin_of_key_mass desc77 (by decide)
  refine ⟨B, hB, hw, href (fun _ => PMF.pure desc77) 0 ?_⟩
  have hσ : desc77.sigma = 15 := by decide
  simp only [hσ, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, one_mul, one_sub_inv_15]
  norm_num

-- Concrete `WithinHigherResiduosityControl` close-factor refutation on `desc77` (`77 = 7 * 11`)
-- tying `B` directly to `fermatFactorAdversary`.
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fermatFactorAdversary)) ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 1 / 3) := by
  obtain ⟨B, hB, hw, href⟩ := not_hrControlWithin_of_closeFactors
  refine ⟨B, hB, hw, href (fun _ => PMF.pure desc77) 0
    (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ?_⟩
  have hmass :
      (((PMF.pure desc77).map KeyDesc.modulus).toOuterMeasure { N | HasCloseFactors N }).toNNReal =
        1 := by
    have hmod : desc77.modulus = 77 := by decide
    rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hmod]
    simp [closeFactors_77]
  rw [hmass, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

-- Concrete `WithinHigherResiduosityControl` shared-factor refutation (`SharesFactorWith 91 77`)
-- tying `B` directly to `knownCompanionGcdAdversary (fun _ => 91)`.
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity (knownCompanionGcdAdversary fun _ => 91))) ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 1 / 3) := by
  obtain ⟨B, hB, hw, href⟩ := not_hrControlWithin_of_sharedFactor
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 91)
  refine ⟨B, hB, hw, href (fun _ => PMF.pure desc77) 0
    (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ?_⟩
  have hsh : SharesFactorWith 91 desc77.modulus :=
    ⟨7, 11, 13, by decide, by decide, by decide, by decide, by decide⟩
  have hmass :
      (((PMF.pure desc77).map KeyDesc.modulus).toOuterMeasure
        { N | SharesFactorWith 91 N }).toNNReal = 1 := by
    rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    simp [hsh]
  rw [hmass, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

-- Concrete factoring-oracle refutation on `desc77` (`factorN _ = (7, 11)`) tying `B` into
-- `WithinHigherResiduosityControl`.
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fun _ _ => pure (7, 11))) ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 13 / 15) := by
  have hconst : ComputableInPolyTime (fun _ : ℕ => (7, 11)) encNat (encProd encNat encNat) :=
    ComputableInPolyTime.const (7, 11)
  have hle : ∀ d ∈ (PMF.pure desc77).support, 15 ≤ d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hfac : ∀ d ∈ (PMF.pure desc77).support,
      1 < (7 : ℕ) ∧ 1 < (11 : ℕ) ∧ 7 * 11 = d.modulus := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  obtain ⟨B, hB, hw, href⟩ := not_hrControlWithin_of_factoringOracle hconst
  refine ⟨B, hB, hw, href (fun _ => PMF.pure desc77) 0 15 (by decide) hle hfac ?_⟩
  rw [one_sub_inv_15]
  norm_num

-- Concrete `d.sigma = 1` degeneracy (`p = 2, q = 3`, `sigma = 1`): unconditional zero advantage
-- and `HigherResiduosityHard`, while `ModulusFactoringHard` fails concretely via `(2, 3)`.
example :
    let d₀ := NaccacheStern.KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)
    Game.IndistinguishableWithin (higherResiduosityRealGame (fun _ => PMF.pure d₀))
        (higherResiduosityRandomGame (fun _ => PMF.pure d₀))
        WithinHigherResiduosityControl (fun _ _ => 0) ∧
    HigherResiduosityHard (fun _ => PMF.pure d₀) ∧
    ¬ ModulusFactoringHard (fun _ => (PMF.pure d₀).map KeyDesc.modulus) := by
  intro d₀
  have hσ : ∀ n : ℕ, ∀ d ∈ (PMF.pure d₀).support, d.sigma = 1 := fun _ d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  refine ⟨higherResiduosity_indistinguishableWithin_zero_of_sigma_eq_one _ hσ _,
    higherResiduosityHard_of_sigma_eq_one _ (.of_forall hσ), fun hfac => ?_⟩
  have hconst : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun _ : ℕ × ℕ => (pure (2, 3) : ProbComp (ℕ × ℕ))) :=
    (ComputableInPolyTime.const _).isPPTOn
  have hsucc : ∀ n, Game.succProbability
      (modulusFactoringGame (fun _ => (PMF.pure d₀).map KeyDesc.modulus)
        (fun _ _ => pure (2, 3)) n) = 1 := fun n => by
    simp [modulusFactoringGame, Game.succProbability, d₀, NaccacheStern.KeyDesc.trivialOneSigma,
      KeyDesc.modulus]
  exact not_negligible_const one_ne_zero ((hfac _ hconst).congr hsucc)

-- Concrete prime-modulus instantiation of `modulusFactoringHard_of_controlWithin` (`PMF.pure 7`
-- has no nontrivial factorizations) plus concrete profile lifting for `fermatFactorAdversary`.
example :
    ModulusFactoringHard (fun _ => PMF.pure 7) ∧
    ∃ B₀ : Probability.ControlTime.ControlProfile,
      ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
        PolynomiallyBounded (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
          (Probability.ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B₀)).profile ∧
        WithinModulusFactoringControl 0 B₀ fermatFactorAdversary ∧
        WithinHigherResiduosityControl 0
          (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
            (Probability.ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B₀))
          (factorToHigherResiduosity fermatFactorAdversary) := by
  have h7 : Game.SuccWithin (modulusFactoringGame fun _ => PMF.pure 7)
      WithinModulusFactoringControl (fun _ _ => 0) := by
    intro n _ F _
    refine (Game.succProbability_eq_zero_iff.mpr ?_).le
    simp only [modulusFactoringGame, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab _ => congrArg PMF.pure ?_
    rw [decide_eq_false_iff_not]
    rintro ⟨ha, hb, hab⟩
    rcases Nat.dvd_prime (by decide : Nat.Prime 7) |>.mp ⟨ab.2, hab.symm⟩ with h1 | h7'
    · omega
    · rw [h7'] at hab
      omega
  obtain ⟨B₀, hB₀, hw₀⟩ :=
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn isPPTOn_fermatFactorAdversary
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift⟩ :=
    exists_withinControlProfile_factorToHigherResiduosity
  refine ⟨modulusFactoringHard_of_controlWithin h7 (fun _ _ => negligible_zero),
    B₀, k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    Probability.ControlTime.polynomiallyBounded_wrapSteps
      (Probability.ControlTime.polynomiallyBounded_prepareSteps hB₀),
    hw₀ 0, hlift 0 B₀ fermatFactorAdversary (hw₀ 0)⟩

end ConcreteBounds

end CslibFrontierTests.Crypto.NaccacheSternSecurity
