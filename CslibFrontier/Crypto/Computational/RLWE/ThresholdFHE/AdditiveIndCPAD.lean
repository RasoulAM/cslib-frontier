/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Additive Threshold `IND-CPA^D` Simulation and Separation Helpers

Provides scheme-agnostic statistical-simulation and full-coalition-necessity building blocks for
1-round additive `n`-of-`n` threshold RLWE schemes over arbitrary ciphertext moduli `q` (including
power-of-two `q = 2 ^ k`, with no primality or factorial denominator clearing), designed to be
shared across additive `n`-of-`n` threshold RLWE modules such as
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBFVIndCPAD.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBGVIndCPAD.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BootstrapIndCPAD.lean`. Background:
threshold FHE decryption via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party scaled additive flooding** (`closeTo_additiveFlood_of_eq`): post-composes
   `polySmudging_sum_sub_closeTo_of_ne_univ` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean` to absorb `scale • e`
   into the canonical honest pivot coin `canonicalHonest C hC ∉ C`, yielding `CloseTo` distance
   `d * B_e / (2 * B_sm + 1)` with no `(n!) ^ 2` factor and no primality condition on `q`.
2. **Shared additive RLWE parameter, public-key, operation, and collective-PK setup types**
   (`AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `AdditiveRLWEPublicKey`,
   `AdditiveRLWEOp`, `additiveRLWEKeyGen`, `ValidAdditiveRLWEKeys`,
   `validAdditiveRLWEKeys_of_mem_support`): factors the common 11-field parameter record, derived
   fresh collective-PK noise bound, corrupt additive shares, `η`-scaled 1-round collective public
   key `pk`, `η`-scaled relinearization key `rlk`, and `{add, sub, neg, mul}`.
3. **Full-coalition distinguishers** (`additiveCoalitionDistinguisher`,
   `decQueryBounded_additiveCoalitionDistinguisher`, `indCPADAdvantage_additiveCoalition_eq_one`,
   `indCPADAdvantage_additiveCollective_eq_one`): sums the exposed shares directly (with no
   Lagrange clearing) to recover `s` and distinguish challenge plaintexts with exact advantage `1`
   in `0` decryption queries.
4. **Shared `adm`-parameterized leveled evaluation APIs** (`AdditiveAdmissibleMsg`,
   `additiveBGVRawStep`, `additiveBFVRawStep`, `additiveEvalPlain`, `additiveEvalCt`,
   `ValidAdditivePair`, `validAdditivePairWith_eval`): factors the admissibility-tagged message
   record, BGV and BFV raw error-budget transitions, `Option`-wrapped evaluators using
   `RLWE.materializeCiphertext`, pair invariant, and `List.Forall₂` preservation theorem once
   across additive and collective-refresh BGV/BFV schemes.

## Scope

* These lemmas factor common statistical-simulation and full-coalition-separation steps across
  additive `n`-of-`n` threshold RLWE modules; they do not by themselves establish end-to-end
  computational `IND-CPA^D` security. For the `Option`-gated simulation reduction wrapper, reuse
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_option_le` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean`.
* `closeTo_additiveFlood_of_eq` uses `Cslib.Probability.PMF.piFintype`, matching
  `polySmudging_sum_sub_closeTo_of_ne_univ` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEParams.freshErrBd`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEOp`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveRLWEKeyGen`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidAdditiveRLWEKeys`: shared parameter record, derived fresh
  collective-PK noise bound, public-key view (corrupt shares, collective public key,
  relinearization key), leveled `{add, sub, neg, mul}` operation type, `η`-scaled collective key
  generation, and key well-formedness invariant.
* `Cslib.Crypto.RLWE.ThresholdFHE.additiveCoalitionDistinguisher`: scheme-agnostic `0`-query
  distinguisher summing exposed corrupt additive shares.
* `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveAdmissibleMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBGVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveBFVRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveEvalCt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidAdditivePair`: shared `adm`-parameterized message record,
  BGV/BFV raw budget transitions, evaluators, and tracked phase-error pair invariant.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_additiveFlood_of_eq`: single-honest-party `scale`-scaled
  additive `n`-of-`n` flooding simulation with distance `d * B_e / (2 * B_sm + 1)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.validAdditiveRLWEKeys_of_mem_support`: support invariant for
  `η`-scaled `additiveRLWEKeyGen`.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_additiveCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_additiveCoalition_eq_one`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_additiveCollective_eq_one`: `0`-query bound and
  exact advantage `1` whenever exposed corrupt shares sum to the combined secret (general and
  collective-PK specializations).
* `Cslib.Crypto.RLWE.ThresholdFHE.validAdditivePairWith_eval`: generic `AdditiveRLWEOp`
  invariant preservation for `additiveEvalPlain`, `additiveEvalCt`, and `ValidAdditivePair`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS vol. 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS vol. 10991,
  pp. 565–596, Springer, 2018.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-- Single-honest-party `scale`-scaled additive `n`-of-`n` flooding: for any proper corrupt
coalition `C ≠ Finset.univ`, absorbing `e` into the canonical honest pivot coin
`canonicalHonest C hC ∉ C` via `polySmudging_sum_sub_closeTo_of_ne_univ` yields `CloseTo` distance
`d * B_e / (2 * B_sm + 1)` while leaving corrupt coins on `C` unchanged. -/
theorem closeTo_additiveFlood_of_eq {d n B_e B_sm : ℕ} {α : Type*}
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (scale : ℤ) (m e : Negacyclic ℤ d) (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (f : (Fin n → Negacyclic ℤ d) → α) (embed : Negacyclic ℤ d → α)
    (hreal : ∀ e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support,
      f e_sm = embed (m + scale • e - scale • ∑ i : Fin n, e_sm i)) :
    CloseTo ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (f e_sm, fun i : C => e_sm i.val))
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (embed (m - scale • ∑ i : Fin n, e_sm i), fun i : C => e_sm i.val))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  let post : Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d) →
      α × ((i : C) → Negacyclic ℤ d) := fun p => (embed (m + scale • p.1), p.2)
  have hreal_eq : ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
      (f e_sm, fun i : C => e_sm i.val)) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (e - ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val)).map post := by
    rw [_root_.PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun e_sm hsm => Prod.ext ?_ rfl
    dsimp only [Function.comp_def, post]
    rw [hreal e_sm hsm, smul_sub, add_sub_assoc]
  have hideal_eq : ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
      (embed (m - scale • ∑ i : Fin n, e_sm i), fun i : C => e_sm i.val)) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (-(∑ i : Fin n, e_sm i), fun i : C => e_sm i.val)).map post := by
    rw [_root_.PMF.map_comp]
    congr 1
    funext e_sm
    simp only [Function.comp_def, post, smul_neg, sub_eq_add_neg]
  rw [hreal_eq, hideal_eq]
  exact (polySmudging_sum_sub_closeTo_of_ne_univ C hC e he).map post

/-- Shared public parameters of leveled collective-PK additive `n`-of-`n` threshold RLWE schemes
over `Negacyclic (ZMod q) d` with arbitrary positive modulus `q`. -/
structure AdditiveRLWEParams (d q n : ℕ) where
  /-- Positivity of the ciphertext modulus `q`. -/
  hq : 0 < q
  /-- Base exponent `b` of the `2 ^ b` relinearization gadget. -/
  b : ℕ
  /-- Number of gadget digits for the relinearization key. -/
  ksLen : ℕ
  /-- Gadget completeness `q ≤ 2 ^ (ksLen * b)`. -/
  q_le_gadget : q ≤ 2 ^ (ksLen * b)
  /-- Per-party coefficientwise `ℓ_∞` bound on secret shares `s_i`. -/
  secretBd : ℕ
  /-- Per-party coefficientwise `ℓ_∞` bound on collective-PK error polynomials `e_pk_i`. -/
  pkErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on the ephemeral encryption secret `u`. -/
  uBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on encryption error polynomials `e₀, e₁`. -/
  encErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius. -/
  smudgeBd : ℕ

/-- Derived fresh public-key encryption noise bound under `n`-party collective key generation. -/
@[expose] def AdditiveRLWEParams.freshErrBd {d q n : ℕ} (P : AdditiveRLWEParams d q n) : ℕ :=
  PublicKey.pkNoiseBound d (n * P.secretBd) (n * P.pkErrBd) P.uBd P.encErrBd

/-- Public key view exposed to corrupt coalition `C` in a 1-round collective-PK additive `n`-of-`n`
RLWE scheme: corrupt secret shares, the collective public key `pk`, and the relinearization key
switching `s ^ 2` to `s`. -/
structure AdditiveRLWEPublicKey (d q ksLen : ℕ) {n : ℕ} (C : Finset (Fin n)) where
  /-- Secret shares of the corrupt coalition `C`. -/
  corruptShares : (i : C) → Negacyclic (ZMod q) d
  /-- Collective 1-round public key encrypting `0` under `∑ i, s_i`. -/
  pk : Ciphertext d q
  /-- Relinearization key switching `(∑ i, s_i) ^ 2` to `∑ i, s_i`. -/
  rlk : KeySwitchKey d q ksLen

/-- Homomorphic operations supported by leveled additive `n`-of-`n` threshold RLWE schemes. -/
inductive AdditiveRLWEOp : Type
  /-- Homomorphic addition of two ciphertexts. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts. -/
  | sub
  /-- Homomorphic negation of a ciphertext. -/
  | neg
  /-- Relinearized homomorphic multiplication. -/
  | mul

/-- Shared 1-round `η`-scaled collective-PK additive `n`-of-`n` key generation: samples bounded
additive shares `s`, uniform mask `a`, key errors `e_pk`, builds `collectivePK`, and samples a
relinearization key with `η`-scaled errors from `kskLaw`. -/
@[expose] noncomputable def additiveRLWEKeyGen (η : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)) :=
  let _ : NeZero q := ⟨P.hq.ne'⟩
  (PMF.piFin fun _ : Fin n => secretLaw).bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      (PMF.piFin fun _ : Fin n => pkErrLaw).bind fun e_pk =>
        let pk := collectivePK a fun i =>
          PublicKey.keyGenDet η (castPoly (s i)) a (castPoly (e_pk i))
        (kskLaw P.ksLen P.b
          ((rlkErrLaw.map fun e => (η : ℤ) • e).map (castPoly (q := q)))
          (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2)).map fun rlk =>
          ⟨⟨fun i => castPoly (s i.val), pk, rlk⟩, s⟩

/-- Well-formedness and `ℓ_∞` error-bound invariant for secret shares `s`, `η`-scaled collective
public key `pk.pk`, and `η`-scaled relinearization key `pk.rlk`. The secret-share bound is guarded
by `(η : ZMod q) ≠ 0 →`. -/
@[expose] def ValidAdditiveRLWEKeys (η : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (s : Fin n → Negacyclic ℤ d) : Prop :=
  ((η : ZMod q) ≠ 0 → ∀ i : Fin n, ∀ l : Fin d, |(s i).coeffs l| ≤ (P.secretBd : ℤ)) ∧
  (∃ a : Negacyclic (ZMod q) d, ∃ e_pk : Fin n → Negacyclic ℤ d,
    pk.pk = collectivePK a (fun i =>
      PublicKey.keyGenDet η (castPoly (s i)) a (castPoly (e_pk i))) ∧
    ∀ i : Fin n, ∀ l : Fin d, |(e_pk i).coeffs l| ≤ (P.pkErrBd : ℤ)) ∧
  (∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
    IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk
      (fun j => (η : ℤ) • e_rlk j) ∧
    ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ))

/-- Every key pair in the support of `additiveRLWEKeyGen η` satisfies `ValidAdditiveRLWEKeys η`.
Secret bounds are guarded by `n ≠ 0 → (η : ZMod q) ≠ 0 →`, key-error bounds by
`n ≠ 0 → (η : ZMod q) ≠ 0 →`, and relinearization-key error bounds by
`P.ksLen ≠ 0 → (η : ZMod q) ≠ 0 →`. -/
theorem validAdditiveRLWEKeys_of_mem_support (η : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → (η : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → (η : ZMod q) ≠ 0 →
      ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hrlkErr : P.ksLen ≠ 0 → (η : ZMod q) ≠ 0 →
      ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)}
    (hkp : kp ∈ (additiveRLWEKeyGen η P C secretLaw pkErrLaw rlkErrLaw).support) :
    ValidAdditiveRLWEKeys η P kp.pk kp.sk := by
  let _ : NeZero q := ⟨P.hq.ne'⟩
  dsimp only [additiveRLWEKeyGen] at hkp
  supp_cases hkp with ⟨s, hs_mem, a, e_pk, he_mem, rlk, hrlk_mem, rfl⟩
  obtain ⟨e', hrlk, he'⟩ := exists_isKSK_of_mem_support_kskLaw hrlk_mem
  have hcoord : ∀ j, ∃ e : Negacyclic ℤ d, e ∈ rlkErrLaw.support ∧ (η : ℤ) • e = e' j :=
    fun j => (PMF.mem_support_map_iff _ _ _).mp (he' j)
  choose e_rlk he_rlk he_eq using hcoord
  refine ⟨fun hη i =>
      hs (Nat.ne_of_gt (Fin.pos i)) hη _ ((PMF.mem_support_piFin_iff _ s).mp hs_mem i),
    ?_, ?_⟩
  · by_cases hη : (η : ZMod q) = 0
    · exact ⟨a, 0, by simp [PublicKey.keyGenDet, hη], fun _ _ => by simp⟩
    · exact ⟨a, e_pk, rfl, fun i =>
        hpkErr (Nat.ne_of_gt (Fin.pos i)) hη _ ((PMF.mem_support_piFin_iff _ e_pk).mp he_mem i)⟩
  · by_cases hη : (η : ZMod q) = 0
    · refine ⟨0, fun j => ?_, fun _ _ => by simp⟩
      have h0 : castPoly (q := q) ((η : ℤ) • e_rlk j) = 0 := by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod q), Int.cast_natCast, hη, zero_smul]
      simpa only [← he_eq j, h0, Pi.zero_apply, smul_zero, map_zero] using hrlk j
    · exact ⟨e_rlk, fun j => by simpa only [he_eq j] using hrlk j,
        fun j => hrlkErr (Nat.ne_of_gt (Fin.pos j)) hη _ (he_rlk j)⟩

/-- Scheme-agnostic `0`-decryption-query distinguisher for an additive corrupt coalition `C`:
sums the exposed corrupt shares directly to form `s`, queries `Enc(x₀, x₁)`, applies `decFn` to
`c.phase s`, and checks equality with `target`. -/
@[expose] def additiveCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type} [DecidableEq M]
    (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out :=
  optionEncDistinguisher (fun pk p => decFn (p.2.phase (∑ i : C, getShares pk i))) x₀ x₁ target

/-- `additiveCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_additiveCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type}
    [DecidableEq M] (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    DecQueryBounded (additiveCoalitionDistinguisher C getShares decFn x₀ x₁ target :
      INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ target

/-- Full-coalition necessity bound for additive `n`-of-`n` schemes: whenever the exposed corrupt
shares sum to `sOf kp.sk` and `getMsg x₀ ≠ getMsg x₁`, `additiveCoalitionDistinguisher` wins
`IND-CPA^D` with exact advantage `1` in `0` decryption queries (for arbitrary modulus `q`). -/
theorem indCPADAdvantage_additiveCoalition_eq_one {d q n : ℕ}
    {Msg PK SK Op Out M : Type} [DecidableEq Msg] [DecidableEq M]
    (C : Finset (Fin n)) (scheme : ApproxHEScheme (Option Msg) (Option (ℕ × Ciphertext d q))
      PK SK Op Out)
    (getShares : PK → (i : C) → Negacyclic (ZMod q) d) (sOf : SK → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (getMsg : Msg → M)
    (x₀ x₁ : Msg) (hne : getMsg x₀ ≠ getMsg x₁)
    (hsum : ∀ kp ∈ scheme.keyGen.support, ∑ i : C, getShares kp.pk i = sOf kp.sk)
    (henc : ∀ kp ∈ scheme.keyGen.support, ∀ x, (x = x₀ ∨ x = x₁) →
      ∀ ct ∈ (scheme.enc kp.pk kp.sk (some x)).support, ∃ b₀ c, ct = some (b₀, c) ∧
        decFn (c.phase (sOf kp.sk)) = getMsg x) :
    indCPADAdvantage scheme
      (additiveCoalitionDistinguisher C getShares decFn x₀ x₁ (getMsg x₁)) = 1 :=
  indCPADAdvantage_optionEncDistinguisher_eq_one scheme _ getMsg x₀ x₁ hne
    fun kp hkp x hx ct hct => by
      obtain ⟨b₀, c, rfl, hdec⟩ := henc kp hkp x hx ct hct
      refine ⟨(b₀, c), rfl, ?_⟩
      dsimp only
      rw [hsum kp hkp, hdec]

/-- Full-coalition necessity bound for `η`-scaled collective-PK additive `n`-of-`n` schemes:
handles `hsum` and the `(η : ZMod q) = 0` and `n = 0` vs `n ≠ 0` splits once across BFV (`η = 1`),
BGV (`η = t`), and other collective-PK schemes. -/
theorem indCPADAdvantage_additiveCollective_eq_one (η : ℕ) {d q n : ℕ}
    {Msg Op Out M : Type} [DecidableEq Msg] [DecidableEq M]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (scheme : ApproxHEScheme (Option Msg) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d) Op Out)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hkeyGen : scheme.keyGen = additiveRLWEKeyGen η P C secretLaw pkErrLaw rlkErrLaw)
    (encodeMsg : Msg → Negacyclic ℤ d) (getErrBd : Msg → ℕ)
    (henc_eq : ∀ pk sk x, scheme.enc pk sk (some x) =
      uLaw.bind fun u => encErrLaw.bind fun e₀ => encErrLaw.map fun e₁ =>
        some (getErrBd x, PublicKey.encryptDet η pk.pk (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly (encodeMsg x))))
    (decFn : Negacyclic (ZMod q) d → M) (getMsg : Msg → M)
    (hs : n ≠ 0 → (η : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → (η : ZMod q) ≠ 0 →
      ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → (η : ZMod q) ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : (η : ZMod q) ≠ 0 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : Msg) (hne : getMsg x₀ ≠ getMsg x₁)
    (hdec_ok : ∀ x, (x = x₀ ∨ x = x₁) → ∀ (ph : Negacyclic (ZMod q) d)
      (e : Negacyclic ℤ d) (B : ℕ), B ≤ P.freshErrBd →
      ph = castPoly (encodeMsg x + (η : ℤ) • e) →
      (∀ l : Fin d, |e.coeffs l| ≤ (B : ℤ)) → decFn ph = getMsg x) :
    indCPADAdvantage scheme
      (additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares
        decFn x₀ x₁ (getMsg x₁)) = 1 := by
  refine indCPADAdvantage_additiveCoalition_eq_one C scheme AdditiveRLWEPublicKey.corruptShares
    (fun s => castPoly (∑ i : Fin n, s i)) decFn getMsg x₀ x₁ hne ?_ ?_
  · intro kp hkp
    rw [hkeyGen] at hkp
    dsimp only [additiveRLWEKeyGen] at hkp
    supp_cases hkp with ⟨s, _, a, e_pk, _, rlk, _, rfl⟩
    subst hC
    exact (Finset.sum_coe_sort Finset.univ (fun i => castPoly (q := q) (s i))).trans
      (map_sum (Negacyclic.mapPoly (Int.castRingHom (ZMod q))) s Finset.univ).symm
  · intro kp hkp x hx ct hct
    rw [hkeyGen] at hkp
    rw [henc_eq] at hct
    dsimp only [additiveRLWEKeyGen] at hkp
    supp_cases hkp with ⟨s, hs_mem, a, e_pk, he_mem, rlk, _, rfl⟩
    supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
    by_cases hη : (η : ZMod q) = 0
    · refine ⟨getErrBd x, _, rfl, hdec_ok x hx _ 0 0 (Nat.zero_le _) ?_ (fun _ => by simp)⟩
      have hcast := collectivePK_eq_keyGenDet η a (fun i => castPoly (s i))
        (fun i => castPoly (e_pk i)) _ (fun _ => rfl)
      rw [hcast, ← map_sum, ← map_sum, PublicKey.phase_encryptDet_keyGenDet, hη, zero_smul,
        zero_add, smul_zero, add_zero]
    · by_cases hn : n = 0
      · subst hn
        refine ⟨getErrBd x, _, rfl, hdec_ok x hx _ e₁ P.encErrBd
          (by simp [AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]) ?_
          (hencErr hη e₁ he₁_mem)⟩
        rw [map_add, show castPoly (q := q) ((η : ℤ) • e₁) = (η : ZMod q) • castPoly e₁ by
          simpa only [Int.coe_castRingHom, Int.cast_natCast] using
            mapPoly_smul (Int.castRingHom (ZMod q)) (η : ℤ) e₁]
        simp [Ciphertext.phase, PublicKey.encryptDet, collectivePK, add_comm]
      · have hcoll := collectivePK_encrypt_phase_and_noise_le η a s e_pk u e₀ e₁
          (castPoly (encodeMsg x)) _ (fun _ => rfl)
          (fun i => hs hn hη _ ((PMF.mem_support_piFin_iff _ s).mp hs_mem i))
          (fun i => hpkErr hn hη _ ((PMF.mem_support_piFin_iff _ e_pk).mp he_mem i))
          (hu hn hη u hu_mem) (hencErr hη e₀ he₀_mem) (hencErr hη e₁ he₁_mem)
        exact ⟨getErrBd x, _, rfl, hdec_ok x hx _ _ P.freshErrBd le_rfl
          (by rw [hcoll.1, map_add, add_comm]) hcoll.2⟩

/-- Plaintext message tagged with a public tracked `ℓ_∞` error budget passing `adm`. -/
structure AdditiveAdmissibleMsg (adm : ℕ → Bool) (M : Type) where
  /-- Public tracked `ℓ_∞` error budget. -/
  errBd : ℕ
  /-- Underlying plaintext message. -/
  msg : M
  /-- Error-budget admissibility guard. -/
  admissible : adm errBd = true

instance {adm : ℕ → Bool} {M : Type} [DecidableEq M] :
    DecidableEq (AdditiveAdmissibleMsg adm M) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨_, _, _⟩ := a
    obtain ⟨_, _, _⟩ := b
    simp only [AdditiveAdmissibleMsg.mk.injEq]

/-- Raw BGV `t`-scaled error-budget transition before admissibility gating (`+ 1` carry on `add`,
`sub`, and `neg`, and centered-product quotient plus cross and relinearization terms on `mul`). -/
@[expose] def additiveBGVRawStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + 1)
  | .sub, [b₁, b₂] => some (b₁ + b₂ + 1)
  | .neg, [b₁] => some (b₁ + 1)
  | .mul, [b₁, b₂] =>
      some ((d * (t / 2) + 1) / 2 + d * (t / 2) * (b₁ + b₂) + t * d * b₁ * b₂ +
        P.ksLen * d * (2 ^ P.b - 1) * P.kskBd)
  | _, _ => none

/-- Raw BFV error-budget transition before admissibility gating (`q % t` wrap noise on `add`, `sub`,
and `neg`, and `BFV.mulNoise` under combined secret bound `n * P.secretBd` on `mul`). -/
@[expose] def additiveBFVRawStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  match op, inputs with
  | .add, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .sub, [b₁, b₂] => some (b₁ + b₂ + q % t)
  | .neg, [b₁] => some (b₁ + q % t)
  | .mul, [b₁, b₂] => some (BFV.mulNoise d t q P.b P.ksLen P.kskBd (n * P.secretBd) b₁ b₂)
  | _, _ => none

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped admissible messages gated by
`rawStep.filter adm`. -/
@[expose] def additiveEvalPlain {M : Type} [Ring M] (adm : ℕ → Bool)
    (rawStep : AdditiveRLWEOp → List ℕ → Option ℕ)
    (op : AdditiveRLWEOp) (inputs : List (Option (AdditiveAdmissibleMsg adm M))) :
    Option (AdditiveAdmissibleMsg adm M) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : (rawStep .add [x₁.errBd, x₂.errBd]).filter adm with
      | some b => some ⟨b, x₁.msg + x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .sub, [some x₁, some x₂] =>
      match h : (rawStep .sub [x₁.errBd, x₂.errBd]).filter adm with
      | some b => some ⟨b, x₁.msg - x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : (rawStep .neg [x.errBd]).filter adm with
      | some b => some ⟨b, -x.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : (rawStep .mul [x₁.errBd, x₂.errBd]).filter adm with
      | some b => some ⟨b, x₁.msg * x₂.msg, (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation for `AdditiveRLWEOp` gated by `rawStep.filter adm`,
materializing each output ciphertext with `RLWE.materializeCiphertext`. -/
@[expose] def additiveEvalCt {d q : ℕ} (adm : ℕ → Bool)
    (rawStep : AdditiveRLWEOp → List ℕ → Option ℕ)
    (mulC : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (op : AdditiveRLWEOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      ((rawStep .add [b₁, b₂]).filter adm).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .sub, [some (b₁, c₁), some (b₂, c₂)] =>
      ((rawStep .sub [b₁, b₂]).filter adm).map fun b => (b, RLWE.materializeCiphertext (c₁ - c₂))
  | .neg, [some (b₁, c₁)] =>
      ((rawStep .neg [b₁]).filter adm).map fun b =>
        (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      ((rawStep .mul [b₁, b₂]).filter adm).map fun b =>
        (b, RLWE.materializeCiphertext (mulC c₁ c₂))
  | _, _ => none

/-- Tracked phase-error invariant pairing an optional `AdditiveAdmissibleMsg` with an optional
budget-tagged ciphertext under `Inv`. -/
@[expose] def ValidAdditivePair {d q : ℕ} {M : Type} (adm : ℕ → Bool)
    (Inv : M → ℕ → Ciphertext d q → Prop)
    (msg : Option (AdditiveAdmissibleMsg adm M))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) => b = x.errBd ∧ Inv x.msg b lct
  | some _, none => False
  | none, some _ => False

/-- Generic `AdditiveRLWEOp` invariant preservation for `additiveEvalPlain`, `additiveEvalCt`, and
`ValidAdditivePair` (shared once across additive and collective-refresh BGV/BFV schemes). -/
theorem validAdditivePairWith_eval {d q : ℕ} {M : Type} [Ring M]
    (adm : ℕ → Bool) (rawStep : AdditiveRLWEOp → List ℕ → Option ℕ)
    (mulC : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (Inv : M → ℕ → Ciphertext d q → Prop)
    (op : AdditiveRLWEOp)
    (hneg : op = .neg → ∀ m b₁ c₁ b, adm b₁ = true → adm b = true →
      Inv m b₁ c₁ → rawStep .neg [b₁] = some b → Inv (-m) b ((-1 : ZMod q) • c₁))
    (hadd : op = .add → ∀ m₁ m₂ b₁ b₂ c₁ c₂ b, adm b₁ = true → adm b₂ = true → adm b = true →
      Inv m₁ b₁ c₁ → Inv m₂ b₂ c₂ → rawStep .add [b₁, b₂] = some b → Inv (m₁ + m₂) b (c₁ + c₂))
    (hsub : op = .sub → ∀ m₁ m₂ b₁ b₂ c₁ c₂ b, adm b₁ = true → adm b₂ = true → adm b = true →
      Inv m₁ b₁ c₁ → Inv m₂ b₂ c₂ → rawStep .sub [b₁, b₂] = some b → Inv (m₁ - m₂) b (c₁ - c₂))
    (hmul : op = .mul → ∀ m₁ m₂ b₁ b₂ c₁ c₂ b, adm b₁ = true → adm b₂ = true → adm b = true →
      Inv m₁ b₁ c₁ → Inv m₂ b₂ c₂ → rawStep .mul [b₁, b₂] = some b → Inv (m₁ * m₂) b (mulC c₁ c₂))
    (ms : List (Option (AdditiveAdmissibleMsg adm M)))
    (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdditivePair adm Inv) ms cts) :
    ValidAdditivePair adm Inv
      (additiveEvalPlain adm rawStep op ms) (additiveEvalCt adm rawStep mulC op cts) := by
  have hstep : ∀ (op' : AdditiveRLWEOp) (bs : List ℕ) (m : M) (c : Ciphertext d q),
      (∀ b, adm b = true → rawStep op' bs = some b → Inv m b c) →
      ValidAdditivePair adm Inv
        (match h : (rawStep op' bs).filter adm with
          | some b => some ⟨b, m, (Option.filter_eq_some_iff.mp h).2⟩
          | none => none)
        (((rawStep op' bs).filter adm).map fun b => (b, RLWE.materializeCiphertext c)) := by
    intro op' bs m c hinv
    split
    next b hf =>
      obtain ⟨hr, hadm⟩ := Option.filter_eq_some_iff.mp hf
      simpa only [hf, Option.map_some, ValidAdditivePair, RLWE.materializeCiphertext_eq,
        true_and] using hinv b hadm hr
    next hf =>
      simp only [hf, Option.map_none, ValidAdditivePair]
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    match a, b, h1 with
    | some x, some (b₁, c₁), h1 =>
      obtain ⟨rfl, hi₁⟩ := h1
      cases op <;> first | trivial |
        exact hstep .neg [x.errBd] (-x.msg) ((-1 : ZMod q) • c₁)
          (hneg rfl _ _ _ · x.admissible · hi₁)
    | none, none, _ => cases op <;> trivial
    | some _, none, h1 | none, some _, h1 => exact h1.elim
  · rename_i a₁ b₁ a₂ b₂
    match a₁, b₁, a₂, b₂, h1, h2 with
    | some x₁, some (e₁, c₁), some x₂, some (e₂, c₂), h1, h2 =>
      obtain ⟨rfl, hi₁⟩ := h1
      obtain ⟨rfl, hi₂⟩ := h2
      cases op
      · exact hstep .add [x₁.errBd, x₂.errBd] (x₁.msg + x₂.msg) (c₁ + c₂)
          (hadd rfl _ _ _ _ _ _ · x₁.admissible x₂.admissible · hi₁ hi₂)
      · exact hstep .sub [x₁.errBd, x₂.errBd] (x₁.msg - x₂.msg) (c₁ - c₂)
          (hsub rfl _ _ _ _ _ _ · x₁.admissible x₂.admissible · hi₁ hi₂)
      · trivial
      · exact hstep .mul [x₁.errBd, x₂.errBd] (x₁.msg * x₂.msg) (mulC c₁ c₂)
          (hmul rfl _ _ _ _ _ _ · x₁.admissible x₂.admissible · hi₁ hi₂)
    | none, none, _, _, _, _ | some _, some _, none, none, _, _ => cases op <;> trivial
    | some _, none, _, _, h1, _ | _, _, some _, none, _, h1
    | none, some _, _, _, h1, _ | _, _, none, some _, _, h1 => exact h1.elim
  · cases op <;> simp [additiveEvalPlain, additiveEvalCt, ValidAdditivePair]

end Cslib.Crypto.RLWE.ThresholdFHE
