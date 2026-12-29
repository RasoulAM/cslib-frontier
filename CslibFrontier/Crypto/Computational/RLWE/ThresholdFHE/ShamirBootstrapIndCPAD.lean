/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirBootstrap
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive `IND-CPA^D` Simulation and Separation for Shamir Collective Refresh

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, refresh decryption correctness (and
depth-independent noise reset for BFV), and exact `0`-query qualified-coalition separation for
fault-tolerant `(k + 1)`-of-`n` Shamir one-round collective-refresh leveled BGV and BFV over
`Negacyclic (ZMod q) d` (prime `q`, `k < n < q`, participating set `S` with `k + 1 ≤ S.card`),
reusing `shamirRefreshShare0`, `shamirRefreshCombine`, `shamirRefresh_bgvDecrypt_eq`,
`shamirBfvRefreshShare0`, `shamirBfvRefreshCombine`, and `shamirBfvRefresh_decrypt_eq` from
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBootstrap.lean` and
`closeTo_shamirFlood_of_eq`, `shamirBGVRawStep`, `shamirBFVRawStep`,
`shamirRLWEEvalPlain`, `shamirRLWEEvalCt`, `validShamirPairWith_eval`,
`indCPADAdvantage_option_le`, and `indCPADAdvantage_shamirCoalition_eq_one` from
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean`. Background: Shamir
secret sharing [Shamir1979], integer Lagrange denominator clearing [Shoup2000Threshold], threshold
FHE and 1-round modulus refresh [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], leveled BGV
[BrakerskiGentryVaikuntanathan2014], exact BFV [FanVercauteren2012], and `IND-CPA^D` security
[LiMicciancio2021].

1. **Shared Shamir combined mod-`q` refresh channel** (`ShamirRefreshParams`,
   `ShamirRefreshModQDecOut`, `shamirRefreshModQDecPMFWith`, `shamirRefreshModQIdealDecPMFWith`,
   `closeTo_shamirRefreshModQDec_ideal`): under fixed dealer Shamir shares `shares` (corrupt
   shares on `C` exposed in `ShamirRLWEPublicKey`), samples fresh masks `u_i ~ maskLaw` and
   smudging polynomials `e₀_i ~ polyUniformPMF d B_sm`, outputs the Lagrange-combined mod-`q`
   refresh value together with corrupt coins `(u_i, e₀_i)_{i ∈ C ∩ S}`, and proves `CloseTo`
   distance `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` via `closeTo_shamirFlood_of_eq` for
   any honest participant `h ∈ S \ C`.
2. **Shamir BGV collective refresh (`η = t`)** (`shamirBGVRefreshAdmissible`,
   `shamirBGVRefreshScheme`, `shamirBGVRefreshIdealDec`, `validShamirBGVRefreshPair_eval`,
   `closeTo_shamirBGVRefreshDec_ideal`, `shamirBGVRefresh_bgvDecrypt_eq`,
   `indCPADAdvantage_shamirBGVRefreshScheme_le`,
   `indCPADAdvantage_shamirBGVRefreshScheme_le_factorial_sq`,
   `shamirBGVRefreshQualifiedDistinguisher`,
   `decQueryBounded_shamirBGVRefreshQualifiedDistinguisher`,
   `indCPADAdvantage_shamirBGVRefresh_qualified_eq_one`): pairs adaptive `IND-CPA^D` bounds with
   `shamirRefresh_bgvDecrypt_eq` recovery (guarded on `ht : d ≠ 0 → t ≠ 0` and
   `hQ : d ≠ 0 → t ≠ 1 → ...`; note that BGV's bound grows with `x.errBd` rather than resetting
   noise independently of depth) and exact `0`-query qualified-coalition `Adv = 1` separation when
   `k + 1 ≤ C.card` (guarding `hfresh` on `(t : ZMod q) ≠ 0 →`).
3. **Shamir BFV collective refresh (`η = 1`, depth-independent noise reset)**
   (`shamirBFVRefreshAdmissible`, `shamirBFVRefreshScheme`, `shamirBFVRefreshIdealDec`,
   `validShamirBFVRefreshPair_eval`, `closeTo_shamirBFVRefreshDec_ideal`,
   `shamirBFVRefresh_noiseReset_decrypt_eq`, `indCPADAdvantage_shamirBFVRefreshScheme_le`,
   `indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq`,
   `shamirBFVRefreshQualifiedDistinguisher`,
   `decQueryBounded_shamirBFVRefreshQualifiedDistinguisher`,
   `indCPADAdvantage_shamirBFVRefresh_qualified_eq_one`): drops `[NeZero t]` on
   `validShamirBFVRefreshPair_eval` (guarding `hs`/`hrlk` on `op = .mul → t ≠ 0 →`), pairs adaptive
   `IND-CPA^D` bounds with depth-independent `shamirBfvRefresh_decrypt_eq` noise reset (guarded on
   `ht : d ≠ 0 → t ≠ 0` and `hQ : d ≠ 0 → t ≠ 1 → ...`), and proves exact `0`-query
   qualified-coalition `Adv = 1` separation.

## Scope

* `indCPADAdvantage_shamirBGVRefreshScheme_le`, `indCPADAdvantage_shamirBFVRefreshScheme_le`, and
  their `_factorial_sq` corollaries are concrete statistical-simulation steps
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`, not end-to-end computational `IND-CPA^D` theorems. `enc`
  exposes `x.errBd` and the `Option` tag in the clear; an end-to-end computational bound further
  requires restricting `Enc(m₀, m₁)` queries to equal public metadata, an `IsOraclePPT` witness,
  and RLWE / circular-security assumptions on `rlk` and fresh ciphertexts under the dealer secret
  given corrupt shares.
* Each `dec` query uses the fixed Shamir shares generated at keygen (whose corrupt subset on `C`
  is exposed in `ShamirRLWEPublicKey.corruptShares`), samples fresh `u_i` and `e₀_i` on `Fin n`,
  and returns `(shamirCombine P.S lct h₀, (u_i, e₀_i)_{i ∈ C ∩ P.S})`. Individual honest mod-`q`
  shares `h₀_i` and the accompanying mod-`Q` shares `h₁_i` are omitted; single-honest-party
  simulation shifts `e₀ h` (`h ∈ P.S \ C`, radius `P.smudgeBd`) while keeping every `u_i`
  identically distributed in the real and ideal worlds. For mod-`q` transcript simulation including
  individual honest shares `h₀_i`, see `shamirRefreshModQView_closeTo` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBootstrap.lean`.
* `shamirBGVRefresh_bgvDecrypt_eq` and `shamirBFVRefresh_noiseReset_decrypt_eq` certify the
  accompanying mod-`Q` `shamirRefreshCombine` and `shamirBfvRefreshCombine` recovery (and
  depth-independent noise reset for BFV; BGV's bound grows with `x.errBd`) for arbitrary coins
  satisfying the sampling bounds and target shares `s'_share` reconstructing `(n! : ZMod Q) • s'`.
* Encryption is symmetric-key under the dealer secret `s`; `dec` and the ideal simulators are
  `noncomputable` ideal distributions with no PPT witness. `RLWE.materializeCiphertext` appears only
  inside the computable `evalCt` evaluators. Distributed key generation, joint `(h₀, h₁)`
  simulation, active/malicious security, and adaptive corruptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirRefreshParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirRefreshModQDecOut`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshModQDecPMFWith`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirRefreshModQIdealDecPMFWith`: shared parameters, combined
  mod-`q` refresh output type, real distribution, and plaintext-only ideal simulator.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRefreshAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRefreshScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRefreshIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRefreshQualifiedDistinguisher`: Shamir collective-refresh
  leveled BGV admissibility guard, scheme, ideal simulator, and `0`-query qualified-coalition
  distinguisher (reusing `shamirBGVRawStep`, `shamirRLWEEvalPlain`, and `shamirRLWEEvalCt` from
  `ShamirIndCPAD`, plus `AdmissibleMsg` and `ValidAdmissiblePair` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRefreshAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRefreshScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRefreshIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRefreshQualifiedDistinguisher`: Shamir collective-refresh
  leveled BFV admissibility guard, scheme, ideal simulator, and `0`-query qualified-coalition
  distinguisher (reusing `shamirBFVRawStep`, `shamirRLWEEvalPlain`, and `shamirRLWEEvalCt` from
  `ShamirIndCPAD`, plus `AdmissibleMsg` and `ValidAdmissiblePair` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_shamirRefreshModQDec_ideal`: single-honest-party
  `CloseTo` bound for the combined mod-`q` Shamir collective-refresh channel.
* `Cslib.Crypto.RLWE.ThresholdFHE.validShamirBGVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_shamirBGVRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBGVRefresh_bgvDecrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBGVRefreshScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBGVRefreshScheme_le_factorial_sq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_shamirBGVRefreshQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBGVRefresh_qualified_eq_one`: invariant
  preservation, statistical simulation, `shamirRefresh_bgvDecrypt_eq` recovery, adaptive
  `IND-CPA^D` bounds, and exact `0`-query qualified-coalition advantage `1` for Shamir BGV refresh.
* `Cslib.Crypto.RLWE.ThresholdFHE.validShamirBFVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_shamirBFVRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBFVRefresh_noiseReset_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBFVRefreshScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_shamirBFVRefreshQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirBFVRefresh_qualified_eq_one`: invariant
  preservation, statistical simulation, depth-independent `shamirBfvRefresh_decrypt_eq` noise
  reset, adaptive `IND-CPA^D` bounds, and exact `0`-query qualified-coalition advantage `1` for
  Shamir BFV refresh.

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
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1–36.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS vol. 1807,
  pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Shared Parameters and Combined Mod-`q` Shamir Refresh Channel -/

/-- Shared public parameters for fault-tolerant `(k + 1)`-of-`n` Shamir collective-refresh leveled
BGV and BFV over `Negacyclic (ZMod q) d` (omitting `t` and `Nat.Coprime n! t` so algebraic
preservation holds uniformly for all `t : ℕ`). -/
structure ShamirRefreshParams (d q k n : ℕ) where
  /-- Threshold strictly below the number of parties. -/
  hkn : k < n
  /-- Evaluation points `1, …, n` are nonzero modulo `q`. -/
  hnq : n < q
  /-- Base exponent `b` of the `2 ^ b` relinearization gadget. -/
  b : ℕ
  /-- Number of gadget digits for the relinearization key. -/
  ksLen : ℕ
  /-- Gadget completeness `q ≤ 2 ^ (ksLen * b)`. -/
  q_le_gadget : q ≤ 2 ^ (ksLen * b)
  /-- Qualified participating refresh set. -/
  S : Finset (Fin n)
  /-- The participating set is qualified. -/
  hS : k + 1 ≤ S.card
  /-- Coefficientwise `ℓ_∞` bound on the integer dealer secret `s` (used by BFV multiplication). -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius for `e₀_i`. -/
  smudgeBd : ℕ

/-- Output of the combined mod-`q` Shamir collective-refresh channel: the Lagrange-combined mod-`q`
refresh value paired with corrupt participants' `(u_i, e₀_i)` coins on `C ∩ S` (corrupt secret
shares remain fixed in `ShamirRLWEPublicKey.corruptShares`). -/
abbrev ShamirRefreshModQDecOut (d q n : ℕ) (Mask : Type) (S C : Finset (Fin n)) : Type :=
  Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Mask × Negacyclic ℤ d)

/-- Real combined mod-`q` Shamir collective-refresh distribution under fixed shares `shares`. -/
@[expose] noncomputable def shamirRefreshModQDecPMFWith {d q n : ℕ} (η : ℕ) {Mask : Type}
    (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d) (B_sm : ℕ)
    (S C : Finset (Fin n)) (shares : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    PMF (ShamirRefreshModQDecOut d q n Mask S C) :=
  (piFintype fun _ : Fin n => maskLaw).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e₀ =>
      (shamirCombine S ct fun i => shamirRefreshShare0 n η ct (shares i) (liftMask (u i)) (e₀ i),
        fun i => (u i.val, e₀ i.val))

/-- Plaintext-only ideal combined mod-`q` Shamir collective-refresh distribution: independent of
`ct`, `shares`, dealer secret `s`, and ciphertext noise. -/
@[expose] noncomputable def shamirRefreshModQIdealDecPMFWith {d q n : ℕ} (η : ℕ) {Mask : Type}
    (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d) (B_sm : ℕ)
    (S C : Finset (Fin n)) (msgPoly : Negacyclic ℤ d) :
    PMF (ShamirRefreshModQDecOut d q n Mask S C) :=
  (piFintype fun _ : Fin n => maskLaw).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e₀ =>
      (castPoly (((Nat.factorial n ^ 2 : ℕ) : ℤ) • msgPoly +
          ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • liftMask (u i) -
          (η : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i),
        fun i => (u i.val, e₀ i.val))

/-- Single-honest-party statistical simulation of `shamirRefreshModQDecPMFWith` against
`shamirRefreshModQIdealDecPMFWith`: for any honest participant `h ∈ S \ C`, shifting `e₀ h` by
`lagrangeQuot n S h • e` via `closeTo_shamirFlood_of_eq` absorbs `(n!) ^ 2 • (η • e)` while
leaving all masks `u_i` and all corrupt coins unchanged (guarding `he` on `(η : ZMod q) ≠ 0 →`). -/
theorem closeTo_shamirRefreshModQDec_ideal {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (η : ℕ) {Mask : Type}
    (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S C : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (h : Fin n) (hhS : h ∈ S) (hhC : h ∉ C)
    (ct : Ciphertext d q) (msgPoly e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (msgPoly + (η : ℤ) • e))
    (he : (η : ZMod q) ≠ 0 → ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ)) :
    CloseTo
      (shamirRefreshModQDecPMFWith η maskLaw liftMask B_sm S C (shamirShare hkn hnq r s) ct)
      (shamirRefreshModQIdealDecPMFWith η maskLaw liftMask B_sm S C msgPoly)
      ((((d * (lagrangeQuot n S h).natAbs * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  let e' : Negacyclic ℤ d := if (η : ZMod q) = 0 then 0 else e
  have hphase' : ct.phase s = castPoly (msgPoly + (η : ℤ) • e') := by
    by_cases hηq : (η : ZMod q) = 0
    · simp only [e', hηq, ↓reduceIte, smul_zero, add_zero]
      rw [hphase, map_add, BGV.castPoly_smul_nat, hηq, zero_smul, add_zero]
    · simp only [e', hηq, ↓reduceIte, hphase]
  have he' : ∀ l : Fin d, |e'.coeffs l| ≤ (B_e : ℤ) := fun l => by
    by_cases hηq : (η : ZMod q) = 0
    · simp [e', hηq]
    · simpa only [e', hηq, ↓reduceIte] using he hηq l
  refine CloseTo.bind_right _ fun u _ => ?_
  let sumU : Negacyclic ℤ d := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • liftMask (u i)
  have hfl := closeTo_shamirFlood_of_eq (B_sm := B_sm) S C h hhS hhC (η : ℤ) msgPoly e' he'
    (fun e₀ => shamirCombine S ct fun i =>
      shamirRefreshShare0 n η ct (shamirShare hkn hnq r s i) (liftMask (u i)) (e₀ i))
    (fun z => castPoly (z + sumU))
    (fun e₀ _ => by
      have hps := shamirCombine_scaled_eq (η : ℤ) hkn hnq r s S hS ct e₀
      have hcast : ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod q) •
          castPoly (q := q) (liftMask (u i)) = castPoly sumU := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, Int.cast_smul_eq_zsmul (ZMod q)]
      have hcomb : shamirCombine S ct (fun i =>
            shamirRefreshShare0 n η ct (shamirShare hkn hnq r s i) (liftMask (u i)) (e₀ i)) =
          ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.phase s + castPoly sumU -
            castPoly ((η : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e₀ i) := by
        simp only [shamirCombine, combine, shamirRefreshShare0, smul_sub, Finset.sum_sub_distrib,
          hcast] at hps ⊢
        linear_combination hps
      rw [hcomb, hphase', ← BGV.castPoly_smul_nat, ← map_add, ← map_sub]
      refine congrArg castPoly ?_
      abel)
  have hmp := hfl.map (fun p : Negacyclic (ZMod q) d × ((i : ↥(C ∩ S)) → Negacyclic ℤ d) =>
    (p.1, fun i : ↥(C ∩ S) => (u i.val, p.2 i)))
  simpa only [_root_.PMF.map_comp, Function.comp_def, show ∀ z : Negacyclic ℤ d,
    ((Nat.factorial n ^ 2 : ℕ) : ℤ) • msgPoly - z + sumU =
      ((Nat.factorial n ^ 2 : ℕ) : ℤ) • msgPoly + sumU - z from fun z => by abel] using hmp

/-! ### 2. Shamir BGV Collective Refresh (`η = t`) -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the Shamir BGV
collective-refresh non-wrapping guard matching `shamirRefresh_bgvDecrypt_eq`. -/
@[expose] def shamirBGVRefreshAdmissible (t B_u : ℕ) {d q k n : ℕ}
    (P : ShamirRefreshParams d q k n) (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (Nat.factorial n ^ 2 * (t / 2 + t * errBd) +
      P.S.card * Nat.factorial n ^ 2 * (B_u + t * P.smudgeBd)) < q)

/-- Fault-tolerant `(k + 1)`-of-`n` Shamir collective-refresh leveled BGV `ApproxHEScheme`
exposing the combined mod-`q` refresh channel under fixed keygen shares. -/
@[expose] noncomputable def shamirBGVRefreshScheme (t B_u : ℕ) {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme
      (Option (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C)
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
      ShamirRLWEOp (Option (ShamirRefreshModQDecOut d q n (Negacyclic ℤ d) P.S C)) where
  keyGen := secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).bind fun r =>
      (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA =>
        (PMF.iid errorIntLaw P.ksLen).map fun e_rlk =>
          ⟨⟨fun i => shamirShare P.hkn P.hnq r (castPoly s) i.val,
            kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA fun j => (t : ℤ) • e_rlk j⟩, (s, r)⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some x => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorIntLaw.map fun e => some (x.errBd, BGV.encrypt t (castPoly sk.1) a e x.msg)
  evalPlain := shamirRLWEEvalPlain (shamirBGVRefreshAdmissible t B_u P)
    (shamirBGVRawStep d t P.ksLen P.b P.kskBd)
  evalCt pk := shamirRLWEEvalCt (shamirBGVRefreshAdmissible t B_u P)
    (shamirBGVRawStep d t P.ksLen P.b P.kskBd) (mulRelin P.b P.ksLen pk.rlk)
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (shamirRefreshModQDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd P.S C
          (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1)) lct).map some

/-- Plaintext-only ideal decryption simulator for `shamirBGVRefreshScheme`. -/
@[expose] noncomputable def shamirBGVRefreshIdealDec (t B_u : ℕ) {d q k n : ℕ}
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n))
    (_pk : ShamirRLWEPublicKey d q P.ksLen C)
    (msg : Option
      (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d))) :
    PMF (Option (ShamirRefreshModQDecOut d q n (Negacyclic ℤ d) P.S C)) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (shamirRefreshModQIdealDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd P.S C
        (centerLiftPoly x.msg)).map some

/-- Preservation of the tracked BGV `t`-scaled phase-error invariant across `ShamirRLWEOp`
(needing no `[NeZero t]` and guarding `hrlk` on `op = .mul →` and error bounds on
`(t : ZMod q) ≠ 0 →`). -/
theorem validShamirBGVRefreshPair_eval (t B_u : ℕ) {d q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirRefreshParams d q k n) {pk : ShamirRLWEPublicKey d q P.ksLen C}
    {s : Negacyclic ℤ d} (op : ShamirRLWEOp)
    (hrlk : op = .mul → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly s) (castPoly s ^ 2) pk.rlk (fun j => (t : ℤ) • e_rlk j) ∧
      ((t : ZMod q) ≠ 0 → ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)))
    (ms : List (Option
      (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d))))
    (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdmissiblePair fun m b c => ∃ e : Negacyclic ℤ d,
        c.phase (castPoly s) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (b : ℤ)) ms cts) :
    ValidAdmissiblePair (fun m b c => ∃ e : Negacyclic ℤ d,
        c.phase (castPoly s) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (b : ℤ))
      (shamirRLWEEvalPlain (shamirBGVRefreshAdmissible t B_u P)
        (shamirBGVRawStep d t P.ksLen P.b P.kskBd) op ms)
      (shamirRLWEEvalCt (shamirBGVRefreshAdmissible t B_u P)
        (shamirBGVRawStep d t P.ksLen P.b P.kskBd) (mulRelin P.b P.ksLen pk.rlk) op cts) := by
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) (lt_trans P.hkn P.hnq))⟩
  exact validShamirPairWith_eval (shamirBGVRefreshAdmissible t B_u P)
    (shamirBGVRawStep d t P.ksLen P.b P.kskBd) (mulRelin P.b P.ksLen pk.rlk) _ op
    (fun _ m _ c₁ b _ _ ⟨e₁, hp₁, he₁⟩ hb => by
      cases hb
      exact BGV.phase_neg_scaled_err_le _ c₁ m e₁ hp₁ fun _ => he₁)
    (fun _ m₁ m₂ _ _ c₁ c₂ b _ _ _ ⟨e₁, hp₁, he₁⟩ ⟨e₂, hp₂, he₂⟩ hb => by
      cases hb
      exact BGV.phase_add_scaled_err_le _ c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    (fun hop m₁ m₂ _ _ c₁ c₂ b _ _ _ ⟨e₁, hp₁, he₁⟩ ⟨e₂, hp₂, he₂⟩ hb => by
      cases hb
      obtain ⟨e_rlk, hk, herlk⟩ := hrlk hop
      exact BGV.phase_mul_scaled_err_le P.q_le_gadget _ pk.rlk e_rlk hk herlk
        c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    ms cts h

/-- Statistical simulation of `shamirBGVRefreshScheme.dec` against `shamirBGVRefreshIdealDec` for
any honest participant `h ∈ P.S \ C` (guarding `he` on `(t : ZMod q) ≠ 0 →`). -/
theorem closeTo_shamirBGVRefreshDec_ideal (t B_u : ℕ) {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S)
    (hhC : h ∉ C) (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : ShamirRLWEPublicKey d q P.ksLen C)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (x : AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d))
    (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : lct.phase (castPoly sk.1) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : (t : ZMod q) ≠ 0 → ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    CloseTo
      ((shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw).dec sk (some (b, lct)))
      (shamirBGVRefreshIdealDec t B_u P C pk (some x))
      ((((d * (lagrangeQuot n P.S h).natAbs * x.errBd : ℕ) : ℝ≥0) /
        (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) :=
  (closeTo_shamirRefreshModQDec_ideal P.hkn P.hnq t (polyUniformPMF d B_u) id
    sk.2 (castPoly sk.1) P.S C P.hS h hhS hhC lct (centerLiftPoly x.msg) e hph he).map some

/-- Accompanying mod-`Q` BGV refresh recovery via `shamirRefresh_bgvDecrypt_eq` under
`x.admissible` (guarding `ht : d ≠ 0 → t ≠ 0` and `hQ : d ≠ 0 → t ≠ 1 → ...`; note that the
modulus-lift noise bound grows with `x.errBd`). -/
theorem shamirBGVRefresh_bgvDecrypt_eq (t B_u : ℕ) {d q Q k n B₁ : ℕ} [Fact q.Prime]
    (ht : d ≠ 0 → t ≠ 0) (hcop : Nat.Coprime (Nat.factorial n) t)
    (P : ShamirRefreshParams d q k n)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ P.S, (ThresholdRSA.lagrangeInt n P.S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (x : AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d))
    (lct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (e : Negacyclic ℤ d) (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : lct.phase (castPoly sk.1) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ))
    (hu : ∀ i ∈ P.S, ∀ l : Fin d, |(u i).coeffs l| ≤ (B_u : ℤ))
    (he₀ : ∀ i ∈ P.S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (P.smudgeBd : ℤ))
    (he₁ : ∀ i ∈ P.S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hQ : d ≠ 0 → t ≠ 1 → 2 * (Nat.factorial n ^ 2 * (t / 2 + t * x.errBd) +
      t * shamirRefreshNoiseBound n P.S.card P.smudgeBd B₁) < Q) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BGV.decrypt t s' (shamirRefreshCombine P.S lct a'
        (fun i => shamirRefreshShare0 n t lct
          (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1) i) (u i) (e₀ i))
        (fun i => shamirRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))) = x.msg := by
  by_cases hd : d = 0
  · subst hd
    exact Negacyclic.ext (funext fun l => Fin.elim0 l)
  · by_cases ht1 : t = 1
    · subst ht1
      exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
    · have : NeZero t := ⟨ht hd⟩
      exact shamirRefresh_bgvDecrypt_eq P.hkn P.hnq hcop sk.2 (castPoly sk.1) P.S P.hS s' s'_share
        hs' lct a' (centerLiftPoly x.msg + (t : ℤ) • e) x.msg u e₀ e₁ hph
        (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
        (BGV.abs_encrypt_phase_le x.msg he) hu he₀ he₁
        (fun _ => (of_decide_eq_true x.admissible).2.2) (fun hd' => hQ hd' ht1)

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `shamirBGVRefreshScheme` with honest
participant `h ∈ P.S \ C` (guarding `hfresh` and `hksk` on `(t : ZMod q) ≠ 0 →`). -/
theorem indCPADAdvantage_shamirBGVRefreshScheme_le (t B_u : ℕ) {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S)
    (hhC : h ∉ C) (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : (t : ZMod q) ≠ 0 → ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : (t : ZMod q) ≠ 0 → ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary
      (Option (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic ℤ d) P.S C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw)
        (shamirBGVRefreshIdealDec t B_u P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * (lagrangeQuot n P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_option_le (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw)
    (shamirBGVRefreshIdealDec t B_u P C)
    (fun pk sk => ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly sk.1) (castPoly sk.1 ^ 2) pk.rlk (fun j => (t : ℤ) • e_rlk j) ∧
      ((t : ZMod q) ≠ 0 → ∀ j l, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)))
    (fun sk => ValidAdmissiblePair fun m b c => ∃ e : Negacyclic ℤ d,
      c.phase (castPoly sk.1) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
      ∀ l : Fin d, |e.coeffs l| ≤ (b : ℤ))
    AdmissibleMsg.errBd (d * (lagrangeQuot n P.S h).natAbs) P.maxErrBd
    (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun kp hkp => by
      dsimp only [shamirBGVRefreshScheme] at hkp
      supp_cases hkp with ⟨s, _, r, crsA, e_rlk, he_mem, rfl⟩
      exact ⟨e_rlk, isKSK_kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA _, fun htq j =>
        hksk htq _ ((PMF.mem_support_iid_iff _ _).mp he_mem j)⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ _ hct => by
      dsimp only [shamirBGVRefreshScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      by_cases htq : (t : ZMod q) = 0
      · refine ⟨rfl, 0, ?_, fun _ => by simp⟩
        rw [BGV.phase_encrypt, map_add, map_add, BGV.castPoly_smul_nat, htq, zero_smul, smul_zero,
          map_zero]
      · exact ⟨rfl, e, BGV.phase_encrypt t _ a e x.msg, fun l =>
          (hfresh htq e he l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h => validShamirBGVRefreshPair_eval t B_u P op (fun _ => hpk) ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x ⟨eb, lct⟩ _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      simpa only [mul_assoc] using closeTo_shamirBGVRefreshDec_ideal t B_u P C h hhS hhC
        secretLaw errorIntLaw pk sk x eb lct e hph (fun _ => he))
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-- Pivot-free `(n!) ^ 2` corollary of `indCPADAdvantage_shamirBGVRefreshScheme_le` whenever
`¬ P.S ⊆ C`. -/
theorem indCPADAdvantage_shamirBGVRefreshScheme_le_factorial_sq (t B_u : ℕ) {d q k n : ℕ}
    [Fact q.Prime] (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (hSC : ¬ P.S ⊆ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : (t : ZMod q) ≠ 0 → ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : (t : ZMod q) ≠ 0 → ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary
      (Option (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic ℤ d) P.S C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw)
        (shamirBGVRefreshIdealDec t B_u P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * Nat.factorial n ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  exact (indCPADAdvantage_shamirBGVRefreshScheme_le t B_u P C h hhS hhC secretLaw errorIntLaw
    hfresh hksk A hq).trans (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (lagrangeQuot_coeff_bound_le P.S h)) zero_le) _) _)

/-- `0`-decryption-query distinguisher for a qualified corrupt coalition `C` against
`shamirBGVRefreshScheme`. -/
@[expose] def shamirBGVRefreshQualifiedDistinguisher (t B_u : ℕ) {d q k n : ℕ}
    (hcop : Nat.Coprime (Nat.factorial n) t) (P : ShamirRefreshParams d q k n)
    (C : Finset (Fin n))
    (x₀ x₁ : AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)) :
    INDCPADAdversary
      (Option (AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic ℤ d) P.S C)) :=
  shamirCoalitionDistinguisher C ShamirRLWEPublicKey.corruptShares
    (fun ph => (((ZMod.unitOfCoprime (Nat.factorial n) hcop)⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BGV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `shamirBGVRefreshQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_shamirBGVRefreshQualifiedDistinguisher (t B_u : ℕ) {d q k n : ℕ}
    (hcop : Nat.Coprime (Nat.factorial n) t) (P : ShamirRefreshParams d q k n)
    (C : Finset (Fin n))
    (x₀ x₁ : AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d)) :
    DecQueryBounded (shamirBGVRefreshQualifiedDistinguisher t B_u hcop P C x₀ x₁) 0 :=
  decQueryBounded_shamirCoalitionDistinguisher C ShamirRLWEPublicKey.corruptShares _ x₀ x₁ x₁.msg

/-- Exact `0`-query qualified-coalition separation for `shamirBGVRefreshScheme`: when
`k + 1 ≤ C.card` and `x₀.msg ≠ x₁.msg`, `shamirBGVRefreshQualifiedDistinguisher` wins with
advantage `1` regardless of `B_u` or `P.smudgeBd` (guarding `hfresh` on `(t : ZMod q) ≠ 0 →`). -/
theorem indCPADAdvantage_shamirBGVRefresh_qualified_eq_one (t B_u : ℕ) {d q k n : ℕ}
    [Fact q.Prime] [NeZero t] (hcop : Nat.Coprime (Nat.factorial n) t)
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : (t : ZMod q) ≠ 0 → ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : AdmissibleMsg (shamirBGVRefreshAdmissible t B_u P) (Negacyclic (ZMod t) d))
    (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw)
      (shamirBGVRefreshQualifiedDistinguisher t B_u hcop P C x₀ x₁) = 1 := by
  refine indCPADAdvantage_shamirCoalition_eq_one P.hkn P.hnq C hC
    (shamirBGVRefreshScheme t B_u P C secretLaw errorIntLaw) ShamirRLWEPublicKey.corruptShares _
    AdmissibleMsg.msg x₀ x₁ hne
    (fun kp hkp => by
      dsimp only [shamirBGVRefreshScheme] at hkp
      supp_cases hkp with ⟨_, _, _, _, _, _, rfl⟩
      rfl)
    fun kp _ x _ ct hct => by
      dsimp only [shamirBGVRefreshScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      refine ⟨x.errBd, BGV.encrypt t (castPoly kp.sk.1) a e x.msg, rfl, ?_⟩
      let e' : Negacyclic ℤ d := if (t : ZMod q) = 0 then 0 else e
      have he' : ∀ l : Fin d, |e'.coeffs l| ≤ (P.freshErrBd : ℤ) := fun l => by
        by_cases htq : (t : ZMod q) = 0
        · simp [e', htq]
        · simpa only [e', htq, ↓reduceIte] using hfresh htq e he l
      have hdec : BGV.decrypt t 0 ⟨0, (Nat.factorial n : ZMod q) •
          (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).body -
          (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).mask *
            ((Nat.factorial n : ZMod q) • castPoly kp.sk.1)⟩ =
          (Nat.factorial n : ZMod t) • x.msg := by
        have hph : (⟨0, (Nat.factorial n : ZMod q) •
            (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).body -
            (BGV.encrypt t (castPoly kp.sk.1) a e x.msg).mask *
              ((Nat.factorial n : ZMod q) • castPoly kp.sk.1)⟩ : Ciphertext d q).phase 0 =
            castPoly ((Nat.factorial n : ℤ) • centerLiftPoly x.msg +
              (t : ℤ) • ((Nat.factorial n : ℤ) • e')) := by
          rw [Ciphertext.phase, mul_zero, sub_zero, mul_smul_comm, ← smul_sub,
            ← Ciphertext.phase, BGV.phase_encrypt, ← BGV.castPoly_smul_nat, smul_add,
            smul_comm (Nat.factorial n : ℤ) (t : ℤ)]
          by_cases htq : (t : ZMod q) = 0
          · simp only [e', htq, ↓reduceIte, smul_zero, map_add, BGV.castPoly_smul_nat, zero_smul,
              map_zero]
          · simp only [e', htq, ↓reduceIte]
        have hres := BGV.decrypt_correct 0 _ ((Nat.factorial n : ℤ) • centerLiftPoly x.msg)
          ((Nat.factorial n : ℤ) • e') hph fun l => by
            have hsc := BGV.abs_natSmul_coeffs_le (t := Nat.factorial n)
              (BGV.abs_encrypt_phase_le x.msg he') l
            have hx := of_decide_eq_true x.admissible
            have hle : Nat.factorial n * (t / 2 + t * P.freshErrBd) ≤
                Nat.factorial n ^ 2 * (t / 2 + t * x.errBd) :=
              Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _)
                (Nat.add_le_add_left (Nat.mul_le_mul_left t hx.1) _)
            have hlt_nat : 2 * (Nat.factorial n * (t / 2 + t * P.freshErrBd)) < q :=
              (Nat.mul_le_mul_left 2 (hle.trans (Nat.le_add_right _ _))).trans_lt hx.2.2
            have hlt : (2 : ℤ) * ((Nat.factorial n * (t / 2 + t * P.freshErrBd) : ℕ) : ℤ) < q :=
              by exact_mod_cast hlt_nat
            rw [← smul_comm (Nat.factorial n : ℤ) (t : ℤ), ← smul_add]
            exact (mul_le_mul_of_nonneg_left hsc (by decide : (0 : ℤ) ≤ 2)).trans_lt hlt
        simpa only [map_zsmul, castPoly_centerLiftPoly, ← Int.cast_smul_eq_zsmul (ZMod t),
          Int.cast_natCast] using hres
      rw [hdec, smul_smul]
      change (((ZMod.unitOfCoprime (Nat.factorial n) hcop)⁻¹ *
        ZMod.unitOfCoprime (Nat.factorial n) hcop : (ZMod t)ˣ).val • x.msg) = x.msg
      rw [inv_mul_cancel, Units.val_one, one_smul]

/-! ### 3. Shamir BFV Collective Refresh (`η = 1`, Depth-Independent Reset) -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the Shamir BFV
collective-refresh threshold matching `shamirBfvRefresh_decrypt_eq`. -/
@[expose] def shamirBFVRefreshAdmissible (t : ℕ) {d q k n : ℕ}
    (P : ShamirRefreshParams d q k n) (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (Nat.factorial n ^ 2 * errBd + P.S.card * Nat.factorial n ^ 2 * P.smudgeBd) +
      (q % t) * ((Nat.factorial n ^ 2 + P.S.card * Nat.factorial n ^ 2) * (t - 1))) < q)

/-- Fault-tolerant `(k + 1)`-of-`n` Shamir collective-refresh leveled BFV `ApproxHEScheme`
exposing the combined mod-`q` refresh channel under fixed keygen shares. -/
@[expose] noncomputable def shamirBFVRefreshScheme (t : ℕ) [NeZero t] {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n))
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme
      (Option (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C)
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
      ShamirRLWEOp (Option (ShamirRefreshModQDecOut d q n (Negacyclic (ZMod t) d) P.S C)) where
  keyGen := secretLaw.bind fun s =>
    (PMF.uniformOfFintype
      (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).bind fun r =>
      (PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod q) d)).bind fun crsA =>
        (PMF.iid errorIntLaw P.ksLen).map fun e_rlk =>
          ⟨⟨fun i => shamirShare P.hkn P.hnq r (castPoly s) i.val,
            kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA e_rlk⟩, (s, r)⟩
  enc _ sk msg :=
    match msg with
    | none => PMF.pure none
    | some x => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        errorIntLaw.map fun e => some (x.errBd, BFV.encrypt t (castPoly sk.1) a e x.msg)
  evalPlain := shamirRLWEEvalPlain (shamirBFVRefreshAdmissible t P)
    (shamirBFVRawStep q t (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd))
  evalCt pk := shamirRLWEEvalCt (shamirBFVRefreshAdmissible t P)
    (shamirBFVRawStep q t (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd))
    (BFV.mul t P.b P.ksLen pk.rlk)
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (shamirRefreshModQDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
          (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd P.S C
          (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1)) lct).map some

/-- Plaintext-only ideal decryption simulator for `shamirBFVRefreshScheme`. -/
@[expose] noncomputable def shamirBFVRefreshIdealDec (t : ℕ) [NeZero t] {d q k n : ℕ}
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n))
    (_pk : ShamirRLWEPublicKey d q P.ksLen C)
    (msg : Option (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d))) :
    PMF (Option (ShamirRefreshModQDecOut d q n (Negacyclic (ZMod t) d) P.S C)) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (shamirRefreshModQIdealDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
        (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd P.S C
        ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)).map some

/-- Preservation of the tracked BFV phase-error invariant across `ShamirRLWEOp` (requiring no
`[NeZero t]` and guarding secret and relinearization-key bounds strictly on
`op = .mul → t ≠ 0 →`). -/
theorem validShamirBFVRefreshPair_eval (t : ℕ) {d q k n : ℕ} {C : Finset (Fin n)}
    (P : ShamirRefreshParams d q k n) {pk : ShamirRLWEPublicKey d q P.ksLen C}
    {s : Negacyclic ℤ d} (op : ShamirRLWEOp)
    (hs : op = .mul → t ≠ 0 → ∀ l : Fin d, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hrlk : op = .mul → t ≠ 0 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly s) (castPoly s ^ 2) pk.rlk e_rlk ∧
      ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ))
    (ms : List (Option
      (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d))))
    (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdmissiblePair fun m b c => ∃ v : Negacyclic ℤ d,
        BFV.PhaseRel t (castPoly s) c (BFV.plainLift m) v ∧
        ∀ l : Fin d, |v.coeffs l| ≤ (b : ℤ)) ms cts) :
    ValidAdmissiblePair (fun m b c => ∃ v : Negacyclic ℤ d,
        BFV.PhaseRel t (castPoly s) c (BFV.plainLift m) v ∧
        ∀ l : Fin d, |v.coeffs l| ≤ (b : ℤ))
      (shamirRLWEEvalPlain (shamirBFVRefreshAdmissible t P)
        (shamirBFVRawStep q t (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd)) op ms)
      (shamirRLWEEvalCt (shamirBFVRefreshAdmissible t P)
        (shamirBFVRawStep q t (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd))
        (BFV.mul t P.b P.ksLen pk.rlk) op cts) := by
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) (lt_trans P.hkn P.hnq))⟩
  exact validShamirPairWith_eval (shamirBFVRefreshAdmissible t P)
    (shamirBFVRawStep q t (BFV.mulNoise d t q P.b P.ksLen P.kskBd P.secretBd))
    (BFV.mul t P.b P.ksLen pk.rlk) _ op
    (fun _ m _ c₁ b _ _ ⟨v₁, hp₁, hv₁⟩ hb => by
      cases hb
      exact ⟨_, BFV.phase_neg_noise_le _ c₁ m v₁ hp₁ hv₁⟩)
    (fun _ m₁ m₂ _ _ c₁ c₂ b _ _ _ ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ hb => by
      cases hb
      exact ⟨_, BFV.phase_add_noise_le _ c₁ c₂ m₁ m₂ v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩)
    (fun hop m₁ m₂ b₁ b₂ c₁ c₂ b _ _ _ ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ hb => by
      cases hb
      by_cases ht0 : t = 0
      · subst ht0
        have hrs0 : ∀ p : Negacyclic ℤ d, roundScalePoly 0 q p = 0 := fun p =>
          Negacyclic.ext (funext fun _ => by simp [coeffs_roundScalePoly])
        have hmul0 : BFV.mul 0 P.b P.ksLen pk.rlk c₁ c₂ = 0 := by
          refine Ciphertext.ext ?_ ?_ <;>
            simp [BFV.mul, BFV.tensorMul, BFV.tensorMulInt, QuadCiphertext.map, relin,
              keySwitch, keySwitchWith, hrs0, polyDecomp_zero]
        exact ⟨0, by simp [BFV.PhaseRel, hmul0, BFV.delta], fun _ => by simp⟩
      · obtain ⟨e_rlk, hk, herlk⟩ := hrlk hop ht0
        exact BFV.mul_phaseRel_le P.b P.ksLen P.kskBd P.secretBd b₁ b₂ P.q_le_gadget s
          (hs hop ht0) pk.rlk e_rlk hk herlk ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩)
    ms cts h

/-- Statistical simulation of `shamirBFVRefreshScheme.dec` against `shamirBFVRefreshIdealDec` for
any honest participant `h ∈ P.S \ C`. -/
theorem closeTo_shamirBFVRefreshDec_ideal (t : ℕ) [NeZero t] {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S)
    (hhC : h ∉ C) (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : ShamirRLWEPublicKey d q P.ksLen C)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (x : AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d))
    (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly sk.1) lct (BFV.plainLift x.msg) e)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    CloseTo
      ((shamirBFVRefreshScheme t P C secretLaw errorIntLaw).dec sk (some (b, lct)))
      (shamirBFVRefreshIdealDec t P C pk (some x))
      ((((d * (lagrangeQuot n P.S h).natAbs * x.errBd : ℕ) : ℝ≥0) /
        (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) :=
  (closeTo_shamirRefreshModQDec_ideal P.hkn P.hnq 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) sk.2 (castPoly sk.1) P.S C P.hS h hhS hhC lct
    ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) e
    (by simpa only [BFV.PhaseRel, Nat.cast_one, one_smul] using hph) (fun _ => he)).map some

/-- Depth-independent noise reset and exact `BFV.decrypt` recovery for `shamirBfvRefreshCombine`
under `x.admissible` (guarding `ht : d ≠ 0 → t ≠ 0` and `hQ : d ≠ 0 → t ≠ 1 → ...`). -/
theorem shamirBFVRefresh_noiseReset_decrypt_eq (t : ℕ) {d q Q k n B₁ : ℕ} [Fact q.Prime]
    (ht : d ≠ 0 → t ≠ 0) (hcop : Nat.Coprime (Nat.factorial n) t)
    (P : ShamirRefreshParams d q k n)
    (sk : Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)))
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i ∈ P.S, (ThresholdRSA.lagrangeInt n P.S i : ZMod Q) • s'_share i =
      (Nat.factorial n : ZMod Q) • s')
    (x : AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d))
    (lct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (e : Negacyclic ℤ d) (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly sk.1) lct (BFV.plainLift x.msg) e)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ))
    (he₀ : ∀ i ∈ P.S, ∀ l : Fin d, |(e₀ i).coeffs l| ≤ (P.smudgeBd : ℤ))
    (he₁ : ∀ i ∈ P.S, ∀ l : Fin d, |(e₁ i).coeffs l| ≤ (B₁ : ℤ))
    (hQ : d ≠ 0 → t ≠ 1 → 2 * (t * shamirBfvRefreshNoiseBound t Q n P.S.card B₁ +
      (Q % t) * (Nat.factorial n ^ 2 * (t - 1))) < Q) :
    let out := shamirBfvRefreshCombine t P.S lct a'
      (fun i => shamirBfvRefreshShare0 n t lct
        (shamirShare P.hkn P.hnq sk.2 (castPoly sk.1) i) (u i) (e₀ i))
      (fun i => shamirBfvRefreshShare1 n t a' (s'_share i) (u i) (e₁ i))
    (∃ e_out : Negacyclic ℤ d,
      BFV.PhaseRel t s' out (((Nat.factorial n ^ 2 : ℕ) : ℤ) • BFV.plainLift x.msg) e_out ∧
      ∀ l : Fin d, |e_out.coeffs l| ≤ (shamirBfvRefreshNoiseBound t Q n P.S.card B₁ : ℤ)) ∧
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BFV.decrypt t s' out = x.msg := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨⟨0, Negacyclic.ext (funext fun l => Fin.elim0 l), fun l => Fin.elim0 l⟩,
      Negacyclic.ext (funext fun l => Fin.elim0 l)⟩
  · have : NeZero t := ⟨ht hd⟩
    refine ⟨shamirBfvRefresh_phase_and_noise_le P.hkn P.hnq sk.2 (castPoly sk.1) P.S P.hS s'
        s'_share hs' lct a' x.msg e u e₀ e₁ hph he he₀ he₁
        (fun _ => (of_decide_eq_true x.admissible).2.2), ?_⟩
    by_cases ht1 : t = 1
    · subst ht1
      exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
    · exact shamirBfvRefresh_decrypt_eq P.hkn P.hnq hcop sk.2 (castPoly sk.1) P.S P.hS s' s'_share
        hs' lct a' x.msg e u e₀ e₁ hph he he₀ he₁
        (fun _ => (of_decide_eq_true x.admissible).2.2) (fun hd' => hQ hd' ht1)

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `shamirBFVRefreshScheme` with honest
participant `h ∈ P.S \ C`. -/
theorem indCPADAdvantage_shamirBFVRefreshScheme_le (t : ℕ) [NeZero t] {d q k n : ℕ} [Fact q.Prime]
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ P.S)
    (hhC : h ∉ C) (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary
      (Option (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic (ZMod t) d) P.S C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (shamirBFVRefreshScheme t P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (shamirBFVRefreshScheme t P C secretLaw errorIntLaw)
        (shamirBFVRefreshIdealDec t P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * (lagrangeQuot n P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_option_le (shamirBFVRefreshScheme t P C secretLaw errorIntLaw)
    (shamirBFVRefreshIdealDec t P C)
    (fun pk sk => (∀ l, |sk.1.coeffs l| ≤ (P.secretBd : ℤ)) ∧
      ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
        IsKSK P.b (castPoly sk.1) (castPoly sk.1 ^ 2) pk.rlk e_rlk ∧
        ∀ j l, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ))
    (fun sk => ValidAdmissiblePair fun m b c => ∃ v : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly sk.1) c (BFV.plainLift m) v ∧
      ∀ l : Fin d, |v.coeffs l| ≤ (b : ℤ))
    AdmissibleMsg.errBd (d * (lagrangeQuot n P.S h).natAbs) P.maxErrBd
    (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun kp hkp => by
      dsimp only [shamirBFVRefreshScheme] at hkp
      supp_cases hkp with ⟨s, hs_mem, r, crsA, e_rlk, he_mem, rfl⟩
      exact ⟨hs s hs_mem, e_rlk, isKSK_kskEncrypt P.b (castPoly s) (castPoly s ^ 2) crsA e_rlk,
        fun j => hksk _ ((PMF.mem_support_iid_iff _ _).mp he_mem j)⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ _ hct => by
      dsimp only [shamirBFVRefreshScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      exact ⟨rfl, e, BFV.phase_encrypt t _ a e x.msg, fun l =>
        (hfresh e he l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h =>
      validShamirBFVRefreshPair_eval t P op (fun _ _ => hpk.1) (fun _ _ => hpk.2) ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x ⟨eb, lct⟩ _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      simpa only [mul_assoc] using closeTo_shamirBFVRefreshDec_ideal t P C h hhS hhC
        secretLaw errorIntLaw pk sk x eb lct e hph he)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-- Pivot-free `(n!) ^ 2` corollary of `indCPADAdvantage_shamirBFVRefreshScheme_le` whenever
`¬ P.S ⊆ C`. -/
theorem indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq (t : ℕ) [NeZero t] {d q k n : ℕ}
    [Fact q.Prime] (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (hSC : ¬ P.S ⊆ C)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary
      (Option (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic (ZMod t) d) P.S C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (shamirBFVRefreshScheme t P C secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (shamirBFVRefreshScheme t P C secretLaw errorIntLaw)
        (shamirBFVRefreshIdealDec t P C) A +
        2 * (q_D : ℝ≥0) *
          (((d * Nat.factorial n ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  exact (indCPADAdvantage_shamirBFVRefreshScheme_le t P C h hhS hhC secretLaw errorIntLaw
    hs hfresh hksk A hq).trans (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (lagrangeQuot_coeff_bound_le P.S h)) zero_le) _) _)

/-- `0`-decryption-query distinguisher for a qualified corrupt coalition `C` against
`shamirBFVRefreshScheme`. -/
@[expose] def shamirBFVRefreshQualifiedDistinguisher (t : ℕ) {d q k n : ℕ}
    (hcop : Nat.Coprime (Nat.factorial n) t) (P : ShamirRefreshParams d q k n)
    (C : Finset (Fin n))
    (x₀ x₁ : AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)) :
    INDCPADAdversary
      (Option (AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)))
      (Option (ℕ × Ciphertext d q)) (ShamirRLWEPublicKey d q P.ksLen C) ShamirRLWEOp
      (Option (ShamirRefreshModQDecOut d q n (Negacyclic (ZMod t) d) P.S C)) :=
  shamirCoalitionDistinguisher C ShamirRLWEPublicKey.corruptShares
    (fun ph => (((ZMod.unitOfCoprime (Nat.factorial n) hcop)⁻¹ : (ZMod t)ˣ) : ZMod t) •
      BFV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `shamirBFVRefreshQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_shamirBFVRefreshQualifiedDistinguisher (t : ℕ) {d q k n : ℕ}
    (hcop : Nat.Coprime (Nat.factorial n) t) (P : ShamirRefreshParams d q k n)
    (C : Finset (Fin n))
    (x₀ x₁ : AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d)) :
    DecQueryBounded (shamirBFVRefreshQualifiedDistinguisher t hcop P C x₀ x₁) 0 :=
  decQueryBounded_shamirCoalitionDistinguisher C ShamirRLWEPublicKey.corruptShares _ x₀ x₁ x₁.msg

/-- Exact `0`-query qualified-coalition separation for `shamirBFVRefreshScheme`: when
`k + 1 ≤ C.card` and `x₀.msg ≠ x₁.msg`, `shamirBFVRefreshQualifiedDistinguisher` wins with
advantage `1` regardless of `P.smudgeBd`. -/
theorem indCPADAdvantage_shamirBFVRefresh_qualified_eq_one (t : ℕ) [NeZero t] {d q k n : ℕ}
    [Fact q.Prime] (hcop : Nat.Coprime (Nat.factorial n) t)
    (P : ShamirRefreshParams d q k n) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : AdmissibleMsg (shamirBFVRefreshAdmissible t P) (Negacyclic (ZMod t) d))
    (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (shamirBFVRefreshScheme t P C secretLaw errorIntLaw)
      (shamirBFVRefreshQualifiedDistinguisher t hcop P C x₀ x₁) = 1 := by
  refine indCPADAdvantage_shamirCoalition_eq_one P.hkn P.hnq C hC
    (shamirBFVRefreshScheme t P C secretLaw errorIntLaw) ShamirRLWEPublicKey.corruptShares _
    AdmissibleMsg.msg x₀ x₁ hne
    (fun kp hkp => by
      dsimp only [shamirBFVRefreshScheme] at hkp
      supp_cases hkp with ⟨_, _, _, _, _, _, rfl⟩
      rfl)
    fun kp _ x _ ct hct => by
      dsimp only [shamirBFVRefreshScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      refine ⟨x.errBd, BFV.encrypt t (castPoly kp.sk.1) a e x.msg, rfl, ?_⟩
      have hfac : Nat.factorial n ≤ Nat.factorial n ^ 2 := Nat.le_self_pow two_ne_zero _
      have hdec : BFV.decrypt t 0 ⟨0, (Nat.factorial n : ZMod q) •
          (BFV.encrypt t (castPoly kp.sk.1) a e x.msg).body -
          (BFV.encrypt t (castPoly kp.sk.1) a e x.msg).mask *
            ((Nat.factorial n : ZMod q) • castPoly kp.sk.1)⟩ =
          castPoly (q := t) ((Nat.factorial n : ℤ) • BFV.plainLift x.msg) := by
        refine BFV.decrypt_correct_int 0 _ ((Nat.factorial n : ℤ) • BFV.plainLift x.msg)
          ((Nat.factorial n : ℤ) • e)
          (by
            rw [Ciphertext.phase, mul_zero, sub_zero, mul_smul_comm, ← smul_sub,
              ← Ciphertext.phase, BFV.phase_encrypt, ← BGV.castPoly_smul_nat, smul_add]
            dsimp only
            rw [smul_comm (Nat.factorial n : ℤ) (BFV.delta q t : ℤ)]) fun l => ?_
        have hx := of_decide_eq_true x.admissible
        have hm_le := BGV.abs_natSmul_coeffs_le (t := Nat.factorial n)
          (BFV.abs_plainLift_le x.msg) l
        have hv_le := BGV.abs_natSmul_coeffs_le (t := Nat.factorial n) (hfresh e he) l
        have hlt_nat : 2 * (t * (Nat.factorial n * P.freshErrBd) +
            (q % t) * (Nat.factorial n * (t - 1))) < q :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add
            (Nat.mul_le_mul_left t ((Nat.mul_le_mul hfac hx.1).trans
              (Nat.le_add_right _ (P.S.card * Nat.factorial n ^ 2 * P.smudgeBd))))
            (Nat.mul_le_mul_left (q % t) (Nat.mul_le_mul_right (t - 1)
              (hfac.trans (Nat.le_add_right _ (P.S.card * Nat.factorial n ^ 2))))))) hx.2.2
        have hsum : (t : ℤ) * |((Nat.factorial n : ℤ) • e).coeffs l| +
            ((q % t : ℕ) : ℤ) * |((Nat.factorial n : ℤ) • BFV.plainLift x.msg).coeffs l| ≤
            ((t * (Nat.factorial n * P.freshErrBd) +
              (q % t) * (Nat.factorial n * (t - 1)) : ℕ) : ℤ) := by
          push_cast
          exact add_le_add (mul_le_mul_of_nonneg_left hv_le (Int.natCast_nonneg t))
            (mul_le_mul_of_nonneg_left hm_le (Int.natCast_nonneg (q % t)))
        exact (mul_le_mul_of_nonneg_left hsum (by decide : (0 : ℤ) ≤ 2)).trans_lt
          (by exact_mod_cast hlt_nat)
      rw [hdec, map_zsmul, BFV.castPoly_plainLift, ← Int.cast_smul_eq_zsmul (ZMod t),
        Int.cast_natCast, smul_smul]
      change (((ZMod.unitOfCoprime (Nat.factorial n) hcop)⁻¹ *
        ZMod.unitOfCoprime (Nat.factorial n) hcop : (ZMod t)ˣ).val • x.msg) = x.msg
      rw [inv_mul_cancel, Units.val_one, one_smul]

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem witShamirRefPrime : Nat.Prime 754974721 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩,
      ⟨754974721, 11, 3 :: 3 :: 5 :: List.replicate 24 2⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

private def witShamirRefParams : ShamirRefreshParams 2 754974721 1 3 where
  hkn := by norm_num
  hnq := by norm_num
  b := 8
  ksLen := 4
  q_le_gadget := by norm_num
  S := {0, 1}
  hS := by decide
  secretBd := 1
  kskBd := 1
  freshErrBd := 1
  maxErrBd := 2500
  smudgeBd := 1000000

private def witShamirBGVRefMsg1 :
    AdmissibleMsg (shamirBGVRefreshAdmissible 5 1000 witShamirRefParams)
      (Negacyclic (ZMod 5) 2) :=
  ⟨1, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [shamirBGVRefreshAdmissible, witShamirRefParams, Nat.factorial]⟩

private def witShamirBGVRefMsg2 :
    AdmissibleMsg (shamirBGVRefreshAdmissible 5 1000 witShamirRefParams)
      (Negacyclic (ZMod 5) 2) :=
  ⟨1, Negacyclic.ofCoeffs ![1, 1],
    by norm_num [shamirBGVRefreshAdmissible, witShamirRefParams, Nat.factorial]⟩

private def witShamirBFVRefMsg1 :
    AdmissibleMsg (shamirBFVRefreshAdmissible 5 witShamirRefParams)
      (Negacyclic (ZMod 5) 2) :=
  ⟨200, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [shamirBFVRefreshAdmissible, witShamirRefParams, Nat.factorial]⟩

private def witShamirBFVRefMsg2 :
    AdmissibleMsg (shamirBFVRefreshAdmissible 5 witShamirRefParams)
      (Negacyclic (ZMod 5) 2) :=
  ⟨200, Negacyclic.ofCoeffs ![1, 1],
    by norm_num [shamirBFVRefreshAdmissible, witShamirRefParams, Nat.factorial]⟩

-- W1a (BGV): fault-tolerant `k = 1, n = 3, S = {0, 1}` (party `2` offline), `C = {0}`,
-- honest pivot `h = 1 ∈ S \ C`, prime `q = Q = 754974721`, `t = 5`, `B_u = 1000`,
-- `smudgeBd = 1000000`: verifies `shamirRefresh_bgvDecrypt_eq`, `CloseTo < 1`, and `1`-query
-- `IND-CPA^D` slack `< 1 / 5` with `A₁` issuing equal-message `.enc` then `.dec 0` (exercising
-- `scheme.dec`).
private example :
    let _hq : Fact (Nat.Prime 754974721) := ⟨witShamirRefPrime⟩
    let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
    let law := polyUniformPMF 2 1
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let s' : Negacyclic (ZMod 754974721) 2 := Negacyclic.ofCoeffs ![2, 1]
    let r : Fin 2 → Shamir.Randomness
        (Shamir.zmodShamirParams witShamirRefParams.hkn witShamirRefParams.hnq) := fun _ _ => 7
    let sh := shamirShare witShamirRefParams.hkn witShamirRefParams.hnq r (castPoly s)
    let sh' := shamirShare witShamirRefParams.hkn witShamirRefParams.hnq r s'
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let lct : Ciphertext 2 754974721 :=
      ⟨Negacyclic.ofCoeffs ![3, 5],
       Negacyclic.ofCoeffs ![3, 5] * castPoly s +
         castPoly (centerLiftPoly witShamirBGVRefMsg1.msg + (5 : ℤ) • e)⟩
    let pk : ShamirRLWEPublicKey 2 754974721 4 {0} :=
      ⟨fun i => sh i.val, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let A₁ : INDCPADAdversary
        (Option (AdmissibleMsg (shamirBGVRefreshAdmissible 5 1000 witShamirRefParams)
          (Negacyclic (ZMod 5) 2)))
        (Option (ℕ × Ciphertext 2 754974721)) (ShamirRLWEPublicKey 2 754974721 4 {0})
        ShamirRLWEOp (Option (ShamirRefreshModQDecOut 2 754974721 3 (Negacyclic ℤ 2) {0, 1} {0}))
      := fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witShamirBGVRefMsg1) (some witShamirBGVRefMsg1))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod 5)ˣ) : ZMod 5) •
      BGV.decrypt 5 s' (shamirRefreshCombine {0, 1} lct (Negacyclic.ofCoeffs ![7, 9])
        (fun i => shamirRefreshShare0 3 5 lct (sh i) e e)
        (fun i => shamirRefreshShare1 3 5 (Negacyclic.ofCoeffs ![7, 9]) (sh' i) e e)) =
      witShamirBGVRefMsg1.msg ∧
    CloseTo ((shamirBGVRefreshScheme 5 1000 witShamirRefParams {0} law law).dec (s, r)
        (some (1, lct)))
      (shamirBGVRefreshIdealDec 5 1000 witShamirRefParams {0} pk (some witShamirBGVRefMsg1))
      ((((2 * (lagrangeQuot 3 {0, 1} 1).natAbs * 1 : ℕ) : ℝ≥0) / (2 * 1000000 + 1 : ℝ≥0) : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirRefParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * 1000000 + 1 : ℝ≥0)) < 1 / 5 ∧
    indCPADAdvantage (shamirBGVRefreshScheme 5 1000 witShamirRefParams {0} law law) A₁ ≤
      indCPADSimAdvantage (shamirBGVRefreshScheme 5 1000 witShamirRefParams {0} law law)
        (shamirBGVRefreshIdealDec 5 1000 witShamirRefParams {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirRefParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * 1000000 + 1 : ℝ≥0)) := by
  intro _hq hcop law s s' r sh sh' e lct pk A₁
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hph : lct.phase (castPoly s) =
      castPoly (centerLiftPoly witShamirBGVRefMsg1.msg + (5 : ℤ) • e) := by
    simp [Ciphertext.phase, lct]
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some witShamirBGVRefMsg1) (some witShamirBGVRefMsg1))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have hdec := shamirBGVRefresh_bgvDecrypt_eq 5 1000 (Q := 754974721) (B₁ := 1)
    (fun _ => by decide) hcop witShamirRefParams (s, r) s' sh'
    (sum_lagrangeInt_smul_shamirShare witShamirRefParams.hkn witShamirRefParams.hnq r s' {0, 1}
      (by decide))
    witShamirBGVRefMsg1 lct (Negacyclic.ofCoeffs ![7, 9]) e (fun _ => e) (fun _ => e) (fun _ => e)
    hph he (fun _ _ l => (he l).trans (by decide)) (fun _ _ l => (he l).trans (by decide))
    (fun _ _ => he) (fun _ _ => by decide)
  have h1 := indCPADAdvantage_shamirBGVRefreshScheme_le_factorial_sq 5 1000 witShamirRefParams {0}
    (by decide) law law (fun _ => hlaw) (fun _ => hlaw) A₁ hq₁
  refine ⟨hdec,
    closeTo_shamirBGVRefreshDec_ideal 5 1000 witShamirRefParams {0} 1 (by decide) (by decide)
      law law pk (s, r) witShamirBGVRefMsg1 1 lct e hph (fun _ => he),
    by norm_num [witShamirRefParams, Nat.factorial],
    by
      rw [show (witShamirRefParams.smudgeBd : ℝ≥0) = 1000000 by norm_num [witShamirRefParams]] at h1
      simpa only [Nat.cast_one] using h1⟩

-- W1a' (BFV): fault-tolerant `k = 1, n = 3, S = {0, 1}` (party `2` offline), `C = {0}`,
-- honest pivot `h = 1 ∈ S \ C`, prime `q = 754974721`, target `Q = 2 ^ 16`, `t = 5`, `B₁ = 1`:
-- resets noise from `200` down to `shamirBfvRefreshNoiseBound 5 (2 ^ 16) 3 2 1 = 180 < 200`,
-- verifies exact `BFV.decrypt`, `CloseTo < 1`, and `1`-query `IND-CPA^D` slack `< 1 / 5` with
-- `A₁` issuing equal-message `.enc` then `.dec 0` (exercising `scheme.dec`).
private example :
    let _hq : Fact (Nat.Prime 754974721) := ⟨witShamirRefPrime⟩
    let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
    let law := polyUniformPMF 2 1
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let s' : Negacyclic (ZMod (2 ^ 16)) 2 := Negacyclic.ofCoeffs ![2, 1]
    let r : Fin 2 → Shamir.Randomness
        (Shamir.zmodShamirParams witShamirRefParams.hkn witShamirRefParams.hnq) := fun _ _ => 7
    let sh := shamirShare witShamirRefParams.hkn witShamirRefParams.hnq r (castPoly s)
    let sh' : Fin 3 → Negacyclic (ZMod (2 ^ 16)) 2 := ![s', s', 0]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let u : Fin 3 → Negacyclic (ZMod 5) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0], 0]
    let lct : Ciphertext 2 754974721 :=
      BFV.encrypt 5 (castPoly s) (Negacyclic.ofCoeffs ![3, 5]) e witShamirBFVRefMsg1.msg
    let pk : ShamirRLWEPublicKey 2 754974721 4 {0} :=
      ⟨fun i => sh i.val, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let A₁ : INDCPADAdversary
        (Option (AdmissibleMsg (shamirBFVRefreshAdmissible 5 witShamirRefParams)
          (Negacyclic (ZMod 5) 2)))
        (Option (ℕ × Ciphertext 2 754974721)) (ShamirRLWEPublicKey 2 754974721 4 {0})
        ShamirRLWEOp
        (Option (ShamirRefreshModQDecOut 2 754974721 3 (Negacyclic (ZMod 5) 2) {0, 1} {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witShamirBFVRefMsg1) (some witShamirBFVRefMsg1))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let out := shamirBfvRefreshCombine 5 {0, 1} lct (Negacyclic.ofCoeffs ![7, 9])
      (fun i => shamirBfvRefreshShare0 3 5 lct (sh i) (u i) e)
      (fun i => shamirBfvRefreshShare1 3 5 (Negacyclic.ofCoeffs ![7, 9]) (sh' i) (u i) e)
    shamirBfvRefreshNoiseBound 5 (2 ^ 16) 3 2 1 = 180 ∧
    shamirBfvRefreshNoiseBound 5 (2 ^ 16) 3 2 1 < 200 ∧
    (∃ e_out,
      BFV.PhaseRel 5 s' out
        (((Nat.factorial 3 ^ 2 : ℕ) : ℤ) • BFV.plainLift witShamirBFVRefMsg1.msg) e_out ∧
      ∀ l, |e_out.coeffs l| ≤ (shamirBfvRefreshNoiseBound 5 (2 ^ 16) 3 2 1 : ℤ)) ∧
    (((ZMod.unitOfCoprime (Nat.factorial 3 ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod 5)ˣ) : ZMod 5) •
      BFV.decrypt 5 s' out = witShamirBFVRefMsg1.msg ∧
    CloseTo ((shamirBFVRefreshScheme 5 witShamirRefParams {0} law law).dec (s, r) (some (200, lct)))
      (shamirBFVRefreshIdealDec 5 witShamirRefParams {0} pk (some witShamirBFVRefMsg1))
      ((((2 * (lagrangeQuot 3 {0, 1} 1).natAbs * 200 : ℕ) : ℝ≥0) /
        (2 * 1000000 + 1 : ℝ≥0) : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirRefParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * 1000000 + 1 : ℝ≥0)) < 1 / 5 ∧
    indCPADAdvantage (shamirBFVRefreshScheme 5 witShamirRefParams {0} law law) A₁ ≤
      indCPADSimAdvantage (shamirBFVRefreshScheme 5 witShamirRefParams {0} law law)
        (shamirBFVRefreshIdealDec 5 witShamirRefParams {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 * Nat.factorial 3 ^ 2 * witShamirRefParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * 1000000 + 1 : ℝ≥0)) := by
  intro _hq hcop law s s' r sh sh' e u lct pk A₁ out
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some witShamirBFVRefMsg1) (some witShamirBFVRefMsg1))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have hs' : ∑ i ∈ ({0, 1} : Finset (Fin 3)),
      (ThresholdRSA.lagrangeInt 3 {0, 1} i : ZMod (2 ^ 16)) • sh' i =
      (Nat.factorial 3 : ZMod (2 ^ 16)) • s' := by
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    dsimp only [sh', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← add_smul]
    refine congrArg (· • s') ?_
    decide
  have hnr := shamirBFVRefresh_noiseReset_decrypt_eq 5 (Q := 2 ^ 16) (B₁ := 1)
    (fun _ => by decide) hcop witShamirRefParams (s, r) s' sh' hs'
    witShamirBFVRefMsg1 lct (Negacyclic.ofCoeffs ![7, 9]) e u (fun _ => e) (fun _ => e)
    (BFV.phase_encrypt 5 _ _ e _) (fun l => (he l).trans (by decide))
    (fun _ _ l => (he l).trans (by decide)) (fun _ _ => he) (fun _ _ => by decide)
  have h1 := indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq 5 witShamirRefParams {0}
    (by decide) law law hlaw hlaw hlaw A₁ hq₁
  refine ⟨by decide, by decide, hnr.1, hnr.2,
    closeTo_shamirBFVRefreshDec_ideal 5 witShamirRefParams {0} 1 (by decide) (by decide)
      law law pk (s, r) witShamirBFVRefMsg1 200 lct e (BFV.phase_encrypt 5 _ _ e _)
      (fun l => (he l).trans (by decide)),
    by norm_num [witShamirRefParams, Nat.factorial],
    by
      rw [show (witShamirRefParams.smudgeBd : ℝ≥0) = 1000000 by norm_num [witShamirRefParams]] at h1
      simpa only [Nat.cast_one] using h1⟩

-- W1b: exact `0`-query qualified-coalition (`C = {0, 1}`, `k + 1 = 2 ≤ C.card`) separation
-- (`Adv = 1`) for both BGV and BFV despite `B_u = 1000` and `smudgeBd = 1000000`.
private example :
    let _hq : Fact (Nat.Prime 754974721) := ⟨witShamirRefPrime⟩
    let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
    let law := polyUniformPMF 2 1
    DecQueryBounded (shamirBGVRefreshQualifiedDistinguisher 5 1000 hcop witShamirRefParams {0, 1}
      witShamirBGVRefMsg1 witShamirBGVRefMsg2) 0 ∧
    indCPADAdvantage (shamirBGVRefreshScheme 5 1000 witShamirRefParams {0, 1} law law)
      (shamirBGVRefreshQualifiedDistinguisher 5 1000 hcop witShamirRefParams {0, 1}
        witShamirBGVRefMsg1 witShamirBGVRefMsg2) = 1 ∧
    DecQueryBounded (shamirBFVRefreshQualifiedDistinguisher 5 hcop witShamirRefParams {0, 1}
      witShamirBFVRefMsg1 witShamirBFVRefMsg2) 0 ∧
    indCPADAdvantage (shamirBFVRefreshScheme 5 witShamirRefParams {0, 1} law law)
      (shamirBFVRefreshQualifiedDistinguisher 5 hcop witShamirRefParams {0, 1}
        witShamirBFVRefMsg1 witShamirBFVRefMsg2) = 1 := by
  intro _hq hcop law
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  exact ⟨decQueryBounded_shamirBGVRefreshQualifiedDistinguisher 5 1000 hcop witShamirRefParams
      {0, 1} witShamirBGVRefMsg1 witShamirBGVRefMsg2,
    indCPADAdvantage_shamirBGVRefresh_qualified_eq_one 5 1000 hcop witShamirRefParams {0, 1}
      (by decide) law law (fun _ => hlaw) witShamirBGVRefMsg1 witShamirBGVRefMsg2 (by decide),
    decQueryBounded_shamirBFVRefreshQualifiedDistinguisher 5 hcop witShamirRefParams {0, 1}
      witShamirBFVRefMsg1 witShamirBFVRefMsg2,
    indCPADAdvantage_shamirBFVRefresh_qualified_eq_one 5 hcop witShamirRefParams {0, 1}
      (by decide) law law hlaw witShamirBFVRefMsg1 witShamirBFVRefMsg2 (by decide)⟩

-- W2: boundary regimes (`d = 0`, `t = 1`, `C = ∅`, and `t = 0` for `validShamir*RefreshPair_eval`).
private example :
    let _hq : Fact (Nat.Prime 754974721) := ⟨witShamirRefPrime⟩
    let P_d0 : ShamirRefreshParams 0 754974721 1 3 :=
      ⟨by norm_num, by norm_num, 8, 4, by norm_num, {0, 1}, by decide, 0, 0, 0, 0, 0⟩
    let law0 := polyUniformPMF 0 0
    let law2 := polyUniformPMF 2 1
    let A_bgv0 : INDCPADAdversary
        (Option (AdmissibleMsg (shamirBGVRefreshAdmissible 1 0 P_d0)
          (Negacyclic (ZMod 1) 0)))
        (Option (ℕ × Ciphertext 0 754974721)) (ShamirRLWEPublicKey 0 754974721 4 ∅)
        ShamirRLWEOp (Option (ShamirRefreshModQDecOut 0 754974721 3 (Negacyclic ℤ 0) {0, 1} ∅)) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A_bfv0 : INDCPADAdversary
        (Option (AdmissibleMsg (shamirBFVRefreshAdmissible 1 P_d0) (Negacyclic (ZMod 1) 0)))
        (Option (ℕ × Ciphertext 0 754974721)) (ShamirRLWEPublicKey 0 754974721 4 ∅)
        ShamirRLWEOp
        (Option (ShamirRefreshModQDecOut 0 754974721 3 (Negacyclic (ZMod 1) 0) {0, 1} ∅)) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A_empty : INDCPADAdversary
        (Option (AdmissibleMsg (shamirBFVRefreshAdmissible 5 witShamirRefParams)
          (Negacyclic (ZMod 5) 2)))
        (Option (ℕ × Ciphertext 2 754974721)) (ShamirRLWEPublicKey 2 754974721 4 ∅)
        ShamirRLWEOp
        (Option (ShamirRefreshModQDecOut 2 754974721 3 (Negacyclic (ZMod 5) 2) {0, 1} ∅)) :=
      fun _ => pure true
    ValidAdmissiblePair (fun (m : Negacyclic (ZMod 0) 0) b (c : Ciphertext 0 754974721) =>
        ∃ e : Negacyclic ℤ 0,
        c.phase (castPoly (0 : Negacyclic ℤ 0)) = castPoly (centerLiftPoly m + (0 : ℤ) • e) ∧
        ∀ l : Fin 0, |e.coeffs l| ≤ (b : ℤ))
      (shamirRLWEEvalPlain (shamirBGVRefreshAdmissible 0 0 P_d0)
        (shamirBGVRawStep 0 0 P_d0.ksLen P_d0.b P_d0.kskBd) .add [])
      (shamirRLWEEvalCt (shamirBGVRefreshAdmissible 0 0 P_d0)
        (shamirBGVRawStep 0 0 P_d0.ksLen P_d0.b P_d0.kskBd)
        (mulRelin P_d0.b P_d0.ksLen ⟨fun _ => ⟨0, 0⟩⟩) .add []) ∧
    ValidAdmissiblePair (fun (m : Negacyclic (ZMod 0) 0) b (c : Ciphertext 0 754974721) =>
        ∃ v : Negacyclic ℤ 0,
        BFV.PhaseRel 0 (castPoly (0 : Negacyclic ℤ 0)) c (BFV.plainLift m) v ∧
        ∀ l : Fin 0, |v.coeffs l| ≤ (b : ℤ))
      (shamirRLWEEvalPlain (shamirBFVRefreshAdmissible 0 P_d0)
        (shamirBFVRawStep 754974721 0
          (BFV.mulNoise 0 0 754974721 P_d0.b P_d0.ksLen P_d0.kskBd P_d0.secretBd)) .add [])
      (shamirRLWEEvalCt (shamirBFVRefreshAdmissible 0 P_d0)
        (shamirBFVRawStep 754974721 0
          (BFV.mulNoise 0 0 754974721 P_d0.b P_d0.ksLen P_d0.kskBd P_d0.secretBd))
        (BFV.mul 0 P_d0.b P_d0.ksLen ⟨fun _ => ⟨0, 0⟩⟩) .add []) ∧
    indCPADAdvantage (shamirBGVRefreshScheme 1 0 P_d0 ∅ law0 law0) A_bgv0 ≤
      indCPADSimAdvantage (shamirBGVRefreshScheme 1 0 P_d0 ∅ law0 law0)
        (shamirBGVRefreshIdealDec 1 0 P_d0 ∅) A_bgv0 + 0 ∧
    indCPADAdvantage (shamirBFVRefreshScheme 1 P_d0 ∅ law0 law0) A_bfv0 ≤
      indCPADSimAdvantage (shamirBFVRefreshScheme 1 P_d0 ∅ law0 law0)
        (shamirBFVRefreshIdealDec 1 P_d0 ∅) A_bfv0 + 0 ∧
    indCPADAdvantage (shamirBFVRefreshScheme 5 witShamirRefParams ∅ law2 law2) A_empty ≤
      indCPADSimAdvantage (shamirBFVRefreshScheme 5 witShamirRefParams ∅ law2 law2)
        (shamirBFVRefreshIdealDec 5 witShamirRefParams ∅) A_empty + 0 := by
  intro _hq P_d0 law0 law2 A_bgv0 A_bfv0 A_empty
  have hlaw0 : ∀ p ∈ law0.support, ∀ l : Fin 0, |p.coeffs l| ≤ (0 : ℤ) := fun _ _ l => Fin.elim0 l
  have hlaw2 : ∀ p ∈ law2.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hqb : DecQueryBounded A_bgv0 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hqf : DecQueryBounded A_bfv0 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hqe : DecQueryBounded A_empty 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨validShamirBGVRefreshPair_eval 0 0 P_d0
      (pk := ⟨fun i => (Finset.notMem_empty _ i.property).elim, ⟨fun _ => ⟨0, 0⟩⟩⟩)
      .add (fun h => by cases h) [] [] List.Forall₂.nil,
    validShamirBFVRefreshPair_eval 0 P_d0
      (pk := ⟨fun i => (Finset.notMem_empty _ i.property).elim, ⟨fun _ => ⟨0, 0⟩⟩⟩)
      .add (fun h => by cases h) (fun h => by cases h) [] [] List.Forall₂.nil,
    by simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using
      indCPADAdvantage_shamirBGVRefreshScheme_le_factorial_sq 1 0 P_d0 ∅ (by decide)
        law0 law0 (fun _ => hlaw0) (fun _ => hlaw0) A_bgv0 hqb,
    by simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using
      indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq 1 P_d0 ∅ (by decide)
        law0 law0 hlaw0 hlaw0 hlaw0 A_bfv0 hqf,
    by simpa only [Nat.cast_zero, zero_mul, mul_zero] using
      indCPADAdvantage_shamirBFVRefreshScheme_le_factorial_sq 5 witShamirRefParams ∅ (by decide)
        law2 law2 hlaw2 hlaw2 hlaw2 A_empty hqe⟩

-- W2' (guarded degenerate regimes): `(η : ZMod q) = 0`, `t = 0` with `op = .mul` on
-- `validShamirBFVRefreshPair_eval`, `t = 1` with `Q = 0` on `shamirBGVRefresh_bgvDecrypt_eq` and
-- `shamirBFVRefresh_noiseReset_decrypt_eq`, and `q = t = 3, n = 1` with unbounded `errorIntLaw` on
-- `qualified_eq_one`.
private example :
    let _hq3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let P_q3 : ShamirRefreshParams 2 3 0 1 :=
      ⟨by norm_num, by norm_num, 2, 1, by norm_num, {0}, by decide, 0, 0, 0, 0, 0⟩
    let r3 : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams P_q3.hkn P_q3.hnq) :=
      fun _ => Fin.elim0
    let big : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![100, 100]
    let ct3 : Ciphertext 2 3 := ⟨0, castPoly ((3 : ℤ) • big)⟩
    let g1 : AdmissibleMsg (shamirBGVRefreshAdmissible 1 0 P_q3) (Negacyclic (ZMod 1) 2) :=
      ⟨0, 0, by decide⟩
    let f1 : AdmissibleMsg (shamirBFVRefreshAdmissible 1 P_q3) (Negacyclic (ZMod 1) 2) :=
      ⟨0, 0, by decide⟩
    let f0 : AdmissibleMsg (shamirBFVRefreshAdmissible 0 P_q3) (Negacyclic (ZMod 0) 2) :=
      ⟨0, 0, by decide⟩
    let g3a : AdmissibleMsg (shamirBGVRefreshAdmissible 3 0 P_q3) (Negacyclic (ZMod 3) 2) :=
      ⟨0, 0, by decide⟩
    let g3b : AdmissibleMsg (shamirBGVRefreshAdmissible 3 0 P_q3) (Negacyclic (ZMod 3) 2) :=
      ⟨0, Negacyclic.ofCoeffs ![1, 0], by decide⟩
    let hcop3 : Nat.Coprime (Nat.factorial 1) 3 := by decide
    let hcop1 : Nat.Coprime (Nat.factorial 1) 1 := by decide
    CloseTo (shamirRefreshModQDecPMFWith 3 (polyUniformPMF 2 0) id 0 {0} ∅
        (shamirShare P_q3.hkn P_q3.hnq r3 0) ct3)
      (shamirRefreshModQIdealDecPMFWith 3 (polyUniformPMF 2 0) id 0 {0} ∅ 0) 0 ∧
    ValidAdmissiblePair (fun (m : Negacyclic (ZMod 0) 2) b (c : Ciphertext 2 3) =>
        ∃ v : Negacyclic ℤ 2,
        BFV.PhaseRel 0 (castPoly big) c (BFV.plainLift m) v ∧
        ∀ l : Fin 2, |v.coeffs l| ≤ (b : ℤ))
      (shamirRLWEEvalPlain (shamirBFVRefreshAdmissible 0 P_q3)
        (shamirBFVRawStep 3 0
          (BFV.mulNoise 2 0 3 P_q3.b P_q3.ksLen P_q3.kskBd P_q3.secretBd))
        .mul [some f0, some f0])
      (shamirRLWEEvalCt (shamirBFVRefreshAdmissible 0 P_q3)
        (shamirBFVRawStep 3 0
          (BFV.mulNoise 2 0 3 P_q3.b P_q3.ksLen P_q3.kskBd P_q3.secretBd))
        (BFV.mul 0 P_q3.b P_q3.ksLen ⟨fun _ => ⟨0, 0⟩⟩)
        .mul [some (0, 0), some (0, 0)]) ∧
    (((ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) (hcop1.pow_left 2))⁻¹ : (ZMod 1)ˣ) : ZMod 1) •
      BGV.decrypt 1 (0 : Negacyclic (ZMod 0) 2) (shamirRefreshCombine {0} 0 0
        (fun i => shamirRefreshShare0 1 1 0 (shamirShare P_q3.hkn P_q3.hnq r3 0 i) 0 0)
        (fun _ => shamirRefreshShare1 1 1 0 0 0 0)) = g1.msg ∧
    (((ZMod.unitOfCoprime (Nat.factorial 1 ^ 2) (hcop1.pow_left 2))⁻¹ : (ZMod 1)ˣ) : ZMod 1) •
      BFV.decrypt 1 (0 : Negacyclic (ZMod 0) 2) (shamirBfvRefreshCombine 1 {0} 0 0
        (fun i => shamirBfvRefreshShare0 1 1 0 (shamirShare P_q3.hkn P_q3.hnq r3 0 i) 0 0)
        (fun _ => shamirBfvRefreshShare1 1 1 0 0 0 0)) = f1.msg ∧
    indCPADAdvantage (shamirBGVRefreshScheme 3 0 P_q3 {0} (polyUniformPMF 2 0)
        (polyUniformPMF 2 100))
      (shamirBGVRefreshQualifiedDistinguisher 3 0 hcop3 P_q3 {0} g3a g3b) = 1 := by
  intro _hq3 P_q3 r3 big ct3 g1 f1 f0 g3a g3b hcop3 hcop1
  refine ⟨by
      simpa only [mul_zero, Nat.cast_zero, zero_div, ENNReal.coe_zero] using
        closeTo_shamirRefreshModQDec_ideal (B_e := 0) P_q3.hkn P_q3.hnq 3
          (polyUniformPMF 2 0) id r3 0 {0} ∅ (by decide) 0 (by decide) (by decide) ct3 0 big
          (by simp [Ciphertext.phase, ct3]) (fun h => absurd (by decide : (3 : ZMod 3) = 0) h),
    validShamirBFVRefreshPair_eval 0 P_q3
      (pk := ⟨fun i => (Finset.notMem_empty _ i.property).elim, ⟨fun _ => ⟨0, 0⟩⟩⟩)
      .mul (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      [some f0, some f0] [some (0, 0), some (0, 0)]
      (List.Forall₂.cons ⟨rfl, 0, by simp [BFV.PhaseRel, BFV.delta], fun _ => by simp⟩
        (List.Forall₂.cons ⟨rfl, 0, by simp [BFV.PhaseRel, BFV.delta], fun _ => by simp⟩
          List.Forall₂.nil)),
    shamirBGVRefresh_bgvDecrypt_eq 1 0 (Q := 0) (B₁ := 0) (fun _ => by decide) hcop1
      P_q3 (0, r3) 0 (fun _ => 0) (by simp) g1 0 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by
        ext l
        simp [Ciphertext.phase, g1, centerLiftPoly])
      (fun _ => by simp [g1]) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ h => absurd rfl h),
    (shamirBFVRefresh_noiseReset_decrypt_eq 1 (Q := 0) (B₁ := 0) (fun _ => by decide) hcop1
      P_q3 (0, r3) 0 (fun _ => 0) (by simp) f1 0 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (by simp [BFV.PhaseRel, BFV.delta, f1]) (fun _ => by simp [f1]) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ h => absurd rfl h)).2,
    indCPADAdvantage_shamirBGVRefresh_qualified_eq_one 3 0 hcop3 P_q3 {0} (by decide)
      (polyUniformPMF 2 0) (polyUniformPMF 2 100) (fun h => absurd (by decide : (3 : ZMod 3) = 0) h)
      g3a g3b (by decide)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
