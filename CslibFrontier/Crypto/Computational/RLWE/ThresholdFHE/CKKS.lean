/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-Round Threshold CKKS Decryption, Multi-Query Simulation and IND-CPA^D Flooding

Formalizes 1-round threshold approximate decryption and smudging simulation for CKKS over
`Negacyclic (ZMod q) d` on top of `CslibFrontier.Crypto.Computational.RLWE.CKKS` and the threshold
FHE infrastructure in `Decrypt`, `Simulation`, `Shamir`, and `CKKSAndTFHE.INDCPAD`. Background:
threshold FHE decryption and noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], Shamir secret sharing [Shamir1979], CKKS
approximate arithmetic [CheonKimKimSong2017], and IND-CPA^D security for approximate HE
[LiMicciancio2021].

1. **1-round threshold CKKS approximate decryption** (`ckksDecrypt`, `ckksDecrypt_eq`,
   `ckks_decrypt_approx_error_of_sum`, `ckks_replicated_decrypt_approx_error_le`,
   `ckksShamirDecrypt`, `ckksShamirDecrypt_eq`,
   `ckks_shamir_decrypt_approx_error_of_lagrange_le`, `ckks_shamir_decrypt_approx_error_le`):
   supports additive `n`-of-`n`, monotone `AccessStructure` via `replicatedAccessScheme`, and
   `(k + 1)`-of-`n` Shamir sharing (absorbing `(n!) ^ 2` directly into the real scaling factor `Δ`,
   with no `Nat.Coprime (Nat.factorial n) t` requirement).
2. **Multi-query (`Q`-ciphertext) partial-decryption statistical simulation**
   (`ckks_partialDecrypt_multi_closeTo`, `ckks_replicated_partialDecrypt_multi_closeTo`,
   `ckks_shamir_partialDecrypt_multi_closeTo`): reuses `partialDecrypt_multi_closeTo`,
   `replicated_partialDecrypt_multi_closeTo`, and `multiShamir_closeTo` directly at `scale = 1`.
3. **Single-honest-party flooding and `IND-CPA^D` security** (`ckksThresholdDecPMF`,
   `ckksThresholdIdealDecPMF`, `ckksThresholdDecPMF_coeff_error_le`,
   `closeTo_ckksThresholdDec_ideal`, `ckksThresholdFreshScheme`,
   `ckksThresholdFreshScheme_dec_error_le`, `indCPADAdvantage_ckksThresholdFreshScheme_le`):
   for any proper corrupt coalition `C ≠ Finset.univ` whose shares are exposed in `PK`, under
   semi-honest uniform smudging across all `n` parties a single party's smudging polynomial (in
   particular, any honest party) absorbs `e`, yielding a `CloseTo` distance
   `(d * B_e) / (2 * B_sm + 1)` independent of `n` and a concrete `IND-CPA^D`
   statistical-simulation step on fresh encryptions.

## Scope

* Contrast with related library modules:
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean` treats exact 1-round
    BFV/BGV threshold decryption.
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` treats exact Shamir
    BFV/BGV decryption requiring `Nat.Coprime n! t`.
  - `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean` treats generic
    `multiAdditiveReal`/`multiReplicatedReal` simulation at arbitrary `scale`.
  - `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean` instantiates single-key
    `ckksFloodedFreshScheme` (`PK = Unit`).
* `ckksThresholdFreshScheme` covers fresh encryptions (`Op = Empty`) with semi-honest corrupt
  shares exposed in `PK` and yields a concrete `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` statistical-
  simulation step (`s_share` sums to `s`; fresh encryption randomness and smudging randomness are
  conditionally independent given `s_share`), providing no `IsOraclePPT` witness for
  `toPassiveAdversary`, no computational RLWE reduction, no malicious/active corrupt smudging
  noise, no leveled homomorphic `Eval` queries, and no runtime bounds.
* No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.ckksDecrypt`: 1-round additive/replicated threshold CKKS
  approximate decryption via `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirDecrypt`: 1-round Shamir threshold CKKS approximate
  decryption absorbing `(n!) ^ 2` into `Δ`.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdIdealDecPMF`: real and plaintext-only ideal `n`-party
  flooded threshold CKKS decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdFreshScheme`: `n`-party additive threshold CKKS
  `INDCPAD.ApproxHEScheme` exposing corrupt coalition shares `C` in `PK` (`Op = Empty`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.ckksDecrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_decrypt_approx_error_of_sum`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_replicated_decrypt_approx_error_le`: additive and
  monotone access-structure 1-round threshold CKKS decryption specification and error bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksShamirDecrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_shamir_decrypt_approx_error_of_lagrange_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_shamir_decrypt_approx_error_le`: Shamir 1-round threshold
  CKKS decryption specification and `(n!) ^ 2`-canceled error bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckks_partialDecrypt_multi_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_replicated_partialDecrypt_multi_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckks_shamir_partialDecrypt_multi_closeTo`: multi-ciphertext
  `CloseTo` simulation bounds for additive, replicated, and Shamir threshold CKKS.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdDecPMF_coeff_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_ckksThresholdDec_ideal`: support error bound and
  `n`-independent single-honest-party flooding `CloseTo` bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksThresholdFreshScheme_dec_error_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksThresholdFreshScheme_le`: paired
  approximate correctness and `IND-CPA^D` statistical-simulation step for
  `ckksThresholdFreshScheme`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. 1-Round Threshold CKKS Approximate Decryption -/

/-- Final 1-round threshold CKKS approximate decryption from combined partial decryptions (reusing
`CKKS.decrypt`). -/
noncomputable def ckksDecrypt {d q : ℕ} {ι : Type*} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset ι) (ct : Ciphertext d q) (partials : ι → Negacyclic (ZMod q) d) :
    Fin (d / 2) → ℂ :=
  CKKS.decrypt hd Δ 0 ⟨0, combine S ct partials⟩

/-- Exact specification of `ckksDecrypt` as centered decoding of `combine S ct partials`. -/
theorem ckksDecrypt_eq {d q : ℕ} {ι : Type*} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset ι) (ct : Ciphertext d q) (partials : ι → Negacyclic (ZMod q) d) :
    ckksDecrypt hd Δ S ct partials = CKKS.decode hd Δ (centerLiftPoly (combine S ct partials)) := by
  ext j
  simp only [ckksDecrypt, CKKS.decrypt_apply, Ciphertext.phase, mul_zero, sub_zero]

/-- General coalition 1-round threshold CKKS approximate decryption error bound for any additive
sharing `∑ i ∈ S, s_share i = s` with no wrap-around on `m + e - ∑ i ∈ S, e_sm i`. -/
theorem ckks_decrypt_approx_error_of_sum {d q B_e B_sm : ℕ} {ι : Type*}
    (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (S : Finset ι)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : ι → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hnowrap : ∀ r : Fin d, |((m + e - ∑ i ∈ S, e_sm i).coeffs r : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksDecrypt hd Δ S ct (fun i => partialScaled 1 ct (s_share i) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  let v := m + e - ∑ i ∈ S, e_sm i
  have hph0 : Ciphertext.phase 0
      ⟨0, combine S ct fun i => partialScaled 1 ct (s_share i) (e_sm i)⟩ = castPoly v := by
    rw [Ciphertext.phase, mul_zero, sub_zero, combine_scaled_eq S 1 s s_share hs ct e_sm, hphase,
      one_smul, map_sub]
  refine CKKS.decrypt_approx_error_le hd hΔ 0 _ v target hph0 hnowrap (fun j' => ?_) j
  have hrew : CKKS.embedInt hd v j' - (Δ : ℂ) * target j' =
      (CKKS.embedInt hd m j' - (Δ : ℂ) * target j') +
        CKKS.embedInt hd (e - ∑ i ∈ S, e_sm i) j' := by
    rw [show v = m + (e - ∑ i ∈ S, e_sm i) by simp only [v]; ring, map_add, Pi.add_apply]
    ring
  have herr_bd : ∀ r : Fin d,
      |((e - ∑ i ∈ S, e_sm i).coeffs r : ℝ)| ≤ (B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ) := by
    intro r
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    have hsum : |((∑ i ∈ S, e_sm i).coeffs r : ℝ)| ≤ (S.card : ℝ) * (B_sm : ℝ) := by
      exact_mod_cast abs_sum_poly_le S e_sm hsm r
    exact (abs_sub _ _).trans (add_le_add (by exact_mod_cast he r) hsum)
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add (hm j') (CKKS.norm_embedInt_le hd _ herr_bd j'))

/-- General monotone access structure 1-round threshold CKKS decryption bound via
`replicatedAccessScheme` and `replicatedEffectiveShare`. -/
theorem ckks_replicated_decrypt_approx_error_le {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d q B_e B_sm : ℕ} (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (m e : Negacyclic ℤ d) (e_sm : Party → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hnowrap : ∀ k : Fin d, |((m + e - ∑ i ∈ S, e_sm i).coeffs k : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksDecrypt hd Δ S ct (fun i => partialScaled 1 ct
        (replicatedEffectiveShare A S hS i ((replicatedAccessScheme A _ hempty).share r s i))
        (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ :=
  ckks_decrypt_approx_error_of_sum hd hΔ S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct m e e_sm target hphase hm he hsm hnowrap j

/-- Final 1-round Shamir threshold CKKS decryption from `shamirCombine`, absorbing `(n!) ^ 2` into
the real scaling factor `Δ` without requiring `Nat.Coprime (Nat.factorial n) t`. -/
noncomputable def ckksShamirDecrypt {d q n : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset (Fin n)) (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    Fin (d / 2) → ℂ :=
  CKKS.decrypt hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ) 0 ⟨0, shamirCombine S ct partials⟩

/-- Exact specification of `ckksShamirDecrypt` as centered decoding at scale `(n!) ^ 2 * Δ`. -/
theorem ckksShamirDecrypt_eq {d q n : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (S : Finset (Fin n)) (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    ckksShamirDecrypt hd Δ S ct partials =
      CKKS.decode hd (((Nat.factorial n ^ 2 : ℕ) : ℝ) * Δ)
        (centerLiftPoly (shamirCombine S ct partials)) := by
  ext j
  simp only [ckksShamirDecrypt, CKKS.decrypt_apply, Ciphertext.phase, mul_zero, sub_zero]

/-- Tight Lagrange-weighted 1-round Shamir threshold CKKS approximate decryption bound. -/
theorem ckks_shamir_decrypt_approx_error_of_lagrange_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    let N : ℕ := Nat.factorial n ^ 2
    let L_sum : ℕ := ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs
    ‖ckksShamirDecrypt hd Δ S ct
        (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) j - target j‖ ≤
      ((N : ℝ) * ε_m + (d : ℝ) * ((N : ℝ) * (B_e : ℝ) + (L_sum : ℝ) * (B_sm : ℝ))) /
        ((N : ℝ) * Δ) := by
  let N : ℕ := Nat.factorial n ^ 2
  let err_poly : Negacyclic ℤ d :=
    (N : ℤ) • e - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  let v : Negacyclic ℤ d := (N : ℤ) • (m + e) -
    ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hΔ' : (0 : ℝ) < (N : ℝ) * Δ := mul_pos hN_pos hΔ
  have hph0 : Ciphertext.phase 0
      ⟨0, shamirCombine S ct fun i =>
        shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)⟩ = castPoly v := by
    rw [Ciphertext.phase, mul_zero, sub_zero,
      shamirCombine_scaled_eq 1 hkn hnq r s S hS ct e_sm, hphase, one_smul]
    dsimp only [v]
    rw [map_sub, BGV.castPoly_smul_nat]
  refine CKKS.decrypt_approx_error_le hd hΔ' 0 _ v target hph0 hnowrap (fun j' => ?_) j
  have hrew : CKKS.embedInt hd v j' - ((((N : ℝ) * Δ : ℝ)) : ℂ) * target j' =
      ((N : ℂ) * (CKKS.embedInt hd m j' - (Δ : ℂ) * target j')) +
        CKKS.embedInt hd err_poly j' := by
    rw [show v = (N : ℤ) • m + err_poly by simp only [v, err_poly, smul_add]; ring,
      map_add, Pi.add_apply, map_zsmul, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have herr_bd : ∀ l : Fin d, |((err_poly.coeffs l : ℝ))| ≤
      (N : ℝ) * (B_e : ℝ) + ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) *
        (B_sm : ℝ) := by
    intro l
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_sum, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hsum : |((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℤ) : ℝ)| ≤
        ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) * (B_sm : ℝ) := by
      have h1 : |∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l| ≤
          ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℤ) * (B_sm : ℤ) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs]
        exact mul_le_mul_of_nonneg_left (hsm i hi l) (Nat.cast_nonneg _)
      simpa only [← Int.cast_abs, Int.cast_mul, Int.cast_natCast] using
        (Int.cast_le (R := ℝ).mpr h1)
    exact (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast he l) (Nat.cast_nonneg _)) hsum)
  have hmN : ‖(N : ℂ) * (CKKS.embedInt hd m j' - (Δ : ℂ) * target j')‖ ≤ (N : ℝ) * ε_m := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hm j') (Nat.cast_nonneg _)
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add hmN (CKKS.norm_embedInt_le hd _ herr_bd j'))

/-- Clean `(n!) ^ 2`-canceled 1-round Shamir threshold CKKS approximate decryption bound:
bounding each `|lagrangeInt n S i| ≤ (n!) ^ 2` via `abs_lagrangeInt_le` cancels `(n!) ^ 2` from
the numerator and denominator. -/
theorem ckks_shamir_decrypt_approx_error_le {d q k n B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {ε_m : ℝ}
    (hphase : ct.phase s = castPoly (m + e))
    (hm : ∀ j : Fin (d / 2), ‖CKKS.embedInt hd m j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ l : Fin d, |(((Nat.factorial n ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2)
    (j : Fin (d / 2)) :
    ‖ckksShamirDecrypt hd Δ S ct
        (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  have hlag := ckks_shamir_decrypt_approx_error_of_lagrange_le hkn hnq hd hΔ S hS r s ct m e
    e_sm target hphase hm he hsm hnowrap j
  let N : ℕ := Nat.factorial n ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_le : (∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) ≤ S.card * N := by
    calc ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs
        ≤ ∑ _i ∈ S, N := Finset.sum_le_sum fun i _ =>
          Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le (abs_lagrangeInt_le n S i))
      _ = S.card * N := by simp
  have hnum : ((N : ℝ) * ε_m + (d : ℝ) * ((N : ℝ) * (B_e : ℝ) +
        ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) * (B_sm : ℝ))) /
      ((N : ℝ) * Δ) ≤ (ε_m + (d : ℝ) * ((B_e : ℝ) + (S.card : ℝ) * (B_sm : ℝ))) / Δ := by
    have hL_R : ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) ≤
        (S.card : ℝ) * (N : ℝ) := by
      exact_mod_cast hL_le
    have hprod : (d : ℝ) * ((∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i).natAbs : ℕ) : ℝ) *
        (B_sm : ℝ) * Δ ≤ (d : ℝ) * ((S.card : ℝ) * (N : ℝ)) * (B_sm : ℝ) * Δ := by
      gcongr
    rw [div_le_div_iff₀ (mul_pos hN_pos hΔ) hΔ]
    linarith [hprod]
  exact hlag.trans hnum

/-! ### 2. Multi-Query (`Q`-Ciphertext) Partial-Decryption Statistical Simulation -/

private theorem ofReal_smudging_eq_coe (d B_e B_sm : ℕ) :
    ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1)) =
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.coe_div (by positivity),
    ← Nat.cast_mul, ENNReal.ofReal_natCast, ENNReal.coe_natCast,
    show (2 * (B_sm : ℝ) + 1 : ℝ) = ((2 * B_sm + 1 : ℕ) : ℝ) by push_cast; rfl,
    show (2 * (B_sm : ℝ≥0) + 1 : ℝ≥0) = ((2 * B_sm + 1 : ℕ) : ℝ≥0) by push_cast; rfl,
    ENNReal.ofReal_natCast, ENNReal.coe_natCast]

/-- Multi-query additive `n`-of-`n` partial-decryption statistical simulation for CKKS, reusing
`partialDecrypt_multi_closeTo` directly at `scale = 1`. -/
theorem ckks_partialDecrypt_multi_closeTo {d q n Q B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (ms errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = castPoly (ms k + errs k))
    (he : ∀ k : Fin Q, ∀ r : Fin d, |(errs k).coeffs r| ≤ (B_e k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal 1 B_sm s cts C)
      (multiAdditiveSim 1 B_sm cts (fun k => castPoly (ms k)) C hC)
      (∑ k : Fin Q, ((((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  simpa only [ofReal_smudging_eq_coe] using
    partialDecrypt_multi_closeTo (B_sm := B_sm) 1 s cts (fun k => castPoly (ms k)) errs B_e
      (fun k => by simpa only [map_add, one_smul] using hphase k) he C hC

/-- Multi-query monotone access-structure partial-decryption statistical simulation for CKKS via
`replicatedAccessScheme`, reusing `replicated_partialDecrypt_multi_closeTo` at `scale = 1`. -/
theorem ckks_replicated_partialDecrypt_multi_closeTo {Party : Type*} [Fintype Party]
    [DecidableEq Party] {d q Q B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (ms errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = castPoly (ms k + errs k))
    (he : ∀ k : Fin Q, ∀ r : Fin d, |(errs k).coeffs r| ≤ (B_e k : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS 1 B_sm s cts C)
      (multiReplicatedSim A S hS 1 B_sm cts (fun k => castPoly (ms k)) C hC)
      (∑ k : Fin Q, ((((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  simpa only [ofReal_smudging_eq_coe] using
    replicated_partialDecrypt_multi_closeTo (B_sm := B_sm) A hempty S hS 1 s cts
      (fun k => castPoly (ms k)) errs B_e
      (fun k => by simpa only [map_add, one_smul] using hphase k) he C hC

/-- Multi-query `(k + 1)`-of-`n` Shamir partial-decryption statistical simulation for CKKS, reusing
`multiShamir_closeTo` directly at `scale = 1`. -/
theorem ckks_shamir_partialDecrypt_multi_closeTo {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (ms errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ∀ cIdx : Fin Q, (cts cIdx).phase s = castPoly (ms cIdx + errs cIdx))
    (he : ∀ cIdx : Fin Q, ∀ r : Fin d, |(errs cIdx).coeffs r| ≤ (B_e cIdx : ℤ)) :
    CloseTo (multiShamirReal hkn hnq 1 B_sm s cts S C)
      (multiShamirSim hkn hnq 1 B_sm cts (fun cIdx => castPoly (ms cIdx)) S C L hCL)
      (∑ cIdx : Fin Q,
        ((((S \ C).card * d * Nat.factorial n ^ 2 * B_e cIdx : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) :=
  multiShamir_closeTo hkn hnq 1 B_sm s cts (fun cIdx => castPoly (ms cIdx)) errs B_e S C L
    hCL hL (fun cIdx => by simpa only [map_add, one_smul] using hphase cIdx) he

/-! ### 3. Single-Honest-Party Additive Flooding and IND-CPA^D Security (`C ⊂ Fin n`) -/

/-- Real `n`-party additive threshold CKKS flooded decryption distribution: draws independent
uniform smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` from `polyUniformPMF d B_sm`,
evaluates `partialScaled 1 ct (s_share i) (e_sm i)`, and outputs `centerLiftPoly` of the combined
ciphertext phase. -/
noncomputable def ckksThresholdDecPMF {d q n : ℕ} (B_sm : ℕ)
    (s_share : Fin n → Negacyclic (ZMod q) d) (ct : Ciphertext d q) : PMF (Negacyclic ℤ d) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    centerLiftPoly (combine Finset.univ ct fun i => partialScaled 1 ct (s_share i) (e_sm i))

/-- Ideal plaintext-only threshold CKKS flooded decryption simulator: draws fresh independent
smudging polynomials `e_sm : Fin n → Negacyclic ℤ d` and outputs `m.poly - ∑ i, e_sm i` without
using `s_share` or `ct`. -/
noncomputable def ckksThresholdIdealDecPMF {d M_max n : ℕ} (B_sm : ℕ)
    (m : BoundedPoly d M_max) : PMF (Negacyclic ℤ d) :=
  (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
    m.poly - ∑ i : Fin n, e_sm i

private theorem mem_support_pi_polyUniformPMF {d B_sm n : ℕ}
    {e_sm : Fin n → Negacyclic ℤ d}
    (he : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support)
    (i : Fin n) (r : Fin d) : |(e_sm i).coeffs r| ≤ (B_sm : ℤ) := by
  have hi : e_sm i ∈ (polyUniformPMF d B_sm).support := by
    rw [PMF.mem_support_iff] at he ⊢
    rw [piFintype_apply] at he
    exact (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ i)
  exact (mem_support_polyUniformPMF d B_sm (e_sm i)).mp hi r

private theorem centerLiftPoly_threshold_combine_eq {d q n M_max B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    {e_sm : Fin n → Negacyclic ℤ d}
    (hsm : e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support) :
    centerLiftPoly (combine Finset.univ ct fun i => partialScaled 1 ct (s_share i) (e_sm i)) =
      m.poly + e - ∑ i : Fin n, e_sm i := by
  rw [combine_scaled_eq Finset.univ 1 s s_share hs ct e_sm, hphase, one_smul, ← map_sub,
    add_sub_assoc]
  refine CKKS.centerLiftPoly_castPoly_eq_of_real fun r => ?_
  have hsum : |((∑ i : Fin n, e_sm i).coeffs r : ℝ)| ≤ (n : ℝ) * (B_sm : ℝ) := by
    have hbd := abs_sum_poly_le Finset.univ e_sm
      (fun i _ r' => mem_support_pi_polyUniformPMF hsm i r') r
    exact_mod_cast (hbd.trans_eq (by simp))
  rw [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply, Int.cast_add,
    Int.cast_sub]
  have htri :
      |((m.poly.coeffs r : ℝ) + ((e.coeffs r : ℝ) - ((∑ i : Fin n, e_sm i).coeffs r : ℝ)))| ≤
        |(m.poly.coeffs r : ℝ)| +
          (|(e.coeffs r : ℝ)| + |((∑ i : Fin n, e_sm i).coeffs r : ℝ)|) := by
    linarith [abs_add_le (m.poly.coeffs r : ℝ)
        ((e.coeffs r : ℝ) - ((∑ i : Fin n, e_sm i).coeffs r : ℝ)),
      abs_sub (e.coeffs r : ℝ) ((∑ i : Fin n, e_sm i).coeffs r : ℝ)]
  cast_linarith [m.bound r, he r, hsum, hnowrap, htri]

/-- Support-level coefficientwise and decoded-slot approximate correctness of
`ckksThresholdDecPMF`: under `2 * (M_max + B_e + n * B_sm) < q`, every supported output `y`
satisfies `|(y - m.poly).coeffs r| ≤ B_e + n * B_sm` and `CKKS.decode` error
`≤ d * (B_e + n * B_sm) / Δ`. -/
theorem ckksThresholdDecPMF_coeff_error_le {d q n M_max B_e B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    {y : Negacyclic ℤ d} (hy : y ∈ (ckksThresholdDecPMF B_sm s_share ct).support) :
    (∀ r : Fin d, |(y - m.poly).coeffs r| ≤ (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ)) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m.poly j‖ ≤
        (d : ℝ) * ((B_e : ℝ) + (n : ℝ) * (B_sm : ℝ)) / Δ) := by
  rw [ckksThresholdDecPMF] at hy
  obtain ⟨e_sm, hsm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  rw [centerLiftPoly_threshold_combine_eq s s_share hs ct m e hphase he hnowrap hsm]
  have hcoeff : ∀ r : Fin d,
      |((m.poly + e - ∑ i : Fin n, e_sm i - m.poly).coeffs r)| ≤
        (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ) := by
    intro r
    rw [show m.poly + e - ∑ i : Fin n, e_sm i - m.poly = e - ∑ i : Fin n, e_sm i by ring,
      Negacyclic.coeffs_sub, Pi.sub_apply]
    have hsum := abs_sum_poly_le Finset.univ e_sm
      (fun i _ r' => mem_support_pi_polyUniformPMF hsm i r') r
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    exact (abs_sub _ _).trans (add_le_add (he r) hsum)
  refine ⟨hcoeff, fun hd Δ hΔ j => ?_⟩
  rw [CKKS.decode_apply, CKKS.decode_apply, ← CKKS.embedInt_apply, ← CKKS.embedInt_apply,
    ← mul_sub, ← Pi.sub_apply, ← map_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hΔ, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  exact CKKS.norm_embedInt_le hd _ (fun r => by exact_mod_cast hcoeff r) j

/-- Single-party flooding statistical-closeness bound: under semi-honest uniform smudging across
all `n` parties, a single party's smudging polynomial (pivoting on party `0`) absorbs `e` while all
remaining `e_sm i` match identically in real and ideal executions, making the `CloseTo` distance
`(d * B_e) / (2 * B_sm + 1)` independent of `n`. In particular, when `C ≠ Finset.univ`, any
single honest party suffices. -/
theorem closeTo_ckksThresholdDec_ideal {d q n M_max B_e B_sm : ℕ} [NeZero n]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : BoundedPoly d M_max) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m.poly + e))
    (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q) :
    CloseTo (ckksThresholdDecPMF B_sm s_share ct)
      (ckksThresholdIdealDecPMF (n := n) B_sm m)
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have hmap_real : ckksThresholdDecPMF B_sm s_share ct =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        m.poly + e - ∑ i : Fin n, e_sm i := by
    rw [ckksThresholdDecPMF]
    exact PMF.map_congr_on_support _ _ _ fun e_sm hsm =>
      centerLiftPoly_threshold_combine_eq s s_share hs ct m e hphase he hnowrap hsm
  let x₀ : ↥(Finset.univ : Finset (Fin n)) := ⟨0, Finset.mem_univ _⟩
  have hpi_univ : (piFintype fun _ : Fin n => polyUniformPMF d B_sm) =
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B_sm).map
        (fun f i => f ⟨i, Finset.mem_univ i⟩) := by
    ext w
    rw [PMF.map_apply, tsum_eq_single (fun i => w i.val)]
    · simp only [piFintype_apply, ite_true]
      exact (Fintype.prod_equiv ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl,
        fun _ => rfl⟩ (fun i => polyUniformPMF d B_sm (w i.val))
        (fun i => polyUniformPMF d B_sm (w i)) fun _ => rfl).symm
    · intro f hf
      have hne : w ≠ fun i => f ⟨i, Finset.mem_univ i⟩ :=
        fun h => hf (funext fun ⟨i, _⟩ => congrFun h.symm i)
      simp [hne]
  have hsum_comb (z : Negacyclic ℤ d)
      (e_rem : ↥((Finset.univ : Finset (Fin n)).erase x₀.val) → Negacyclic ℤ d) :
      ∑ i : Fin n, combineFinsetElem x₀ z e_rem ⟨i, Finset.mem_univ i⟩ =
        z + ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀.val)]
    refine congrArg₂ (· + ·) (by simp [combineFinsetElem]) ?_
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).erase x₀.val)
        (fun i => combineFinsetElem x₀ z e_rem ⟨i, Finset.mem_univ i⟩)]
    simp only [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    have hne : (⟨j, Finset.mem_univ j⟩ : ↥(Finset.univ : Finset (Fin n))) ≠ x₀ :=
      fun h => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val h)
    simp [combineFinsetElem, hne]
  rw [hmap_real, ckksThresholdIdealDecPMF, hpi_univ,
    piFintype_finset_eq_bind_erase x₀ (fun _ => polyUniformPMF d B_sm)]
  simp only [_root_.PMF.map_bind]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  simp only [_root_.PMF.map_comp, Function.comp_def, hsum_comb]
  let g : Negacyclic ℤ d → Negacyclic ℤ d :=
    fun x => (m.poly - ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j) - x
  have hL : (polyUniformPMF d B_sm).map
      (fun z => m.poly + e -
        (z + ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j)) =
      ((polyUniformPMF d B_sm).map (· - e)).map g := by
    rw [_root_.PMF.map_comp]
    congr 1
    funext z
    dsimp only [Function.comp_def, g]
    abel
  have hR : (polyUniformPMF d B_sm).map
      (fun z => m.poly - (z + ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j)) =
      (polyUniformPMF d B_sm).map g := by
    congr 1
    funext z
    dsimp only [g]
    abel
  rw [hL, hR]
  have hsm := (polySmudging_sub_closeTo (B_sm := B_sm) e he).symm.map g
  rw [ofReal_smudging_eq_coe] at hsm
  exact hsm

/-- `n`-party additive threshold CKKS `INDCPAD.ApproxHEScheme` over `BoundedPoly d M_max`
(`Op = Empty`): samples `s ~ secretLaw`, additively splits `s` into `s_share : Fin n → _`,
exposes the corrupt coalition's shares `(i : C) → Negacyclic (ZMod q) d` in `PK`, encrypts under
`∑ i, s_share i` with fresh noise from `errorIntLaw`, and decrypts via `ckksThresholdDecPMF`. -/
noncomputable def ckksThresholdFreshScheme {d q M_max n : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) (B_sm : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (BoundedPoly d M_max) (Ciphertext d q)
      ((i : C) → Negacyclic (ZMod q) d) (Fin n → Negacyclic (ZMod q) d)
      Empty (Negacyclic ℤ d) where
  keyGen :=
    have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
    secretLaw.bind fun s =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).map fun shares =>
        ⟨fun i : C => shares i.val, shares⟩
  enc _ s_share m := do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorIntLaw
    return CKKS.encrypt (∑ i : Fin n, s_share i) a m.poly e
  evalPlain op _ := op.elim
  evalCt _ op _ := op.elim
  dec s_share ct := ckksThresholdDecPMF B_sm s_share ct

/-- Paired approximate correctness of `ckksThresholdFreshScheme` on fresh encryptions: under
`‖e‖_∞ ≤ B_e` and `2 * (M_max + B_e + n * B_sm) < q`, every supported ciphertext `ct` and
threshold decryption output `y` satisfy coefficientwise error `≤ B_e + n * B_sm` and `CKKS.decode`
error `≤ d * (B_e + n * B_sm) / Δ`. -/
theorem ckksThresholdFreshScheme_dec_error_le {d q M_max n B_e B_sm : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    (s_C : (i : C) → Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (m : BoundedPoly d M_max) {ct : Ciphertext d q}
    (hct : ct ∈ ((ckksThresholdFreshScheme C hC B_sm secretLaw errorIntLaw).enc
      s_C s_share m).support)
    {y : Negacyclic ℤ d}
    (hy : y ∈ ((ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw
      errorIntLaw).dec s_share ct).support) :
    (∀ r : Fin d, |(y - m.poly).coeffs r| ≤ (B_e : ℤ) + (n : ℤ) * (B_sm : ℤ)) ∧
    (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
      ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ m.poly j‖ ≤
        (d : ℝ) * ((B_e : ℝ) + (n : ℝ) * (B_sm : ℝ)) / Δ) := by
  dsimp only [ckksThresholdFreshScheme] at hct hy
  supp_cases hct with ⟨a, e, he, rfl⟩
  exact ckksThresholdDecPMF_coeff_error_le (∑ i : Fin n, s_share i) s_share rfl _ m e
    (CKKS.phase_encrypt _ _ _ _) (herr e he) hnowrap hy

/-- Concrete `n`-party additive threshold CKKS `IND-CPA^D` statistical-simulation lemma
(`PK` exposes corrupt shares on `C ≠ Finset.univ`, `Op = Empty`, fresh encryptions and smudging
noise are conditionally independent given `s_share`): this is a concrete
`Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` step, not an end-to-end computational `IND-CPA^D` security
theorem. When `‖e‖_∞ ≤ B_e` and `2 * (M_max + B_e + n * B_sm) < q`, any `q_D`-decryption-query
adversary's `IND-CPA^D` advantage is bounded by `indCPADSimAdvantage` plus
`2 * q_D * ((d * B_e) / (2 * B_sm + 1))` (with per-query flooding distance independent of `n`). -/
theorem indCPADAdvantage_ckksThresholdFreshScheme_le {d q M_max n B_e B_sm : ℕ} [NeZero q]
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ))
    (hnowrap : 2 * (M_max + B_e + n * B_sm) < q)
    (A : INDCPADAdversary (BoundedPoly d M_max) (Ciphertext d q)
      ((i : C) → Negacyclic (ZMod q) d) Empty (Negacyclic ℤ d))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
        A ≤
      indCPADSimAdvantage
          (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
          (fun _ m => ckksThresholdIdealDecPMF (n := n) B_sm m) A +
        2 * (q_D : ℝ≥0) * ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) := by
  have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
  let Inv : ((i : C) → Negacyclic (ZMod q) d) → (Fin n → Negacyclic (ZMod q) d) → Bool →
      INDCPADState (BoundedPoly d M_max) (Ciphertext d q) → Prop :=
    fun _ s_share b st => ∀ entry ∈ st.entries, ∃ e : Negacyclic ℤ d,
      entry.ct.phase (∑ i : Fin n, s_share i) =
        castPoly ((if b then entry.msg1 else entry.msg0).poly + e) ∧
      ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)
  have hcontract :
      INDCPADSmudgingContract
        (ckksThresholdFreshScheme (M_max := M_max) C hC B_sm secretLaw errorIntLaw)
        (fun _ m => ckksThresholdIdealDecPMF (n := n) B_sm m) Inv
        (((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) :=
    { init := fun _ _ _ entry hmem => by simp at hmem
      enc := fun b kp _ st m₀ m₁ ct hst hct entry hmem => by
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hst entry hmem
        · dsimp only [ckksThresholdFreshScheme] at hct
          supp_cases hct with ⟨a, e, he, rfl⟩
          exact ⟨e, CKKS.phase_encrypt _ _ _ _, herr e he⟩
      eval := fun _ _ _ _ op _ _ _ _ => op.elim
      dec := fun b kp _ st idx entry hst hidx heq => by
        obtain ⟨e, hph, he_bd⟩ := hst entry (List.mem_of_getElem? hidx)
        have hmsg : (if b then entry.msg1 else entry.msg0) = entry.msg0 := by
          cases b <;> simp [heq]
        rw [hmsg] at hph
        have hc := closeTo_ckksThresholdDec_ideal (∑ i : Fin n, kp.sk i) kp.sk rfl entry.ct
          entry.msg0 e hph he_bd hnowrap
        dsimp only [ckksThresholdFreshScheme]
        simpa only [Nat.cast_mul] using hc }
  exact indCPADAdvantage_le_sim_add_two_mul
    (ckksThresholdFreshScheme C hC B_sm secretLaw errorIntLaw)
    (fun _ m => ckksThresholdIdealDecPMF (n := n) B_sm m) Inv
    ((d * B_e : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) hcontract A hq

/-! ### 4. Checked Non-Vacuity Witnesses -/

-- Witness 1a (joint-satisfiability instantiation): non-collapsed `d = 4, n = 3, S = {0, 1}`,
-- prime `q = 65537`, nonzero non-constant `s`, `m`, `e`, `e_sm`, and `Δ = 1000`, instantiating
-- `ckks_decrypt_approx_error_of_sum` with error `< 1`.
private example :
    let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let s₀ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 0, 1, -1]
    let s_share : Fin 3 → Negacyclic (ZMod 65537) 4 :=
      ![s₀, s - s₀, Negacyclic.ofCoeffs ![0, 1, 0, 1]]
    let m : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![10, -5, 3, 2]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e_sm : Fin 3 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![2, -1, 1, -2], Negacyclic.ofCoeffs ![-1, 1, 0, 1],
        Negacyclic.ofCoeffs ![1, 0, -1, 2]]
    let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m e
    let target : Fin 2 → ℂ := fun j => CKKS.decode (by decide : (4 : ℕ) ≠ 0) 1000 m j
    ∀ j : Fin 2, ‖ckksDecrypt (by decide : (4 : ℕ) ≠ 0) 1000 {0, 1} ct
        (fun i => partialScaled 1 ct (s_share i) (e_sm i)) j - target j‖ < 1 := by
  intro s s₀ s_share m e e_sm ct target j
  have hm : ∀ j' : Fin 2,
      ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) m j' - (1000 : ℂ) * target j'‖ ≤ 0 := fun j' => by
    have h1000 : ((1000 : ℝ) : ℂ) = 1000 := by norm_num
    simp only [target, CKKS.decode_apply, CKKS.embedInt_apply, h1000,
      mul_inv_cancel_left₀ (by norm_num : (1000 : ℂ) ≠ 0), sub_self, norm_zero, le_refl]
  have he : ∀ l : Fin 4, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hsm : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ l : Fin 4, |(e_sm i).coeffs l| ≤ (2 : ℤ) := by
    intro i _ l; fin_cases i <;> fin_cases l <;> decide
  have hs : ∑ i ∈ ({0, 1} : Finset (Fin 3)), s_share i = s := by simp [s_share]
  have hnw : ∀ l : Fin 4, |((m + e - ∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| <
      (65537 : ℝ) / 2 := by
    intro l
    have hm_bd : |m.coeffs l| ≤ 10 := by fin_cases l <;> decide
    have hs_bd : |(∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l| ≤ 2 * 2 := by
      simpa using abs_sum_poly_le ({0, 1} : Finset (Fin 3)) e_sm hsm l
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply, Int.cast_sub,
      Int.cast_add]
    have htri : |((m.coeffs l : ℝ) + (e.coeffs l : ℝ)) -
        ((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| ≤
        |(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)| +
          |((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ)| := by
      linarith [abs_sub ((m.coeffs l : ℝ) + (e.coeffs l : ℝ))
          ((∑ i ∈ ({0, 1} : Finset (Fin 3)), e_sm i).coeffs l : ℝ),
        abs_add_le (m.coeffs l : ℝ) (e.coeffs l : ℝ)]
    cast_linarith [hm_bd, he l, hs_bd, htri]
  refine (ckks_decrypt_approx_error_of_sum (B_e := 1) (B_sm := 2) (by decide) (by norm_num)
    {0, 1} s s_share hs ct m e e_sm target (CKKS.phase_encrypt _ _ _ _) hm he hsm hnw j).trans_lt
    (by norm_num [show ({0, 1} : Finset (Fin 3)).card = 2 by decide])

-- Witness 1b (joint-satisfiability instantiation): non-collapsed `d = 4, n = 3, k = 1, S = {0, 1}`,
-- prime `q = 65537`, nonzero non-constant `s`, `m`, `e`, `e_sm`, and `Δ = 1000`, instantiating
-- `ckks_shamir_decrypt_approx_error_le` with error `< 1`.
private example :
    ∃ (_ : Fact (Nat.Prime 65537)),
      let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
      let m : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![10, -5, 3, 2]
      let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
      let e_sm : Fin 3 → Negacyclic ℤ 4 :=
        ![Negacyclic.ofCoeffs ![2, -1, 1, -2], Negacyclic.ofCoeffs ![-1, 1, 0, 1],
          Negacyclic.ofCoeffs ![1, 0, -1, 2]]
      let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m e
      let r : Fin 4 → Shamir.Randomness (Shamir.zmodShamirParams (by decide : 1 < 3)
          (by decide : 3 < 65537)) := fun _ _ => 5
      let target : Fin 2 → ℂ := fun j => CKKS.decode (by decide : (4 : ℕ) ≠ 0) 1000 m j
      ∀ j : Fin 2, ‖ckksShamirDecrypt (by decide : (4 : ℕ) ≠ 0) 1000 {0, 1} ct
          (fun i => shamirPartial 3 1 ct (shamirShare _ _ r s i) (e_sm i)) j - target j‖ < 1 := by
  have hq : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  intro s m e e_sm ct r target j
  have hm : ∀ j' : Fin 2,
      ‖CKKS.embedInt (by decide : (4 : ℕ) ≠ 0) m j' - (1000 : ℂ) * target j'‖ ≤ 0 := fun j' => by
    have h1000 : ((1000 : ℝ) : ℂ) = 1000 := by norm_num
    simp only [target, CKKS.decode_apply, CKKS.embedInt_apply, h1000,
      mul_inv_cancel_left₀ (by norm_num : (1000 : ℂ) ≠ 0), sub_self, norm_zero, le_refl]
  have he : ∀ l : Fin 4, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hsm : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ l : Fin 4, |(e_sm i).coeffs l| ≤ (2 : ℤ) := by
    intro i _ l; fin_cases i <;> fin_cases l <;> decide
  have hnw : ∀ l : Fin 4, |(((Nat.factorial 3 ^ 2 : ℤ) • (m + e) -
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l :
      ℝ)| < (65537 : ℝ) / 2 := by
    intro l
    have hm_bd : |m.coeffs l| ≤ 10 := by fin_cases l <;> decide
    have hsum_bd : |(∑ i ∈ ({0, 1} : Finset (Fin 3)),
        ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l| ≤ 2 * 36 * 2 := by
      rw [Negacyclic.coeffs_sum, Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi => ?_).trans_eq
          (show ∑ _i ∈ ({0, 1} : Finset (Fin 3)), (36 * 2 : ℤ) = 2 * 36 * 2 by decide))
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul (by simpa [Nat.factorial] using abs_lagrangeInt_le 3 {0, 1} i)
        (hsm i hi l) (abs_nonneg _) (by norm_num)
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_add]
    have hfac : ((Nat.factorial 3 ^ 2 : ℤ) : ℝ) = 36 := by norm_num [Nat.factorial]
    rw [hfac]
    have h36 : |36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ))| =
        36 * |(m.coeffs l : ℝ) + (e.coeffs l : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    have htri : |36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ)) -
        ((∑ i ∈ ({0, 1} : Finset (Fin 3)),
          ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ)| ≤
        36 * (|(m.coeffs l : ℝ)| + |(e.coeffs l : ℝ)|) +
          |((∑ i ∈ ({0, 1} : Finset (Fin 3)),
            ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ)| := by
      linarith [abs_sub (36 * ((m.coeffs l : ℝ) + (e.coeffs l : ℝ)))
          ((∑ i ∈ ({0, 1} : Finset (Fin 3)),
            ThresholdRSA.lagrangeInt 3 {0, 1} i • e_sm i).coeffs l : ℝ),
        abs_add_le (m.coeffs l : ℝ) (e.coeffs l : ℝ), h36]
    cast_linarith [hm_bd, he l, hsum_bd, htri]
  refine (ckks_shamir_decrypt_approx_error_le (B_e := 1) (B_sm := 2) (by decide) (by decide)
    (by decide) (by norm_num) {0, 1} (by decide) r s ct m e e_sm target
    (CKKS.phase_encrypt _ _ _ _) hm he hsm hnw j).trans_lt
    (by norm_num [show ({0, 1} : Finset (Fin 3)).card = 2 by decide])

-- Witness 2 (joint-satisfiability instantiation): `d = 4, n = 3, C = {0, 1}` with 1 honest party
-- `2`, `M_max = 10, B_e = 1, B_sm = 100, q = 65537, q_D = 2`, directly instantiating
-- `closeTo_ckksThresholdDec_ideal` and `indCPADAdvantage_ckksThresholdFreshScheme_le` with
-- `2 * q_D * δ < 1`.
private example (secretLaw : PMF (Negacyclic (ZMod 65537) 4))
    (errorIntLaw : PMF (Negacyclic ℤ 4))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℤ))
    (A : INDCPADAdversary (BoundedPoly 4 10) (Ciphertext 4 65537)
      ((i : ({0, 1} : Finset (Fin 3))) → Negacyclic (ZMod 65537) 4) Empty (Negacyclic ℤ 4))
    (hq : DecQueryBounded A 2) :
    let C : Finset (Fin 3) := {0, 1}
    let hC : C ≠ Finset.univ := by decide
    let s : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let s₀ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![1, 0, 1, -1]
    let s₁ : Negacyclic (ZMod 65537) 4 := Negacyclic.ofCoeffs ![0, 1, -1, 0]
    let s_share : Fin 3 → Negacyclic (ZMod 65537) 4 := ![s₀, s₁, s - (s₀ + s₁)]
    let m : BoundedPoly 4 10 := ⟨Negacyclic.ofCoeffs ![10, -5, 3, 2], fun r => by
      fin_cases r <;> decide⟩
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let ct : Ciphertext 4 65537 := CKKS.encrypt s (Negacyclic.ofCoeffs ![7, 0, 3, 1]) m.poly e
    2 * (10 + 1 + 3 * 100) < 65537 ∧
      2 * (2 : ℝ≥0) * ((4 * 1 : ℝ≥0) / (2 * 100 + 1 : ℝ≥0)) < 1 ∧
      CloseTo (ckksThresholdDecPMF 100 s_share ct)
        (ckksThresholdIdealDecPMF (n := 3) 100 m)
        ((((4 * 1 : ℕ) : ℝ≥0) / (2 * 100 + 1 : ℝ≥0) : ℝ≥0)) ∧
      indCPADAdvantage (ckksThresholdFreshScheme (M_max := 10) C hC 100 secretLaw errorIntLaw)
          A ≤
        indCPADSimAdvantage
            (ckksThresholdFreshScheme (M_max := 10) C hC 100 secretLaw errorIntLaw)
            (fun _ msg => ckksThresholdIdealDecPMF (n := 3) 100 msg) A +
          2 * (2 : ℝ≥0) * ((4 * 1 : ℝ≥0) / (2 * 100 + 1 : ℝ≥0)) := by
  intro C hC s s₀ s₁ s_share m e ct
  refine ⟨by decide, by norm_num, ?_, ?_⟩
  · exact closeTo_ckksThresholdDec_ideal (B_sm := 100) s s_share
      (by simp [s_share, Fin.sum_univ_three]) ct m e (CKKS.phase_encrypt _ _ _ _)
      (fun r => by fin_cases r <;> decide) (by decide)
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      indCPADAdvantage_ckksThresholdFreshScheme_le (B_e := 1) (B_sm := 100) C hC secretLaw
        errorIntLaw herr (by decide) A hq

end Cslib.Crypto.RLWE.ThresholdFHE
