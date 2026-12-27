/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Threshold Homomorphic Comparison for BGV and BFV

Composes the exact ring-level finite-field comparison operations from
`CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean` with 1-round additive `n`-of-`n` and
`(k + 1)`-of-`n` Shamir threshold decryption, 2-round collective relinearization key generation
(`ThresholdFHE.isKSK_rkg`), and unconditional `Q`-query noise-smudging simulation:

1. **Additive `n`-of-`n` threshold comparison** (`threshold_bgv{Eq,Select,Sign,Lt}_decrypt_eq`,
   `threshold_bfv{Eq,Select,Sign,Lt}_decrypt_eq`): exact recovery under `s = ∑ i, s_share i`
   with `n * t * B_sm` (BGV) or `n * B_sm` (BFV) smudging noise. No theorem assumes
   `[Fact t.Prime]`, a primitive root `ζ`, or `hprim`; BGV theorems guard `d ≠ 0 →` and active
   degree thresholds (`2 ≤ t →`, `3 ≤ t →`, `5 ≤ t →`) sharply.
2. **Shamir `(k + 1)`-of-`n` threshold comparison** (`shamir_bgv{Eq,Sign,Lt}_decrypt_eq`,
   `shamir_bfv{Eq,Sign,Lt}_decrypt_eq`): exact recovery for any qualifying committee `S` with
   `k + 1 ≤ S.card` under prime `q > n` and `Nat.Coprime (Nat.factorial n) t`.
3. **End-to-end 2-round collective-RKG comparison and `Q`-query simulation**
   (`threshold_rkg_bgvLt_decrypt_eq`, `threshold_bgvCompare_partialDecrypt_multi_closeTo`,
   `shamir_bgvCompare_multiShamir_closeTo`, `threshold_bfvCompare_partialDecrypt_multi_closeTo`):
   composes `ThresholdFHE.isKSK_rkg` directly with `threshold_bgvLt_decrypt_eq`, and lifts
   `partialDecrypt_multi_closeTo` / `multiShamir_closeTo` directly to `Q` homomorphic comparison
   outputs.

## Scope

Deterministic ring-level threshold decryption bounds and unconditional static-passive `Q`-query
noise-smudging simulation for single-level BGV and BFV comparison circuits over
`Negacyclic (ZMod q) d`, reusing `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BFV/Compare.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Decrypt.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`. Active/malicious security,
zero-knowledge proofs, adaptive
corruption, modulus switching, RNS/NTT execution, and full-range comparison beyond `(t - 1) / 2`
are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvEq_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvSelect_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvSign_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvLt_decrypt_eq`: additive `n`-of-`n` threshold BGV
  equality, selection, sign, and less-than decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvEq_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvSelect_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvSign_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvLt_decrypt_eq`: additive `n`-of-`n` threshold BFV
  equality, selection, sign, and less-than decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvEq_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvSign_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvLt_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bfvEq_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bfvSign_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bfvLt_decrypt_eq`: Shamir `(k + 1)`-of-`n` threshold BGV
  and BFV equality, sign, and less-than decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bgvLt_decrypt_eq`: end-to-end 2-round collective
  `RKG` + `bgvLt` + 1-round additive threshold decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvCompare_partialDecrypt_multi_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvCompare_multiShamir_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvCompare_partialDecrypt_multi_closeTo`: unconditional
  `Q`-query smudging simulation for threshold BGV and BFV comparison outputs.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare Cslib.Probability
open Polynomial
open scoped NNReal

/-! ### Private Helpers -/

private theorem abs_sum_share_le {d n B_s : ℕ} (s_share : Fin n → Negacyclic ℤ d)
    (hs : ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ)) (k : Fin d) :
    |(∑ i : Fin n, s_share i).coeffs k| ≤ ((n * B_s : ℕ) : ℤ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    using Negacyclic.abs_sum_coeffs_le Finset.univ s_share k (fun i _ => hs i k)

private theorem bgv_exists_scaled_err {d t q B_out : ℕ} (ht : t ≠ 0)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (hph : ct.phase s = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ k, |v.coeffs k| ≤ (B_out : ℤ)) :
    ∃ err : Negacyclic ℤ d,
      ct.phase s = castPoly (centerLiftPoly m) + castPoly ((t : ℤ) • err) ∧
      ∀ k, |err.coeffs k| ≤ (((B_out + t / 2) / t : ℕ) : ℤ) := by
  have : NeZero t := ⟨ht⟩
  let err : Negacyclic ℤ d :=
    Negacyclic.ofCoeffs fun k => (v.coeffs k - (centerLiftPoly m).coeffs k) / (t : ℤ)
  have hdvd (k : Fin d) : (t : ℤ) ∣ v.coeffs k - (centerLiftPoly m).coeffs k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ t).mp <| by
      have hk := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs k) hm
      simpa only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly,
        ZMod.coe_valMinAbs] using hk.symm
  have hveq : v = centerLiftPoly m + (t : ℤ) • err := by
    ext k
    simp only [err, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hdvd k)]
    ring
  refine ⟨err, by rw [hph, hveq, map_add], fun k => ?_⟩
  have hbd : |v.coeffs k - (centerLiftPoly m).coeffs k| ≤ ((B_out + t / 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add] using
      (abs_sub _ _).trans (add_le_add (hv k) (abs_centerLiftPoly_le m k))
  have hmul : (t : ℤ) * |err.coeffs k| = |v.coeffs k - (centerLiftPoly m).coeffs k| := by
    dsimp only [err]
    rw [Negacyclic.coeffs_ofCoeffs]
    calc (t : ℤ) * |(v.coeffs k - (centerLiftPoly m).coeffs k) / (t : ℤ)|
        = |(t : ℤ) * ((v.coeffs k - (centerLiftPoly m).coeffs k) / (t : ℤ))| := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
      _ = |v.coeffs k - (centerLiftPoly m).coeffs k| := by rw [Int.mul_ediv_cancel' (hdvd k)]
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht) |>.mpr (by
    rw [mul_comm]
    have hmul' : (t : ℤ) * ((err.coeffs k).natAbs : ℤ) ≤ ((B_out + t / 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hmul.trans_le hbd
    exact_mod_cast hmul'))

/-! ### 1. Additive `n`-of-`n` Threshold BGV and BFV Comparison -/

/-- Additive `n`-of-`n` threshold BGV equality decryption correctness: guards input phases and
`hdec` on `d ≠ 0 → 2 ≤ t →`, and relinearization keys and modulus bounds on `d ≠ 0 → 3 ≤ t →`. -/
theorem threshold_bgvEq_decrypt_eq {d t q n : ℕ} (b ℓ B_ksk B_a B_b B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : d ≠ 0 → 2 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧ ∀ k, |v_a.coeffs k| ≤ B_a)
    (hph_b : d ≠ 0 → 2 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧ ∀ k, |v_b.coeffs k| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : d ≠ 0 → 2 ≤ t → ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 2 ≤ t → 2 * (BGV.bgvEqNoise d t b ℓ B_ksk B_a B_b + n * t * B_sm) < q) :
    let ct := BGV.bgvEq t b ℓ rlk ct_a ct_b
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      aeval (m_a - m_b) (eqPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun k => Fin.elim0 k)
  by_cases ht2 : 2 ≤ t
  · have hd := hdec hd0 ht2
    obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvEq_phase_and_noise_le b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact bgv_decrypt_correct s s_share hs _ v _ e_sm hph hmod hv (hsm hd0 ht2) hd
  · have ht0 : t - 1 = 0 := by omega
    have h0 : combine Finset.univ (BGV.bgvEq t b ℓ rlk ct_a ct_b)
        (fun i => bgvPartial t (BGV.bgvEq t b ℓ rlk ct_a ct_b) (s_share i) (e_sm i)) =
        castPoly (-(t : ℤ) • ∑ i : Fin n, e_sm i) := by
      have hc := combine_scaled_eq Finset.univ (t : ℤ) s s_share hs
        (BGV.bgvEq t b ℓ rlk ct_a ct_b) e_sm
      have hp0 : (BGV.bgvEq t b ℓ rlk ct_a ct_b).phase s = 0 := by
        simp [BGV.bgvEq, BGV.bgvPow, ht0, materializeCiphertext_eq, Ciphertext.phase]
      simpa only [bgvPartial, partialScaled, hp0, zero_sub, ← map_neg, neg_smul] using hc
    have hdec0 : bgvDecrypt t Finset.univ (BGV.bgvEq t b ℓ rlk ct_a ct_b)
        (fun i => bgvPartial t (BGV.bgvEq t b ℓ rlk ct_a ct_b) (s_share i) (e_sm i)) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : t ≤ 1) with rfl | rfl
      · simp only [bgvDecrypt, h0, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
          Int.natCast_zero, zero_smul, neg_zero, map_zero]
        exact Negacyclic.ext (funext fun _ => by simp [castPoly, centerLiftPoly])
      · exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
    simpa [eqPoly, ht0] using hdec0

/-- Additive `n`-of-`n` threshold BGV selection decryption correctness: guards active key,
modulus, smudging, and `hdec` premises on `d ≠ 0 →`. -/
theorem threshold_bgvSelect_decrypt_eq {d t q n : ℕ} (b ℓ B_ksk B_c B_x B_y B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_c ct_x ct_y : Ciphertext d q) (v_c v_x v_y : Negacyclic ℤ d)
    (m_c m_x m_y : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hq : d ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hph_c : ct_c.phase s = castPoly v_c) (hph_x : ct_x.phase s = castPoly v_x)
    (hph_y : ct_y.phase s = castPoly v_y)
    (hm_c : castPoly (q := t) v_c = m_c) (hm_x : castPoly (q := t) v_x = m_x)
    (hm_y : castPoly (q := t) v_y = m_y)
    (hv_c : ∀ k, |v_c.coeffs k| ≤ B_c) (hv_x : ∀ k, |v_x.coeffs k| ≤ B_x)
    (hv_y : ∀ k, |v_y.coeffs k| ≤ B_y)
    (hsm : d ≠ 0 → ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 2 * (BGV.bgvSelectNoise d t b ℓ B_ksk B_c B_x B_y + n * t * B_sm) < q) :
    let ct := BGV.bgvSelect b ℓ rlk ct_c ct_x ct_y
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      m_y + m_c * (m_x - m_y) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun k => Fin.elim0 k)
  have hd := hdec hd0
  obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvSelect_phase_and_noise_le b ℓ B_ksk B_c B_x B_y (by omega)
    (hq hd0) s rlk e_int (hrlk hd0) (he hd0) ct_c ct_x ct_y v_c v_x v_y m_c m_x m_y
    hph_c hph_x hph_y hm_c hm_x hm_y hv_c hv_x hv_y
  exact bgv_decrypt_correct s s_share hs _ v _ e_sm hph hmod hv (hsm hd0) hd

/-- Additive `n`-of-`n` threshold BGV sign decryption correctness for odd `t`: guards `hph_in`,
`hsm`, and `hdec` on `d ≠ 0 → 3 ≤ t →`, and relinearization keys and modulus bounds on
`d ≠ 0 → 5 ≤ t →`. -/
theorem threshold_bgvSign_decrypt_eq {d t q n : ℕ} (ht : Odd t) (b ℓ B_ksk B B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_in : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : d ≠ 0 → 3 ≤ t → ∃ v : Negacyclic ℤ d,
      ct_in.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ k, |v.coeffs k| ≤ B)
    (hq : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 5 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 5 ≤ t → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : d ≠ 0 → 3 ≤ t → ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * (BGV.bgvSignNoise d t b ℓ B_ksk B + n * t * B_sm) < q) :
    let ct := BGV.bgvSign t b ℓ rlk ct_in
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      aeval m (signPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun k => Fin.elim0 k)
  by_cases ht3 : 3 ≤ t
  · have hd := hdec hd0 ht3
    obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvSign_phase_and_noise_le ht b ℓ B_ksk B s rlk e_int ct_in m
      (hph_in hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact bgv_decrypt_correct s s_share hs _ v _ e_sm hph hmod hv (hsm hd0 ht3) hd
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Additive `n`-of-`n` threshold BGV less-than decryption correctness for odd `t`: guards input
phases, relinearization keys, modulus bounds, smudging, and `hdec` on `d ≠ 0 → 3 ≤ t →`. -/
theorem threshold_bgvLt_decrypt_eq {d t q n : ℕ} (ht : Odd t) (b ℓ B_ksk B_a B_b B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : d ≠ 0 → 3 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧ ∀ k, |v_a.coeffs k| ≤ B_a)
    (hph_b : d ≠ 0 → 3 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧ ∀ k, |v_b.coeffs k| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : d ≠ 0 → 3 ≤ t → ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * (BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b + n * t * B_sm) < q) :
    let ct := BGV.bgvLt t b ℓ rlk ct_a ct_b
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      aeval (m_b - m_a) (ltPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun k => Fin.elim0 k)
  by_cases ht3 : 3 ≤ t
  · have hd := hdec hd0 ht3
    obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvLt_phase_and_noise_le ht b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact bgv_decrypt_correct s s_share hs _ v _ e_sm hph hmod hv (hsm hd0 ht3) hd
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Additive `n`-of-`n` threshold BFV equality decryption correctness under summed secret
`s = ∑ i, s_share i` (bounded by `n * B_s`). -/
theorem threshold_bfvEq_decrypt_eq {d t q n b ℓ B_ksk B_s B_a B_b B_sm : ℕ} [NeZero t]
    (s_share : Fin n → Negacyclic ℤ d)
    (hs : 3 ≤ t → ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (v_a v_b : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_a (BFV.plainLift m_a) v_a)
    (hph_b : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_b (BFV.plainLift m_b) v_b)
    (hv_a : ∀ k, |v_a.coeffs k| ≤ B_a) (hv_b : ∀ k, |v_b.coeffs k| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ ∃ e_int : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s_share i)) (castPoly (∑ i : Fin n, s_share i) ^ 2)
        rlk e_int ∧ ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvEqNoise d t q b ℓ B_ksk (n * B_s) B_a B_b + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := BFV.bfvEq t b ℓ rlk ct_a ct_b
    bfvDecrypt t Finset.univ ct (fun i => bfvPartial ct (castPoly (s_share i)) (e_sm i)) =
      aeval (m_a - m_b) (eqPoly t) := by
  obtain ⟨v, hph, hv⟩ := BFV.bfvEq_phase_and_noise_le (∑ i : Fin n, s_share i) rlk ct_a ct_b
    m_a m_b v_a v_b hph_a hph_b hv_a hv_b fun h =>
      let ⟨hq, hr⟩ := hkey h
      ⟨by omega, hq, abs_sum_share_le s_share (hs h), hr⟩
  exact bfv_decrypt_correct _ (fun i => castPoly (s_share i)) (map_sum _ _ _).symm _ _ v e_sm
    hph hv hsm hdec

/-- Additive `n`-of-`n` threshold BFV selection decryption correctness under summed secret
`s = ∑ i, s_share i` (bounded by `n * B_s`). -/
theorem threshold_bfvSelect_decrypt_eq {d t q n b ℓ B_ksk B_s B_c B_x B_y B_sm : ℕ} [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (s_share : Fin n → Negacyclic ℤ d)
    (hs : ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly (∑ i : Fin n, s_share i))
      (castPoly (∑ i : Fin n, s_share i) ^ 2) rlk e_int)
    (he : ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (m_c m_x m_y : Negacyclic (ZMod t) d)
    (v_c v_x v_y : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_c : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_c (BFV.plainLift m_c) v_c)
    (hph_x : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_x (BFV.plainLift m_x) v_x)
    (hph_y : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_y (BFV.plainLift m_y) v_y)
    (hv_c : ∀ k, |v_c.coeffs k| ≤ B_c) (hv_x : ∀ k, |v_x.coeffs k| ≤ B_x)
    (hv_y : ∀ k, |v_y.coeffs k| ≤ B_y)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvSelectNoise d t q b ℓ B_ksk (n * B_s) B_c B_x B_y + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := BFV.bfvSelect t b ℓ rlk ct_c ct_x ct_y
    bfvDecrypt t Finset.univ ct (fun i => bfvPartial ct (castPoly (s_share i)) (e_sm i)) =
      m_y + m_c * (m_x - m_y) := by
  obtain ⟨v, hph, hv⟩ := BFV.bfvSelect_phase_and_noise_le (by omega) hq (∑ i : Fin n, s_share i)
    (abs_sum_share_le s_share hs) rlk e_int hrlk he ct_c ct_x ct_y m_c m_x m_y v_c v_x v_y
    hph_c hph_x hph_y hv_c hv_x hv_y
  exact bfv_decrypt_correct _ (fun i => castPoly (s_share i)) (map_sum _ _ _).symm _ _ v e_sm
    hph hv hsm hdec

/-- Additive `n`-of-`n` threshold BFV sign decryption correctness for odd `t` under summed secret
`s = ∑ i, s_share i` (bounded by `n * B_s`). -/
theorem threshold_bfvSign_decrypt_eq {d t q n b ℓ B_ksk B_s B B_sm : ℕ} (ht : Odd t)
    (s_share : Fin n → Negacyclic ℤ d)
    (hs : 5 ≤ t → ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (ct_in : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (v : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_in (BFV.plainLift m) v)
    (hv : ∀ k, |v.coeffs k| ≤ B)
    (hkey : 5 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ ∃ e_int : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s_share i)) (castPoly (∑ i : Fin n, s_share i) ^ 2)
        rlk e_int ∧ ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvSignNoise d t q b ℓ B_ksk (n * B_s) B + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := BFV.bfvSign t b ℓ rlk ct_in
    bfvDecrypt t Finset.univ ct (fun i => bfvPartial ct (castPoly (s_share i)) (e_sm i)) =
      aeval m (signPoly t) := by
  let : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v', hph', hv'⟩ := BFV.bfvSign_phase_and_noise_le ht (∑ i : Fin n, s_share i) rlk ct_in
    m v hph hv fun h =>
      let ⟨hq, hr⟩ := hkey h
      ⟨by omega, hq, abs_sum_share_le s_share (hs h), hr⟩
  exact bfv_decrypt_correct _ (fun i => castPoly (s_share i)) (map_sum _ _ _).symm _ _ v' e_sm
    hph' hv' hsm hdec

/-- Additive `n`-of-`n` threshold BFV less-than decryption correctness for odd `t` under summed
secret `s = ∑ i, s_share i` (bounded by `n * B_s`). -/
theorem threshold_bfvLt_decrypt_eq {d t q n b ℓ B_ksk B_s B_a B_b B_sm : ℕ} (ht : Odd t)
    (s_share : Fin n → Negacyclic ℤ d)
    (hs : 3 ≤ t → ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (v_a v_b : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_a (BFV.plainLift m_a) v_a)
    (hph_b : BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) ct_b (BFV.plainLift m_b) v_b)
    (hv_a : ∀ k, |v_a.coeffs k| ≤ B_a) (hv_b : ∀ k, |v_b.coeffs k| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ ∃ e_int : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s_share i)) (castPoly (∑ i : Fin n, s_share i) ^ 2)
        rlk e_int ∧ ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (hsm : ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvLtNoise d t q b ℓ B_ksk (n * B_s) B_a B_b + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := BFV.bfvLt t b ℓ rlk ct_a ct_b
    bfvDecrypt t Finset.univ ct (fun i => bfvPartial ct (castPoly (s_share i)) (e_sm i)) =
      aeval (m_b - m_a) (ltPoly t) := by
  let : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v, hph, hv⟩ := BFV.bfvLt_phase_and_noise_le ht (∑ i : Fin n, s_share i) rlk ct_a ct_b
    m_a m_b v_a v_b hph_a hph_b hv_a hv_b fun h =>
      let ⟨hq, hr⟩ := hkey h
      ⟨by omega, hq, abs_sum_share_le s_share (hs h), hr⟩
  exact bfv_decrypt_correct _ (fun i => castPoly (s_share i)) (map_sum _ _ _).symm _ _ v e_sm
    hph hv hsm hdec

/-! ### 2. Shamir `(k + 1)`-of-`n` Threshold BGV and BFV Comparison -/

/-- Shamir `(k + 1)`-of-`n` threshold BGV equality decryption correctness for any qualifying
committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bgvEq_decrypt_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (b ℓ B_ksk B_a B_b B_sm : ℕ)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : d ≠ 0 → 2 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧ ∀ j, |v_a.coeffs j| ≤ B_a)
    (hph_b : d ≠ 0 → 2 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧ ∀ j, |v_b.coeffs j| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : d ≠ 0 → 2 ≤ t → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 2 ≤ t → 2 * (Nat.factorial n ^ 2 * BGV.bgvEqNoise d t b ℓ B_ksk B_a B_b +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let ct := BGV.bgvEq t b ℓ rlk ct_a ct_b
    shamirBgvDecrypt t hcop S ct
      (fun i => shamirPartial n (t : ℤ) ct (shamirShare hkn hnq r s i) (e_sm i)) =
      aeval (m_a - m_b) (eqPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun j => Fin.elim0 j)
  by_cases ht2 : 2 ≤ t
  · obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvEq_phase_and_noise_le b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact shamirBgvDecrypt_correct hkn hnq hcop r s S hS _ v _ e_sm hph hmod hv
      (hsm hd0 ht2) (hdec hd0 ht2)
  · have ht0 : t - 1 = 0 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : t ≤ 1) with rfl | rfl
    · have hp0 : (BGV.bgvEq 0 b ℓ rlk ct_a ct_b).phase s = 0 := by
        simp [BGV.bgvEq, BGV.bgvPow, materializeCiphertext_eq, Ciphertext.phase]
      have hcomb := shamirCombine_scaled_eq 0 hkn hnq r s S hS (BGV.bgvEq 0 b ℓ rlk ct_a ct_b) e_sm
      simp only [hp0, smul_zero, zero_smul, map_zero, sub_zero] at hcomb
      dsimp only
      rw [shamirBgvDecrypt, Nat.cast_zero, hcomb]
      simp only [BGV.decrypt, Ciphertext.phase, mul_zero,
        eqPoly, Nat.zero_sub, pow_zero, sub_self, map_zero]
      exact Negacyclic.ext (funext fun _ => by simp [castPoly, centerLiftPoly])
    · exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Shamir `(k + 1)`-of-`n` threshold BGV sign decryption correctness for odd `t` and any
qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bgvSign_decrypt_eq {d t q k n : ℕ} [Fact q.Prime] (ht : Odd t)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (b ℓ B_ksk B B_sm : ℕ)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_in : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : d ≠ 0 → 3 ≤ t → ∃ v : Negacyclic ℤ d,
      ct_in.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ j, |v.coeffs j| ≤ B)
    (hq : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 5 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 5 ≤ t → ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : d ≠ 0 → 3 ≤ t → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * (Nat.factorial n ^ 2 * BGV.bgvSignNoise d t b ℓ B_ksk B +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let ct := BGV.bgvSign t b ℓ rlk ct_in
    shamirBgvDecrypt t hcop S ct
      (fun i => shamirPartial n (t : ℤ) ct (shamirShare hkn hnq r s i) (e_sm i)) =
      aeval m (signPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun j => Fin.elim0 j)
  by_cases ht3 : 3 ≤ t
  · obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvSign_phase_and_noise_le ht b ℓ B_ksk B s rlk e_int ct_in m
      (hph_in hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact shamirBgvDecrypt_correct hkn hnq hcop r s S hS _ v _ e_sm hph hmod hv
      (hsm hd0 ht3) (hdec hd0 ht3)
  · have ht1 : t = 1 := by
      obtain ⟨j, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Shamir `(k + 1)`-of-`n` threshold BGV less-than decryption correctness for odd `t` and any
qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bgvLt_decrypt_eq {d t q k n : ℕ} [Fact q.Prime] (ht : Odd t)
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (b ℓ B_ksk B_a B_b B_sm : ℕ)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : d ≠ 0 → 3 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧ ∀ j, |v_a.coeffs j| ≤ B_a)
    (hph_b : d ≠ 0 → 3 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧ ∀ j, |v_b.coeffs j| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : d ≠ 0 → 3 ≤ t → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * (Nat.factorial n ^ 2 * BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let ct := BGV.bgvLt t b ℓ rlk ct_a ct_b
    shamirBgvDecrypt t hcop S ct
      (fun i => shamirPartial n (t : ℤ) ct (shamirShare hkn hnq r s i) (e_sm i)) =
      aeval (m_b - m_a) (ltPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun j => Fin.elim0 j)
  by_cases ht3 : 3 ≤ t
  · obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvLt_phase_and_noise_le ht b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact shamirBgvDecrypt_correct hkn hnq hcop r s S hS _ v _ e_sm hph hmod hv
      (hsm hd0 ht3) (hdec hd0 ht3)
  · have ht1 : t = 1 := by
      obtain ⟨j, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Shamir `(k + 1)`-of-`n` threshold BFV equality decryption correctness for any qualifying
committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bfvEq_decrypt_eq {d t q k n b ℓ B_ksk B_s B_a B_b B_sm : ℕ}
    [Fact q.Prime] [NeZero t] (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic ℤ d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (v_a v_b : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : BFV.PhaseRel t (castPoly s) ct_a (BFV.plainLift m_a) v_a)
    (hph_b : BFV.PhaseRel t (castPoly s) ct_b (BFV.plainLift m_b) v_b)
    (hv_a : ∀ j, |v_a.coeffs j| ≤ B_a) (hv_b : ∀ j, |v_b.coeffs j| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ j, |s.coeffs j| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * BFV.bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b +
      S.card * Nat.factorial n ^ 2 * B_sm) + (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let ct := BFV.bfvEq t b ℓ rlk ct_a ct_b
    shamirBfvDecrypt t hcop S ct
      (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r (castPoly s) i) (e_sm i)) =
      aeval (m_a - m_b) (eqPoly t) := by
  obtain ⟨v, hph, hv⟩ := BFV.bfvEq_phase_and_noise_le s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨(Fact.out : q.Prime).pos, hkey h⟩
  exact shamirBfvDecrypt_correct hkn hnq hcop r (castPoly s) S hS _ _ v e_sm hph hv hsm hdec

/-- Shamir `(k + 1)`-of-`n` threshold BFV sign decryption correctness for odd `t` and any
qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bfvSign_decrypt_eq {d t q k n b ℓ B_ksk B_s B B_sm : ℕ}
    [Fact q.Prime] (ht : Odd t) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic ℤ d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (ct_in : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (v : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly s) ct_in (BFV.plainLift m) v)
    (hv : ∀ j, |v.coeffs j| ≤ B)
    (hkey : 5 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ j, |s.coeffs j| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * BFV.bfvSignNoise d t q b ℓ B_ksk B_s B +
      S.card * Nat.factorial n ^ 2 * B_sm) + (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let ct := BFV.bfvSign t b ℓ rlk ct_in
    shamirBfvDecrypt t hcop S ct
      (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r (castPoly s) i) (e_sm i)) =
      aeval m (signPoly t) := by
  let : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v', hph', hv'⟩ := BFV.bfvSign_phase_and_noise_le ht s rlk ct_in m v hph hv
    fun h => ⟨(Fact.out : q.Prime).pos, hkey h⟩
  exact shamirBfvDecrypt_correct hkn hnq hcop r (castPoly s) S hS _ _ v' e_sm hph' hv' hsm hdec

/-- Shamir `(k + 1)`-of-`n` threshold BFV less-than decryption correctness for odd `t` and any
qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem shamir_bfvLt_decrypt_eq {d t q k n b ℓ B_ksk B_s B_a B_b B_sm : ℕ}
    [Fact q.Prime] (ht : Odd t) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic ℤ d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (v_a v_b : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_a : BFV.PhaseRel t (castPoly s) ct_a (BFV.plainLift m_a) v_a)
    (hph_b : BFV.PhaseRel t (castPoly s) ct_b (BFV.plainLift m_b) v_b)
    (hv_a : ∀ j, |v_a.coeffs j| ≤ B_a) (hv_b : ∀ j, |v_b.coeffs j| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ j, |s.coeffs j| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j l, |(e_int j).coeffs l| ≤ B_ksk)
    (hsm : ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * BFV.bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b +
      S.card * Nat.factorial n ^ 2 * B_sm) + (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let ct := BFV.bfvLt t b ℓ rlk ct_a ct_b
    shamirBfvDecrypt t hcop S ct
      (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r (castPoly s) i) (e_sm i)) =
      aeval (m_b - m_a) (ltPoly t) := by
  let : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v, hph, hv⟩ := BFV.bfvLt_phase_and_noise_le ht s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨(Fact.out : q.Prime).pos, hkey h⟩
  exact shamirBfvDecrypt_correct hkn hnq hcop r (castPoly s) S hS _ _ v e_sm hph hv hsm hdec

/-! ### 3. End-to-End Collective-RKG Comparison and `Q`-Query Simulation -/

/-- End-to-end 2-round collective-`RKG` + BGV `bgvLt` + 1-round additive `n`-of-`n` threshold
decryption correctness: composes `ThresholdFHE.isKSK_rkg` directly with `threshold_bgvLt_decrypt_eq`
so no single party holds `∑ i, s i` from key generation through comparison and decryption. -/
theorem threshold_rkg_bgvLt_decrypt_eq {d t q n : ℕ} (ht : Odd t)
    (b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ)
    (pk : Ciphertext d q) (a : Negacyclic (ZMod q) d) (s : Fin n → Negacyclic ℤ d)
    (e_pk : Negacyclic ℤ d) (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hpk : d ≠ 0 → 3 ≤ t →
      pk = PublicKey.keyGenDet t (castPoly (∑ i : Fin n, s i)) a (castPoly e_pk))
    (hs : d ≠ 0 → 3 ≤ t → ∀ i k, |(s i).coeffs k| ≤ (B_s : ℤ))
    (hepk : d ≠ 0 → 3 ≤ t → ∀ k, |e_pk.coeffs k| ≤ (B_pk : ℤ))
    (hu : d ≠ 0 → 3 ≤ t → ∀ i j k, |(u i j).coeffs k| ≤ (B_u : ℤ))
    (he₀ : d ≠ 0 → 3 ≤ t → ∀ i j k, |(e₀ i j).coeffs k| ≤ (B_e1 : ℤ))
    (he₁ : d ≠ 0 → 3 ≤ t → ∀ i j k, |(e₁ i j).coeffs k| ≤ (B_e1 : ℤ))
    (hr : d ≠ 0 → 3 ≤ t → ∀ i j k, |(r i j).coeffs k| ≤ (B_r : ℤ))
    (he₂ : d ≠ 0 → 3 ≤ t → ∀ i j k, |(e₂ i j).coeffs k| ≤ (B_e2 : ℤ))
    (he₃ : d ≠ 0 → 3 ≤ t → ∀ i j k, |(e₃ i j).coeffs k| ≤ (B_e2 : ℤ))
    (hph_a : d ≠ 0 → 3 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase (castPoly (∑ i : Fin n, s i)) = castPoly v_a ∧
      castPoly (q := t) v_a = m_a ∧ ∀ k, |v_a.coeffs k| ≤ B_a)
    (hph_b : d ≠ 0 → 3 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase (castPoly (∑ i : Fin n, s i)) = castPoly v_b ∧
      castPoly (q := t) v_b = m_b ∧ ∀ k, |v_b.coeffs k| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hsm : d ≠ 0 → 3 ≤ t → ∀ i k, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → 3 ≤ t →
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) B_a B_b +
        n * t * B_sm) < q) :
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ct := BGV.bgvLt t b ℓ rlk ct_a ct_b
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) =
      aeval (m_b - m_a) (ltPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun k => Fin.elim0 k)
  by_cases ht3 : 3 ≤ t
  · obtain ⟨err, hrkg, herr⟩ := isKSK_rkg t b pk a s e_pk u e₀ e₁ r e₂ e₃
      (hpk hd0 ht3) (hs hd0 ht3) (hepk hd0 ht3) (hu hd0 ht3) (he₀ hd0 ht3) (he₁ hd0 ht3)
      (hr hd0 ht3) (he₂ hd0 ht3) (he₃ hd0 ht3)
    exact threshold_bgvLt_decrypt_eq ht b ℓ _ B_a B_b B_sm _ (fun i => castPoly (s i))
      (map_sum _ _ _).symm _ err ct_a ct_b m_a m_b e_sm hph_a hph_b hq
      (fun _ _ => hrkg) (fun _ _ => herr) hsm hdec
  · have ht1 : t = 1 := by
      obtain ⟨j, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

private theorem bgvLt_exists_scaled_errs {d t q Q : ℕ} (ht : Q ≠ 0 → Odd t) (hqpos : 0 < q)
    (b ℓ B_ksk B_a B_b : ℕ) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (cts_a cts_b : Fin Q → Ciphertext d q) (m_a m_b : Fin Q → Negacyclic (ZMod t) d)
    (hph_a : 3 ≤ t → ∀ cIdx, ∃ v_a : Negacyclic ℤ d,
      (cts_a cIdx).phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a cIdx ∧
      ∀ k, |v_a.coeffs k| ≤ B_a)
    (hph_b : 3 ≤ t → ∀ cIdx, ∃ v_b : Negacyclic ℤ d,
      (cts_b cIdx).phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b cIdx ∧
      ∀ k, |v_b.coeffs k| ≤ B_b)
    (hq : Q ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : Q ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 3 ≤ t → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk) :
    ∃ errs : Fin Q → Negacyclic ℤ d,
      (∀ cIdx, (BGV.bgvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)).phase s =
        castPoly (centerLiftPoly (aeval (m_b cIdx - m_a cIdx) (ltPoly t))) +
        castPoly ((t : ℤ) • errs cIdx)) ∧
      ∀ cIdx k, |(errs cIdx).coeffs k| ≤
        (((BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b + t / 2) / t : ℕ) : ℤ) := by
  have herr_all (cIdx : Fin Q) : ∃ err : Negacyclic ℤ d,
      (BGV.bgvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)).phase s =
        castPoly (centerLiftPoly (aeval (m_b cIdx - m_a cIdx) (ltPoly t))) +
        castPoly ((t : ℤ) • err) ∧
      ∀ k, |err.coeffs k| ≤ (((BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b + t / 2) / t : ℕ) : ℤ) := by
    have hQ : Q ≠ 0 := fun h => Fin.elim0 (h ▸ cIdx)
    obtain ⟨v, hph, hm, hv⟩ := BGV.bgvLt_phase_and_noise_le (ht hQ) b ℓ B_ksk B_a B_b s rlk e_int
      (cts_a cIdx) (cts_b cIdx) (m_a cIdx) (m_b cIdx)
      (fun h => hph_a h cIdx) (fun h => hph_b h cIdx)
      (fun _ => hqpos) (hq hQ) (hrlk hQ) (he hQ)
    exact bgv_exists_scaled_err (ht hQ).pos.ne' _ s v _ hph hm hv
  choose errs hphase herr using herr_all
  exact ⟨errs, hphase, herr⟩

private theorem ofReal_smudge_eq_nnreal (d B_e B_sm : ℕ) :
    ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1)) =
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0) : ENNReal) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rfl

/-- Unconditional `Q`-query additive `n`-of-`n` smudging simulation on homomorphic BGV `bgvLt`
outputs against any proper corrupt coalition `C ≠ Finset.univ`. -/
theorem threshold_bgvCompare_partialDecrypt_multi_closeTo {d t q n Q B_sm : ℕ} [NeZero q]
    (ht : Q ≠ 0 → Odd t) (b ℓ B_ksk B_a B_b : ℕ) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (cts_a cts_b : Fin Q → Ciphertext d q) (m_a m_b : Fin Q → Negacyclic (ZMod t) d)
    (hph_a : 3 ≤ t → ∀ cIdx, ∃ v_a : Negacyclic ℤ d,
      (cts_a cIdx).phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a cIdx ∧
      ∀ k, |v_a.coeffs k| ≤ B_a)
    (hph_b : 3 ≤ t → ∀ cIdx, ∃ v_b : Negacyclic ℤ d,
      (cts_b cIdx).phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b cIdx ∧
      ∀ k, |v_b.coeffs k| ≤ B_b)
    (hq : Q ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : Q ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 3 ≤ t → ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let cts := fun cIdx => BGV.bgvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)
    let targets := fun cIdx => castPoly (q := q) (centerLiftPoly (aeval (m_b cIdx - m_a cIdx)
      (ltPoly t)))
    let B_e := (BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b + t / 2) / t
    CloseTo (multiAdditiveReal (t : ℤ) B_sm s cts C)
      (multiAdditiveSim (t : ℤ) B_sm cts targets C hC)
      (∑ _ : Fin Q, ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  obtain ⟨errs, hphase, herr⟩ := bgvLt_exists_scaled_errs ht (Nat.pos_of_ne_zero (NeZero.ne q))
    b ℓ B_ksk B_a B_b s rlk e_int cts_a cts_b m_a m_b hph_a hph_b hq hrlk he
  simpa only [ofReal_smudge_eq_nnreal] using
    partialDecrypt_multi_closeTo (t : ℤ) s _ _ errs _ hphase herr C hC

/-- Unconditional `Q`-query Shamir `(k + 1)`-of-`n` smudging simulation on homomorphic BGV `bgvLt`
outputs for every unauthorized coalition `C ⊆ L` (`L.card = k`) and committee `S`. -/
theorem shamir_bgvCompare_multiShamir_closeTo {d t q k n Q B_sm : ℕ} [Fact q.Prime]
    (ht : Q ≠ 0 → Odd t) (hkn : k < n) (hnq : n < q) (b ℓ B_ksk B_a B_b : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (cts_a cts_b : Fin Q → Ciphertext d q) (m_a m_b : Fin Q → Negacyclic (ZMod t) d)
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hph_a : 3 ≤ t → ∀ cIdx, ∃ v_a : Negacyclic ℤ d,
      (cts_a cIdx).phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a cIdx ∧
      ∀ j, |v_a.coeffs j| ≤ B_a)
    (hph_b : 3 ≤ t → ∀ cIdx, ∃ v_b : Negacyclic ℤ d,
      (cts_b cIdx).phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b cIdx ∧
      ∀ j, |v_b.coeffs j| ≤ B_b)
    (hq : Q ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : Q ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 3 ≤ t → ∀ j l, |(e_int j).coeffs l| ≤ B_ksk) :
    let cts := fun cIdx => BGV.bgvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)
    let targets := fun cIdx => castPoly (q := q) (centerLiftPoly (aeval (m_b cIdx - m_a cIdx)
      (ltPoly t)))
    let B_e := (BGV.bgvLtNoise d t b ℓ B_ksk B_a B_b + t / 2) / t
    CloseTo (multiShamirReal hkn hnq (t : ℤ) B_sm s cts S C)
      (multiShamirSim hkn hnq (t : ℤ) B_sm cts targets S C L hCL)
      (∑ _ : Fin Q,
        ((((S \ C).card * d * Nat.factorial n ^ 2 * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0)) := by
  obtain ⟨errs, hphase, herr⟩ := bgvLt_exists_scaled_errs ht (Fact.out : q.Prime).pos
    b ℓ B_ksk B_a B_b s rlk e_int cts_a cts_b m_a m_b hph_a hph_b hq hrlk he
  exact multiShamir_closeTo hkn hnq (t : ℤ) B_sm s _ _ errs _ S C L hCL hL hphase herr

/-- Unconditional `Q`-query additive `n`-of-`n` smudging simulation on homomorphic BFV `bfvLt`
outputs against any proper corrupt coalition `C ≠ Finset.univ`. -/
theorem threshold_bfvCompare_partialDecrypt_multi_closeTo {d t q n Q B_sm : ℕ} [NeZero q]
    (ht : Q ≠ 0 → Odd t) (b ℓ B_ksk B_s B_a B_b : ℕ) (s_share : Fin n → Negacyclic ℤ d)
    (hs : Q ≠ 0 → 3 ≤ t → ∀ i k, |(s_share i).coeffs k| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (cts_a cts_b : Fin Q → Ciphertext d q)
    (m_a m_b : Fin Q → Negacyclic (ZMod t) d) (v_a v_b : Fin Q → Negacyclic ℤ d)
    (hph_a : ∀ cIdx, BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) (cts_a cIdx)
      (BFV.plainLift (m_a cIdx)) (v_a cIdx))
    (hph_b : ∀ cIdx, BFV.PhaseRel t (castPoly (∑ i : Fin n, s_share i)) (cts_b cIdx)
      (BFV.plainLift (m_b cIdx)) (v_b cIdx))
    (hv_a : ∀ cIdx k, |(v_a cIdx).coeffs k| ≤ B_a)
    (hv_b : ∀ cIdx k, |(v_b cIdx).coeffs k| ≤ B_b)
    (hkey : Q ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ ∃ e_int : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s_share i)) (castPoly (∑ i : Fin n, s_share i) ^ 2)
        rlk e_int ∧ ∀ j k, |(e_int j).coeffs k| ≤ B_ksk)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let cts := fun cIdx => BFV.bfvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)
    let targets := fun cIdx => castPoly (q := q) ((BFV.delta q t : ℤ) •
      BFV.plainLift (aeval (m_b cIdx - m_a cIdx) (ltPoly t)))
    let B_e := BFV.bfvLtNoise d t q b ℓ B_ksk (n * B_s) B_a B_b
    CloseTo (multiAdditiveReal 1 B_sm (castPoly (∑ i : Fin n, s_share i)) cts C)
      (multiAdditiveSim 1 B_sm cts targets C hC)
      (∑ _ : Fin Q, ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  have hlt_all (cIdx : Fin Q) : ∃ v : Negacyclic ℤ d,
      (BFV.bfvLt t b ℓ rlk (cts_a cIdx) (cts_b cIdx)).phase (castPoly (∑ i : Fin n, s_share i)) =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (aeval (m_b cIdx - m_a cIdx) (ltPoly t))) +
        castPoly ((1 : ℤ) • v) ∧
      ∀ k, |v.coeffs k| ≤ (BFV.bfvLtNoise d t q b ℓ B_ksk (n * B_s) B_a B_b : ℤ) := by
    have hQ : Q ≠ 0 := fun h => Fin.elim0 (h ▸ cIdx)
    obtain ⟨v, hph, hv⟩ := BFV.bfvLt_phase_and_noise_le (ht hQ) (∑ i : Fin n, s_share i) rlk
      (cts_a cIdx) (cts_b cIdx) (m_a cIdx) (m_b cIdx) (v_a cIdx) (v_b cIdx)
      (hph_a cIdx) (hph_b cIdx) (hv_a cIdx) (hv_b cIdx) fun h =>
        let ⟨hq, hr⟩ := hkey hQ h
        ⟨Nat.pos_of_ne_zero (NeZero.ne q), hq, abs_sum_share_le s_share (hs hQ h), hr⟩
    exact ⟨v, by simpa only [BFV.PhaseRel, map_add, one_smul] using hph, hv⟩
  choose errs hphase herr using hlt_all
  simpa only [ofReal_smudge_eq_nnreal] using
    partialDecrypt_multi_closeTo 1 (castPoly (∑ i : Fin n, s_share i)) _ _ errs _
      hphase herr C hC

/-! ### 4. Concrete Non-Degenerate, Boundary, and Negative Witnesses -/

private def witCmpS : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]

private theorem witCmpS_bd (i : Fin 2) (k : Fin 2) : |(witCmpS i).coeffs k| ≤ (1 : ℕ) := by
  fin_cases i <;> fin_cases k <;> decide

private theorem witCmpS_ne : witCmpS 0 ≠ witCmpS 1 := by
  intro h
  exact absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h) (by decide)

private theorem witCmp_bgvPow4 (b ℓ B_ksk : ℕ) :
    BGV.bgvPowNoise 2 5 b ℓ B_ksk 14 4 =
      2 * (2 * 14 * 14 + 5 * ℓ * 2 * (2 ^ b - 1) * B_ksk) *
          (2 * 14 * 14 + 5 * ℓ * 2 * (2 ^ b - 1) * B_ksk) +
        5 * ℓ * 2 * (2 ^ b - 1) * B_ksk := by
  rw [BGV.bgvPowNoise]
  norm_num [BGV.bgvPowNoise]

private theorem witCmp_bgvLt5 (b ℓ B_ksk : ℕ) :
    BGV.bgvLtNoise 2 5 b ℓ B_ksk 7 7 =
      2 * (2 * 14 + (2 * (2 * 14 * 14 + 5 * ℓ * 2 * (2 ^ b - 1) * B_ksk) * 14 +
        5 * ℓ * 2 * (2 ^ b - 1) * B_ksk) + BGV.bgvPowNoise 2 5 b ℓ B_ksk 14 4) := by
  have hc0 : signPolyCoeff 5 0 = 2 := by decide
  have hc1 : signPolyCoeff 5 1 = 4 := by decide
  have hv2 : (2 : ZMod 5).valMinAbs = 2 := by decide
  have hv4 : (4 : ZMod 5).valMinAbs = -1 := by decide
  have hinv : ((2 : ZMod 5)⁻¹).valMinAbs = -2 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
    decide
  simp only [BGV.bgvLtNoise, BGV.bgvSignNoise, BGV.bgvOddSumNoise, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceMul, hinv, hc0, hc1, (by decide : (2 : ZMod 5) ≠ 0),
    (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte, hv2, hv4]
  rw [BGV.bgvPowNoise, BGV.bgvPowNoise]
  norm_num [BGV.bgvPowNoise]

private theorem witCmp_rkg_bd : rkgNoiseBound 2 2 1 1 1 1 1 1 = 70 := by
  norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]

private theorem witCmp_bfvMul_le {q : ℕ} (hq : q = 2 ^ 33 ∨ q = 2 ^ 31 - 1)
    {B_ksk B_s B₁ B₂ C₁ C₂ : ℕ}
    (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂) (hC₁ : C₁ ≤ 10 ^ 4) (hC₂ : C₂ ≤ 10 ^ 4)
    (hBs : B_s ≤ 2) (hBk : B_ksk ≤ 70) :
    BFV.mulNoise 2 5 q 1 (if q = 2 ^ 33 then 33 else 31) B_ksk B_s B₁ B₂ ≤
      38 * (C₁ + C₂) + 4760 := by
  have hT0 : 0 ≤ BFV.tensorNoiseBound 2 5 q B_s B₁ B₂ := by
    unfold BFV.tensorNoiseBound BFV.scaledProdNoiseBound
    positivity
  have hmod : q % 5 = 2 := by rcases hq with rfl | rfl <;> decide
  have hqlo : 2147483647 ≤ q := by rcases hq with rfl | rfl <;> omega
  have hK : (2 * B_s + 3) / 2 ≤ 3 := by omega
  have hrnd : 1 + 2 * B_s + 2 ^ 2 * B_s ^ 2 ≤ 21 := by nlinarith
  have hqbd : BFV.tensorNoiseBound 2 5 q B_s B₁ B₂ ≤ ((38 * (C₁ + C₂) + 140 : ℕ) : ℚ) := by
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    have hB1q : (B₁ : ℚ) ≤ 10 ^ 4 := by exact_mod_cast h1.trans hC₁
    have hB2q : (B₂ : ℚ) ≤ 10 ^ 4 := by exact_mod_cast h2.trans hC₂
    have hdiv : (5 : ℚ) / (q : ℚ) * (2 * (B₁ : ℚ) * (B₂ : ℚ)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
      have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 10 ^ 8 := by nlinarith
      cast_linarith [hqlo, hprod]
    have hKq : (((2 * B_s + 3) / 2 : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hK
    have hsum : (B₁ : ℚ) + (B₂ : ℚ) ≤ (C₁ : ℚ) + (C₂ : ℚ) := by exact_mod_cast Nat.add_le_add h1 h2
    have hlin : (2 : ℚ) * (5 * (((2 * B_s + 3) / 2 : ℕ) : ℚ) + 4) * ((B₁ : ℚ) + (B₂ : ℚ)) ≤
        38 * ((C₁ : ℚ) + (C₂ : ℚ)) := by nlinarith
    simp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound, hmod]
    cast_linarith [hrnd, hdiv, hlin]
  have hfl : ⌊BFV.tensorNoiseBound 2 5 q B_s B₁ B₂⌋₊ ≤ 38 * (C₁ + C₂) + 140 := by
    exact_mod_cast (Nat.floor_le hT0).trans hqbd
  have hks : (if q = 2 ^ 33 then 33 else 31) * 2 * (2 ^ 1 - 1) * B_ksk ≤ 4620 := by
    simp only [Nat.reducePow, Nat.reduceSub, mul_one]
    split_ifs <;> omega
  simp only [BFV.mulNoise]
  omega

private theorem witCmp_bfvLt_lt {q : ℕ} (hq : q = 2 ^ 33 ∨ q = 2 ^ 31 - 1)
    {B_ksk B_s : ℕ} (hBs : B_s ≤ 2) (hBk : B_ksk ≤ 70) :
    BFV.bfvLtNoise 2 5 q 1 (if q = 2 ^ 33 then 33 else 31) B_ksk B_s 1 1 ≤ 3700000 := by
  have hmod : q % 5 = 2 := by rcases hq with rfl | rfl <;> decide
  have hm2 := witCmp_bfvMul_le hq (B₁ := 4) (B₂ := 4) (C₁ := 4) (C₂ := 4) le_rfl le_rfl
    (by decide) (by decide) hBs hBk
  have hm3 : BFV.bfvPowNoise 2 5 q 1 (if q = 2 ^ 33 then 33 else 31) B_ksk B_s 4 3 ≤ 200000 := by
    rw [BFV.bfvPowNoise]
    norm_num [BFV.bfvPowNoise]
    exact (witCmp_bfvMul_le hq hm2 le_rfl (by decide) (by decide) hBs hBk).trans (by decide)
  have hm4 : BFV.bfvPowNoise 2 5 q 1 (if q = 2 ^ 33 then 33 else 31) B_ksk B_s 4 4 ≤ 400000 := by
    rw [BFV.bfvPowNoise]
    norm_num [BFV.bfvPowNoise]
    exact (witCmp_bfvMul_le hq hm2 hm2 (by decide) (by decide) hBs hBk).trans (by decide)
  have hc0 : signPolyCoeff 5 0 = 2 := by decide
  have hc1 : signPolyCoeff 5 1 = 4 := by decide
  have hinv : (2 : ZMod 5)⁻¹.val = 3 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
    decide
  simp only [BFV.bfvLtNoise, BFV.bfvSignNoise, BFV.bfvOddSumNoise, BFV.bfvScalarMulNoise,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, hmod, hinv, hc0, hc1,
    (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte,
    show (2 : ZMod 5).val = 2 from rfl, show (4 : ZMod 5).val = 4 from rfl, BFV.bfvPowNoise.eq_2]
  omega

private theorem witCmp_bgvEnc {q : ℕ} (s : Negacyclic (ZMod q) 2) (a : Negacyclic (ZMod q) 2)
    (m : Negacyclic (ZMod 5) 2) :
    ∃ v : Negacyclic ℤ 2, (BGV.encrypt 5 s a (1 : Negacyclic ℤ 2) m).phase s = castPoly v ∧
      castPoly (q := 5) v = m ∧ ∀ k, |v.coeffs k| ≤ (7 : ℕ) :=
  ⟨centerLiftPoly m + (5 : ℤ) • 1, BGV.phase_encrypt 5 s a 1 m,
    by rw [map_add, castPoly_centerLiftPoly,
      show (5 : ℤ) • (1 : Negacyclic ℤ 2) = ((5 : ℕ) : ℤ) • 1 from rfl,
      castPoly_smul_self, add_zero],
    fun k => (BGV.abs_encrypt_phase_le (B_e := 1) m Negacyclic.abs_one_coeffs_le k).trans
      (by norm_num)⟩

private def witCmpPrimeCert : List Cslib.Pratt.Step :=
  [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨7, 3, [2, 3]⟩, ⟨5, 2, [2, 2]⟩, ⟨11, 2, [2, 5]⟩,
   ⟨31, 3, [2, 3, 5]⟩, ⟨151, 6, [2, 3, 5, 5]⟩, ⟨331, 3, [2, 3, 5, 11]⟩,
   ⟨2147483647, 7, [2, 3, 3, 7, 11, 31, 151, 331]⟩]

private theorem witCmp_prime_mersenne31 : Nat.Prime (2 ^ 31 - 1) :=
  Cslib.Pratt.prime_of_certifies (cert := witCmpPrimeCert) (by decide +kernel)

private theorem witCmp_smudge_lt_one {m B_e : ℕ} (hm : 1 ≤ m) :
    ((((2 * B_e : ℕ) : ℝ≥0) / (2 * ((2 * m * B_e : ℕ) : ℝ≥0) + 1) : ℝ≥0)) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, div_lt_one (by positivity)]
  cast_nlinarith [hm, Nat.zero_le B_e]

-- W1a: Additive `N = 2` (`witCmpS 0 ≠ witCmpS 1`, `d = 2, t = 5, q = 2 ^ 33, b = 1, ℓ = 33`)
-- composing 2-round `isKSK_rkg` (`rkgNoiseBound = 70`) with `threshold_rkg_bgvLt_decrypt_eq`,
-- `threshold_bfvLt_decrypt_eq`, and `threshold_bfvCompare_partialDecrypt_multi_closeTo` `< 1`.
private example :
    let q : ℕ := 2 ^ 33
    let S_int : Negacyclic ℤ 2 := ∑ i : Fin 2, witCmpS i
    let pk := PublicKey.keyGenDet 5 (castPoly (q := q) S_int) (1 : Negacyclic (ZMod q) 2)
      (castPoly (1 : Negacyclic ℤ 2))
    let h0 := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 5 1 pk (castPoly (witCmpS i))
        (fun _ : Fin 33 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlk := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 5 pk h0 (castPoly (witCmpS i))
        (fun _ : Fin 33 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let pkB := PublicKey.keyGenDet 1 (castPoly (q := q) S_int) (1 : Negacyclic (ZMod q) 2)
      (castPoly (1 : Negacyclic ℤ 2))
    let h0B := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 1 1 pkB (castPoly (witCmpS i))
        (fun _ : Fin 33 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlkB := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 1 pkB h0B (castPoly (witCmpS i))
        (fun _ : Fin 33 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let ctA := BGV.encrypt 5 (castPoly S_int) (1 : Negacyclic (ZMod q) 2) 1 1
    let ctB := BGV.encrypt 5 (castPoly S_int) (1 : Negacyclic (ZMod q) 2) 1 2
    let ctAB := BFV.encrypt 5 (castPoly S_int) (1 : Negacyclic (ZMod q) 2) 1 1
    let ctBB := BFV.encrypt 5 (castPoly S_int) (1 : Negacyclic (ZMod q) 2) 1 2
    let B_eB := BFV.bfvLtNoise 2 5 q 1 33 70 (2 * 1) 1 1
    let B_smB := 2 * 1 * B_eB
    let targetB := castPoly (q := q) ((BFV.delta q 5 : ℤ) •
      BFV.plainLift (aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5)))
    witCmpS 0 ≠ witCmpS 1 ∧
      bgvDecrypt 5 Finset.univ (BGV.bgvLt 5 1 33 rlk ctA ctB)
        (fun i => bgvPartial 5 (BGV.bgvLt 5 1 33 rlk ctA ctB) (castPoly (witCmpS i)) 1) =
          aeval (2 - 1) (ltPoly 5) ∧
      bfvDecrypt 5 Finset.univ (BFV.bfvLt 5 1 33 rlkB ctAB ctBB)
        (fun i => bfvPartial (BFV.bfvLt 5 1 33 rlkB ctAB ctBB) (castPoly (witCmpS i)) 1) =
          aeval (2 - 1) (ltPoly 5) ∧
      CloseTo (multiAdditiveReal (Q := 1) 1 B_smB (castPoly S_int)
          (fun _ => BFV.bfvLt 5 1 33 rlkB ctAB ctBB) ({0} : Finset (Fin 2)))
        (multiAdditiveSim (Q := 1) 1 B_smB (fun _ => BFV.bfvLt 5 1 33 rlkB ctAB ctBB)
          (fun _ => targetB) ({0} : Finset (Fin 2)) (by decide))
        (∑ _ : Fin 1, ((((2 * B_eB : ℕ) : ℝ≥0) / (2 * B_smB + 1) : ℝ≥0))) ∧
      ((((2 * B_eB : ℕ) : ℝ≥0) / (2 * B_smB + 1) : ℝ≥0)) < 1 := by
  intro q S_int pk h0 rlk pkB h0B rlkB ctA ctB ctAB ctBB B_eB B_smB targetB
  have hdecG : 2 * (BGV.bgvLtNoise 2 5 1 33 70 7 7 + 2 * 5 * 1) < q := by
    rw [witCmp_bgvLt5, witCmp_bgvPow4]
    norm_num [q]
  have hltB := witCmp_bfvLt_lt (q := q) (Or.inl rfl) (B_ksk := 70) (B_s := 2)
    (by decide) (by decide)
  have hdecB : 2 * (5 * (BFV.bfvLtNoise 2 5 q 1 33 70 (2 * 1) 1 1 + 2 * 1) + (q % 5) * 4) < q := by
    have : q % 5 = 2 := by decide
    simp only [show (2 * 1 : ℕ) = 2 from rfl, this, show (if q = 2 ^ 33 then 33 else 31) = 33
      by decide] at hltB ⊢
    omega
  obtain ⟨errB, hrkgB, herrB⟩ := isKSK_rkg (ℓ := 33) 1 1 pkB 1 witCmpS 1 (fun _ _ => 1)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) rfl witCmpS_bd
    Negacyclic.abs_one_coeffs_le (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le)
  have hkeyB : q ≤ 2 ^ (33 * 1) ∧ ∃ e_int : Fin 33 → Negacyclic ℤ 2,
      IsKSK 1 (castPoly S_int) (castPoly S_int ^ 2) rlkB e_int ∧
        ∀ j k, |(e_int j).coeffs k| ≤ (70 : ℕ) :=
    ⟨by decide, errB, by simpa only [Nat.cast_one, one_smul] using hrkgB,
      fun j k => by simpa only [witCmp_rkg_bd] using herrB j k⟩
  have hbgv := threshold_rkg_bgvLt_decrypt_eq (t := 5) (q := q) ⟨2, rfl⟩ 1 33 1 1 1 1 1 1 7 7 1
    pk 1 witCmpS 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 1) ctA ctB 1 2 (fun _ => 1) (fun _ _ => rfl) (fun _ _ => witCmpS_bd)
    (fun _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => witCmp_bgvEnc _ 1 1)
    (fun _ _ => witCmp_bgvEnc _ 1 2) (fun _ _ => by decide)
    (fun _ _ _ k => Negacyclic.abs_one_coeffs_le k) (fun _ _ => witCmp_rkg_bd ▸ hdecG)
  have hbfv := threshold_bfvLt_decrypt_eq (t := 5) (q := q) ⟨2, rfl⟩ (b := 1) (ℓ := 33)
    (B_ksk := 70) (B_s := 1) (B_a := 1) (B_b := 1) (B_sm := 1) witCmpS (fun _ => witCmpS_bd)
    rlkB ctAB ctBB 1 2 1 1 (fun _ => 1) (BFV.phase_encrypt 5 _ 1 1 1) (BFV.phase_encrypt 5 _ 1 1 2)
    Negacyclic.abs_one_coeffs_le Negacyclic.abs_one_coeffs_le (fun _ => hkeyB)
    (fun _ => Negacyclic.abs_one_coeffs_le) hdecB
  have hbfvSim := threshold_bfvCompare_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := q)
    (n := 2) (Q := 1) (B_sm := B_smB) (fun _ => ⟨2, rfl⟩) 1 33 70 1 1 1 witCmpS
    (fun _ _ => witCmpS_bd) rlkB (fun _ => ctAB) (fun _ => ctBB) (fun _ => 1) (fun _ => 2)
    (fun _ => 1) (fun _ => 1) (fun _ => BFV.phase_encrypt 5 _ 1 1 1)
    (fun _ => BFV.phase_encrypt 5 _ 1 1 2) (fun _ => Negacyclic.abs_one_coeffs_le)
    (fun _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => hkeyB) ({0} : Finset (Fin 2)) (by decide)
  exact ⟨witCmpS_ne, hbgv, hbfv, hbfvSim,
    by simpa only [B_smB] using witCmp_smudge_lt_one (m := 1) (B_e := B_eB) (by decide)⟩

-- W1b: Shamir `2`-of-`3` (`k = 1, n = 3, q = 2 ^ 31 - 1` prime, `S = {1, 2}`, `C = {0} ⊈ S`,
-- `d = 2, t = 5, b = 1, ℓ = 31`) verifying `shamir_bgvLt_decrypt_eq`, `shamir_bfvLt_decrypt_eq`,
-- and `shamir_bgvCompare_multiShamir_closeTo` with RHS `< 1`.
private example :
    let q : ℕ := 2 ^ 31 - 1
    have hqp : Fact (Nat.Prime q) := ⟨witCmp_prime_mersenne31⟩
    let hkn : 1 < 3 := by decide
    let hnq : 3 < q := by norm_num [q]
    let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
    let S : Finset (Fin 3) := {1, 2}
    let s : Negacyclic ℤ 2 := 1
    let r : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 3
    let rlk := kskEncrypt 1 (castPoly (q := q) s) (castPoly s ^ 2) (fun _ : Fin 31 => 1)
      (fun _ => (5 : ℤ) • 1)
    let rlkB := kskEncrypt 1 (castPoly (q := q) s) (castPoly s ^ 2) (fun _ : Fin 31 => 1)
      (fun _ => (1 : Negacyclic ℤ 2))
    let ctA := BGV.encrypt 5 (castPoly (q := q) s) 1 1 1
    let ctB := BGV.encrypt 5 (castPoly (q := q) s) 1 1 2
    let ctAB := BFV.encrypt 5 (castPoly (q := q) s) 1 1 1
    let ctBB := BFV.encrypt 5 (castPoly (q := q) s) 1 1 2
    let B_e := (BGV.bgvLtNoise 2 5 1 31 1 7 7 + 5 / 2) / 5
    let B_sm := 2 * 36 * 2 * B_e
    shamirBgvDecrypt 5 hcop S (BGV.bgvLt 5 1 31 rlk ctA ctB)
      (fun i => shamirPartial 3 5 (BGV.bgvLt 5 1 31 rlk ctA ctB)
        (shamirShare hkn hnq r (castPoly s) i) 1) =
        aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5) ∧
    shamirBfvDecrypt 5 hcop S (BFV.bfvLt 5 1 31 rlkB ctAB ctBB)
      (fun i => shamirPartial 3 1 (BFV.bfvLt 5 1 31 rlkB ctAB ctBB)
        (shamirShare hkn hnq r (castPoly s) i) 1) =
        aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5) ∧
    CloseTo (multiShamirReal hkn hnq 5 B_sm (castPoly s)
        (fun _ : Fin 1 => BGV.bgvLt 5 1 31 rlk ctA ctB) S {0})
      (multiShamirSim hkn hnq 5 B_sm (fun _ : Fin 1 => BGV.bgvLt 5 1 31 rlk ctA ctB)
        (fun _ => castPoly (centerLiftPoly (aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5))))
        S {0} {0} (by decide))
      (∑ _ : Fin 1, ((((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1) : ℝ≥0)) ∧
    ((((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * B_e : ℕ) : ℝ≥0) /
      (2 * B_sm + 1) : ℝ≥0) < 1 := by
  intro q hqp hkn hnq hcop S s r rlk rlkB ctA ctB ctAB ctBB B_e B_sm
  let _ : Fact (Nat.Prime q) := hqp
  have hdecG : 2 * (Nat.factorial 3 ^ 2 * BGV.bgvLtNoise 2 5 1 31 1 7 7 +
      S.card * Nat.factorial 3 ^ 2 * 5 * 1) < q := by
    have hS : S.card = 2 := by decide
    rw [hS, witCmp_bgvLt5, witCmp_bgvPow4]
    norm_num [q, Nat.factorial]
  have hltB := witCmp_bfvLt_lt (q := q) (Or.inr rfl) (B_ksk := 1) (B_s := 1) (by decide) (by decide)
  have hdecB : 2 * (5 * (Nat.factorial 3 ^ 2 * BFV.bfvLtNoise 2 5 q 1 31 1 1 1 1 +
      S.card * Nat.factorial 3 ^ 2 * 1) + (q % 5) * (Nat.factorial 3 ^ 2 * 4)) < q := by
    have hS : S.card = 2 := by decide
    have hmod : q % 5 = 2 := by decide
    have hfac : Nat.factorial 3 = 6 := by decide
    have hqv : q = 2147483647 := rfl
    simp only [hS, hmod, hfac, show (if q = 2 ^ 33 then 33 else 31) = 31 by decide] at hltB ⊢
    omega
  have hlt_rhs : ((((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * B_e : ℕ) : ℝ≥0) /
      (2 * B_sm + 1) : ℝ≥0) < 1 := by
    have hsc : (S \ {0}).card = 2 := by decide
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, div_lt_one (by positivity)]
    have hB : B_sm = 144 * B_e := by dsimp only [B_sm]
    rw [hsc, hfac, hB]
    push_cast
    linarith
  refine ⟨shamir_bgvLt_decrypt_eq (t := 5) ⟨2, rfl⟩ hkn hnq hcop 1 31 1 7 7 1 r (castPoly s) S
      (by decide) rlk (fun _ => 1) ctA ctB 1 2 (fun _ => 1)
      (fun _ _ => witCmp_bgvEnc _ 1 1) (fun _ _ => witCmp_bgvEnc _ 1 2) (fun _ _ => by decide)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ k => Negacyclic.abs_one_coeffs_le k)
      (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => hdecG),
    shamir_bfvLt_decrypt_eq (t := 5) ⟨2, rfl⟩ hkn hnq hcop r s S (by decide) rlkB ctAB ctBB 1 2 1 1
      (fun _ => 1) (BFV.phase_encrypt 5 _ 1 1 1) (BFV.phase_encrypt 5 _ 1 1 2)
      Negacyclic.abs_one_coeffs_le Negacyclic.abs_one_coeffs_le
      (fun _ => ⟨by decide, Negacyclic.abs_one_coeffs_le, fun _ => 1,
        isKSK_kskEncrypt 1 _ _ _ _, fun _ => Negacyclic.abs_one_coeffs_le⟩)
      (fun _ _ => Negacyclic.abs_one_coeffs_le) hdecB,
    shamir_bgvCompare_multiShamir_closeTo (d := 2) (t := 5) (q := q) (k := 1) (n := 3) (Q := 1)
      (B_sm := B_sm) (fun _ => ⟨2, rfl⟩) hkn hnq 1 31 1 7 7 (castPoly s) rlk (fun _ => 1)
      (fun _ => ctA) (fun _ => ctB) (fun _ => 1) (fun _ => 2) S {0} {0} (by decide) (by decide)
      (fun _ _ => witCmp_bgvEnc _ 1 1) (fun _ _ => witCmp_bgvEnc _ 1 2) (fun _ _ => by decide)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ k => Negacyclic.abs_one_coeffs_le k),
    hlt_rhs⟩

-- W2: Boundaries — mult-free `t = 2` `bgvEq` and `t = 3` `bgvSign` with `b = ℓ = 0` and arbitrary
-- `rlk`, plus `Q = 0` exact `CloseTo` distance `0`.
private example (rlk₂ : KeySwitchKey 2 17 0) (rlk₃ : KeySwitchKey 2 23 0)
    (rlk₀ : KeySwitchKey 2 17 0) :
    let s₂ : Fin 2 → Negacyclic (ZMod 17) 2 := ![0, 1]
    let s₃ : Fin 2 → Negacyclic (ZMod 23) 2 := ![0, 1]
    let ct₂ := BGV.bgvEq 2 0 0 rlk₂ (BGV.encrypt 2 (∑ i, s₂ i) 1 0 1)
      (BGV.encrypt 2 (∑ i, s₂ i) 1 0 0)
    let ct₃ := BGV.bgvSign 3 0 0 rlk₃ (BGV.encrypt 3 (∑ i, s₃ i) 1 0 1)
    bgvDecrypt 2 Finset.univ ct₂ (fun i => bgvPartial 2 ct₂ (s₂ i) 1) = aeval (1 - 0) (eqPoly 2) ∧
    bgvDecrypt 3 Finset.univ ct₃ (fun i => bgvPartial 3 ct₃ (s₃ i) 1) = aeval 1 (signPoly 3) ∧
    CloseTo (multiAdditiveReal (1 : ℤ) 1 (∑ i, s₂ i) Fin.elim0 ({0} : Finset (Fin 2)))
      (multiAdditiveSim (1 : ℤ) 1 Fin.elim0 Fin.elim0 {0} (by decide)) 0 := by
  intro s₂ s₃ ct₂ ct₃
  have hdec₂ : 2 * (BGV.bgvEqNoise 2 2 0 0 0 1 1 + 2 * 2 * 1) < 17 := by
    simp only [BGV.bgvEqNoise, Nat.reduceSub, BGV.bgvPowNoise.eq_2]
    norm_num
  have hdec₃ : 2 * (BGV.bgvSignNoise 2 3 0 0 0 1 + 2 * 3 * 1) < 23 := by
    have hc0 : signPolyCoeff 3 0 = 1 := by decide
    have hv : (1 : ZMod 3).valMinAbs = 1 := by decide
    simp only [BGV.bgvSignNoise, BGV.bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, hc0,
      (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte, hv, Nat.reduceMul, Nat.reduceAdd,
      BGV.bgvPowNoise.eq_2]
    norm_num
  have h2 := threshold_bgvEq_decrypt_eq 0 0 0 1 1 1 (∑ i, s₂ i) s₂ rfl rlk₂ Fin.elim0
    (BGV.encrypt 2 (∑ i, s₂ i) 1 0 1) (BGV.encrypt 2 (∑ i, s₂ i) 1 0 0) 1 0 (fun _ => 1)
    (fun _ _ => ⟨centerLiftPoly 1, by simp, castPoly_centerLiftPoly _,
      fun k => (abs_centerLiftPoly_le _ k).trans (by decide)⟩)
    (fun _ _ => ⟨centerLiftPoly 0, by simp, castPoly_centerLiftPoly _,
      fun k => (abs_centerLiftPoly_le _ k).trans (by decide)⟩)
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => hdec₂)
  have h3 := threshold_bgvSign_decrypt_eq ⟨1, rfl⟩ 0 0 0 1 1 (∑ i, s₃ i) s₃ rfl rlk₃ Fin.elim0
    (BGV.encrypt 3 (∑ i, s₃ i) 1 0 1) 1 (fun _ => 1)
    (fun _ _ => ⟨centerLiftPoly 1, by simp, castPoly_centerLiftPoly _,
      fun k => (abs_centerLiftPoly_le _ k).trans (by decide)⟩)
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => hdec₃)
  have h0 := threshold_bgvCompare_partialDecrypt_multi_closeTo (t := 1) (Q := 0) (B_sm := 1)
    (fun h => absurd rfl h) 0 0 0 0 0 (∑ i, s₂ i) rlk₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    Fin.elim0 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) ({0} : Finset (Fin 2))
    (by decide)
  refine ⟨h2, h3, ?_⟩
  have h1 : (fun cIdx : Fin 0 => BGV.bgvLt 1 0 0 rlk₀ cIdx.elim0 cIdx.elim0) = Fin.elim0 :=
    funext fun i => i.elim0
  have h2' : (fun cIdx : Fin 0 => castPoly (q := 17) (centerLiftPoly
      (aeval ((cIdx.elim0 : Negacyclic (ZMod 1) 2) - cIdx.elim0) (ltPoly 1)))) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [h1, h2'] at h0
  exact h0.mono (by simp)

-- W3: Closed full-corruption negative witness (`n = 2, d = 2, t = 5, q = 2 ^ 27, Q = 1`): proves
-- BOTH the admitted `C = {0}` `CloseTo` RHS `< 1` (`B_sm = 2 * 2 * B_e`) AND exact
-- `Game.advantage = 1` at `C = Finset.univ` on real `bgvLt` outputs.
private example :
    let q : ℕ := 2 ^ 27
    let s : Negacyclic (ZMod q) 2 := ∑ i : Fin 2, castPoly (witCmpS i)
    let rlk := kskEncrypt 1 s (s ^ 2) (fun _ : Fin 27 => 1) (fun _ => (5 : ℤ) • 1)
    let ctA := BGV.encrypt 5 s 1 1 1
    let ctB := BGV.encrypt 5 s 1 1 2
    let ct := BGV.bgvLt 5 1 27 rlk ctA ctB
    let B_e := (BGV.bgvLtNoise 2 5 1 27 1 7 7 + 5 / 2) / 5
    let B_sm := 2 * 2 * B_e
    let target := castPoly (q := q) (centerLiftPoly (aeval ((2 : Negacyclic (ZMod 5) 2) - 1)
      (ltPoly 5)))
    let test : MultiAdditiveView 2 q 1 (Finset.univ : Finset (Fin 2)) → Bool :=
      fun v => decide (∑ i : Fin 2, v.1 ⟨i, Finset.mem_univ i⟩ = s)
    CloseTo (multiAdditiveReal (Q := 1) 5 B_sm s (fun _ => ct) ({0} : Finset (Fin 2)))
      (multiAdditiveSim (Q := 1) 5 B_sm (fun _ => ct) (fun _ => target) ({0} : Finset (Fin 2))
        (by decide))
      (∑ _ : Fin 1, ((((2 * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) ∧
    ((((2 * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0)) < 1 ∧
    Game.advantage ((multiAdditiveReal 5 B_sm s (fun _ => ct) Finset.univ).map test)
      ((multiAdditiveReal 5 B_sm 0 (fun _ => ct) Finset.univ).map test) = 1 := by
  intro q s rlk ctA ctB ct B_e B_sm target test
  have hsim := threshold_bgvCompare_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := q) (n := 2)
    (Q := 1) (B_sm := B_sm) (fun _ => ⟨2, rfl⟩) 1 27 1 7 7 s rlk (fun _ => 1)
    (fun _ => ctA) (fun _ => ctB) (fun _ => 1) (fun _ => 2)
    (fun _ _ => witCmp_bgvEnc s 1 1) (fun _ _ => witCmp_bgvEnc s 1 2)
    (fun _ _ => by decide) (fun _ _ => isKSK_kskEncrypt 1 s _ _ _)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le _) {0} (by decide)
  have hmap (k : Negacyclic (ZMod q) 2) :
      (multiAdditiveReal 5 B_sm k (fun _ => ct) Finset.univ).map test =
        _root_.PMF.pure (decide (k = s)) := by
    ext b
    rw [multiAdditiveReal, _root_.PMF.map_bind, _root_.PMF.bind_apply,
      show (_root_.PMF.pure (decide (k = s))) b =
        ∑' sh, (ProbComp.eval (ProbComp.sampleAdditiveShares 2 k)) sh *
          _root_.PMF.pure (decide (k = s)) b by
        rw [← _root_.PMF.bind_apply, _root_.PMF.bind_const]]
    refine tsum_congr fun sh => ?_
    by_cases hsh : sh ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2 k)).support
    · have hsum : ∑ i : Fin 2, sh i = k := ProbComp.sum_sampleAdditiveShares k hsh
      congr 1
      rw [_root_.PMF.map_comp,
        show test ∘ _ = Function.const _ (decide (k = s)) from
          funext fun _ => by simp only [Function.comp_apply, test, hsum, Function.const_apply],
        PMF.map_const]
    · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr hsh, zero_mul, zero_mul]
  have hsne : (0 : Negacyclic (ZMod q) 2) ≠ s := by
    intro h
    have h0 := congrArg (fun p : Negacyclic (ZMod q) 2 => p.coeffs 0) h
    simp only [s, Fin.sum_univ_two, witCmpS, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_zero, Pi.zero_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom] at h0
    exact absurd h0 (by decide)
  refine ⟨hsim,
    by simpa only [B_sm] using witCmp_smudge_lt_one (m := 2) (B_e := B_e) (by decide), ?_⟩
  rw [hmap s, hmap 0, decide_eq_true rfl, decide_eq_false hsne]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
