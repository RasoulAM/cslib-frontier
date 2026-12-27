/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Crypto.Protocols.CircleSTARK.Mersenne31
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.NormNum

/-!
# BGV Phase-Simulation Bridges and Collective-RKG Less-Than Decryption

Provides circuit-agnostic `Q`-query smudging-simulation bridges for BGV phase invariants (built on
`Cslib.Crypto.RLWE.bgv_exists_scaled_err` from
`CslibFrontier/Crypto/Computational/RLWE/CenterLift.lean` and
`ThresholdFHE.{smudgingError,multiAdditive_closeTo,multiShamir_closeTo}`), together with an
end-to-end 2-round collective-key BGV less-than decryption theorem:

1. **Circuit-agnostic BGV `Q`-query phase simulation (`bgvPhase_partialDecrypt_multi_closeTo`,
   `bgvPhase_multiShamir_closeTo`)**: given any `Q` fixed ciphertexts satisfying the BGV phase
   invariant `(cts cIdx).phase s = castPoly v`, `castPoly (q := t) v = m cIdx`, and
   `∀ k, |v.coeffs k| ≤ B_v`, proves unconditional `CloseTo` distance at most
   `Q * smudgingError d ((B_v + t / 2) / t) B_sm` (additive `n`-of-`n`) or
   `Q * smudgingError ((S \ C).card * d * n.factorial ^ 2) ((B_v + t / 2) / t) B_sm` (Shamir
   `(k + 1)`-of-`n`), valid for all `t : ℕ` (including `t = 0`), with `Q ≠ 0 → d ≠ 0 →` guards.
2. **End-to-end collective-PK + collective-RKG BGV less-than decryption
   (`threshold_rkg_bgvLt_decrypt_eq`)**: composes `ThresholdFHE.collectivePK`
   (`collectivePK_eq_keyGenDet`), 2-round `ThresholdFHE.isKSK_rkg`, `BGV.bgvLt_phase_and_noise_le`,
   and 1-round additive `ThresholdFHE.bgv_decrypt_correct` over `Negacyclic (ZMod q) d`. For
   `2 ≤ n`, no single party holds `∑ i, s i` during `collectivePK` share generation, either `RKG`
   round, or `bgvPartial` decryption (`n = 1` is also covered deterministically).

## Scope

* Passive (honest-but-curious) model with fixed, non-adaptive ciphertexts `cts` and fixed corrupt
  coalition `C`. Both simulation theorems use `noncomputable` ideal `PMF` simulators
  (`multiAdditiveSim`, `multiShamirSim`) with no PPT witness, and cover only partial-decryption
  transcripts (not `collectivePK`, `rlk`, `RKG` round messages, or computational RLWE security).
* `multiAdditiveReal` and `multiShamirReal` draw fresh uniform `ZMod q` sharings of `s` rather than
  reusing bounded integer shares `s i` (such as those in `threshold_rkg_bgvLt_decrypt_eq`).
* `threshold_rkg_bgvLt_decrypt_eq` is deterministic correctness only, takes arbitrary input
  ciphertexts satisfying the BGV phase invariants (not restricted to `PublicKey.encryptDet`), and
  recovers the ring-level polynomial evaluation `aeval (m_b - m_a) (ltPoly t)` without assuming
  `[Fact t.Prime]`. Interpreting that polynomial as a comparison indicator requires `[Fact t.Prime]`
  and half-range inputs via `FiniteFieldCompare.eval_ltPoly` (and a primitive root for
  `SlotBatching.batchEquiv`).
* Reuses `bgv_exists_scaled_err` (`CslibFrontier/Crypto/Computational/RLWE/CenterLift.lean`),
  `CircleSTARK.prime_mersenne31`,
  `ThresholdFHE.{smudgingError,mul_smudgingError_lt_one_iff,multiAdditive_closeTo}`,
  `ThresholdFHE.{collectivePK,collectivePK_eq_keyGenDet,isKSK_rkg,bgv_decrypt_correct}`,
  `ThresholdFHE.multiShamir_closeTo`, `Negacyclic.{abs_one_coeffs_le,abs_sum_coeffs_le}`, and
  `Probability.PMF.{bind_eq_pure_of_forall_mem_support,map_eq_pure_iff}`.
* Active/malicious security, zero-knowledge proofs, adaptive corruption, modulus switching, and
  RNS/NTT execution are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.bgvPhase_partialDecrypt_multi_closeTo`: circuit-agnostic
  `Q`-query additive `n`-of-`n` smudging simulation for BGV phase invariants.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvPhase_multiShamir_closeTo`: circuit-agnostic `Q`-query Shamir
  `(k + 1)`-of-`n` smudging simulation for BGV phase invariants.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bgvLt_decrypt_eq`: end-to-end 1-round collective
  `PK` + 2-round collective `RKG` + `BGV.bgvLt` + 1-round additive decryption correctness.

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
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.RLWE
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare Cslib.Probability
open Polynomial
open scoped NNReal

/-! ### 1. Circuit-Agnostic BGV `Q`-Query Phase-Simulation Bridges -/

private theorem bgvPhase_exists_scaled_errs {d t q Q B_v : ℕ}
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (m : Fin Q → Negacyclic (ZMod t) d)
    (hph_in : Q ≠ 0 → d ≠ 0 → ∀ cIdx : Fin Q, ∃ v : Negacyclic ℤ d,
      (cts cIdx).phase s = castPoly v ∧ castPoly (q := t) v = m cIdx ∧
      ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ)) :
    ∃ errs : Fin Q → Negacyclic ℤ d,
      (∀ cIdx : Fin Q, (cts cIdx).phase s =
        castPoly (q := q) (centerLiftPoly (m cIdx)) + castPoly ((t : ℤ) • errs cIdx)) ∧
      ∀ cIdx : Fin Q, ∀ k : Fin d, |(errs cIdx).coeffs k| ≤ (((B_v + t / 2) / t : ℕ) : ℤ) := by
  have herr_all (cIdx : Fin Q) : ∃ err : Negacyclic ℤ d,
      (cts cIdx).phase s =
        castPoly (q := q) (centerLiftPoly (m cIdx)) + castPoly ((t : ℤ) • err) ∧
      ∀ k : Fin d, |err.coeffs k| ≤ (((B_v + t / 2) / t : ℕ) : ℤ) := by
    by_cases hd0 : d = 0
    · subst hd0
      exact ⟨0, Negacyclic.ext (funext fun k => Fin.elim0 k), fun k => Fin.elim0 k⟩
    · obtain ⟨v, hph, hm, hv⟩ := hph_in (fun h => Fin.elim0 (h ▸ cIdx)) hd0 cIdx
      obtain ⟨err, herr, hbd⟩ := bgv_exists_scaled_err v (m cIdx) hm hv
      exact ⟨err, by rw [hph, herr, map_add], hbd⟩
  choose errs hphase herr using herr_all
  exact ⟨errs, hphase, herr⟩

/-- Unconditional `Q`-query additive `n`-of-`n` smudging simulation for arbitrary BGV ciphertexts
satisfying the lifted-phase invariant (valid for all `t : ℕ`, including `t = 0`). The ideal
simulator `multiAdditiveSim` is `noncomputable`, `cts` is fixed, and `multiAdditiveReal` samples
fresh uniform `ZMod q` shares of `s`. -/
theorem bgvPhase_partialDecrypt_multi_closeTo {d t q n Q B_v B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (m : Fin Q → Negacyclic (ZMod t) d)
    (hph_in : Q ≠ 0 → d ≠ 0 → ∀ cIdx : Fin Q, ∃ v : Negacyclic ℤ d,
      (cts cIdx).phase s = castPoly v ∧ castPoly (q := t) v = m cIdx ∧
      ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal (t : ℤ) B_sm s cts C)
      (multiAdditiveSim (t : ℤ) B_sm cts
        (fun cIdx => castPoly (q := q) (centerLiftPoly (m cIdx))) C hC)
      ((Q : ℝ≥0) * smudgingError d ((B_v + t / 2) / t) B_sm) := by
  obtain ⟨errs, hphase, herr⟩ := bgvPhase_exists_scaled_errs s cts m hph_in
  exact multiAdditive_closeTo (t : ℤ) s cts _ errs hphase herr C hC

/-- Unconditional `Q`-query Shamir `(k + 1)`-of-`n` smudging simulation for arbitrary BGV
ciphertexts satisfying the lifted-phase invariant (valid for all `t : ℕ`, including `t = 0`). The
ideal simulator `multiShamirSim` is `noncomputable`, `cts` is fixed, and `multiShamirReal` samples
fresh degree-`k` Shamir shares of `s`. -/
theorem bgvPhase_multiShamir_closeTo {d t q k n Q B_v B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (m : Fin Q → Negacyclic (ZMod t) d)
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hph_in : Q ≠ 0 → d ≠ 0 → ∀ cIdx : Fin Q, ∃ v : Negacyclic ℤ d,
      (cts cIdx).phase s = castPoly v ∧ castPoly (q := t) v = m cIdx ∧
      ∀ l : Fin d, |v.coeffs l| ≤ (B_v : ℤ)) :
    CloseTo (multiShamirReal hkn hnq (t : ℤ) B_sm s cts S C)
      (multiShamirSim hkn hnq (t : ℤ) B_sm cts
        (fun cIdx => castPoly (q := q) (centerLiftPoly (m cIdx))) S C L hCL)
      ((Q : ℝ≥0) * smudgingError ((S \ C).card * d * Nat.factorial n ^ 2)
        ((B_v + t / 2) / t) B_sm) := by
  obtain ⟨errs, hphase, herr⟩ := bgvPhase_exists_scaled_errs s cts m hph_in
  refine (multiShamir_closeTo hkn hnq (t : ℤ) B_sm s cts _ errs _ S C L hCL hL hphase herr).mono
    ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smudgingError,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact le_rfl

/-! ### 2. End-to-End Collective-PK + Collective-RKG BGV Less-Than Decryption -/

/-- End-to-end deterministic correctness composing 1-round `collectivePK`, 2-round collective
`RKG` (`isKSK_rkg`), `BGV.bgvLt`, and 1-round additive `n`-of-`n` `bgvDecrypt`. Each party's
public-key share, `RKG` round share, and `bgvPartial` use only `s i` (so for `2 ≤ n`, no single
party holds `∑ i, s i`; `n = 1` is also covered deterministically). Input ciphertexts are
arbitrary BGV phase lifts, and the conclusion recovers the ring-level polynomial evaluation
`aeval (m_b - m_a) (ltPoly t)` without assuming `[Fact t.Prime]`. -/
theorem threshold_rkg_bgvLt_decrypt_eq {d t q n : ℕ} (ht : Odd t)
    (b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ)
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s e_pk : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hpk : d ≠ 0 → 3 ≤ t → ∀ i : Fin n,
      pkShares i = PublicKey.keyGenDet t (castPoly (s i)) a (castPoly (e_pk i)))
    (hs : d ≠ 0 → 3 ≤ t → ∀ i k, |(s i).coeffs k| ≤ (B_s : ℤ))
    (hepk : d ≠ 0 → 3 ≤ t → ∀ i k, |(e_pk i).coeffs k| ≤ (B_pk : ℤ))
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
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) B_a B_b +
        n * t * B_sm) < q) :
    let pk := collectivePK a pkShares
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
  · have hpkEq : collectivePK a pkShares =
        PublicKey.keyGenDet t (castPoly (∑ i : Fin n, s i)) a (castPoly (∑ i : Fin n, e_pk i)) := by
      simpa only [map_sum] using
        collectivePK_eq_keyGenDet t a (fun i => castPoly (s i)) (fun i => castPoly (e_pk i))
          pkShares (hpk hd0 ht3)
    have hepkSum : ∀ k : Fin d, |(∑ i : Fin n, e_pk i).coeffs k| ≤ ((n * B_pk : ℕ) : ℤ) :=
      fun k => (Negacyclic.abs_sum_coeffs_le Finset.univ e_pk k
        (fun i _ => hepk hd0 ht3 i k)).trans_eq (by simp)
    obtain ⟨err, hrkg, herr⟩ := isKSK_rkg t b (collectivePK a pkShares) a s (∑ i, e_pk i)
      u e₀ e₁ r e₂ e₃ hpkEq (hs hd0 ht3) hepkSum (hu hd0 ht3) (he₀ hd0 ht3) (he₁ hd0 ht3)
      (hr hd0 ht3) (he₂ hd0 ht3) (he₃ hd0 ht3)
    have hd := hdec hd0 ht3
    obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvLt_phase_and_noise_le ht b ℓ _ B_a B_b
      (castPoly (∑ i, s i)) _ err ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0)
      (fun _ => by omega) (fun _ => hq hd0 ht3) (fun _ => hrkg) (fun _ => herr)
    exact bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm _ v _ e_sm
      hph hmod hv (hsm hd0 ht3) hd
  · have ht1 : t = 1 := by
      obtain ⟨j, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-! ### 3. Concrete Simultaneous, Boundary, and Negative Witnesses -/

private def witCmpS : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]]

private def witCmpAltMask {q : ℕ} : Negacyclic (ZMod q) 2 :=
  Negacyclic.ofCoeffs ![2, 3]

private def witCmpAltErr : Negacyclic ℤ 2 :=
  Negacyclic.ofCoeffs ![0, 1]

private theorem witCmpS_bd (i : Fin 2) (k : Fin 2) : |(witCmpS i).coeffs k| ≤ (1 : ℕ) := by
  fin_cases i <;> fin_cases k <;> decide

private theorem witCmpS_ne : witCmpS 0 ≠ witCmpS 1 := by
  intro h
  exact absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h) (by decide)

private theorem witCmpAltErr_bd (k : Fin 2) : |witCmpAltErr.coeffs k| ≤ (1 : ℕ) := by
  fin_cases k <;> decide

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

private theorem witCmp_rkg_bd : rkgNoiseBound 2 2 1 (2 * 1) 1 1 1 1 = 90 := by
  norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]

private theorem witCmp_bgvEnc {q : ℕ} (s a : Negacyclic (ZMod q) 2) (e : Negacyclic ℤ 2)
    (he : ∀ k : Fin 2, |e.coeffs k| ≤ (1 : ℕ)) (m : Negacyclic (ZMod 5) 2) :
    ∃ v : Negacyclic ℤ 2, (BGV.encrypt 5 s a e m).phase s = castPoly v ∧
      castPoly (q := 5) v = m ∧ ∀ k : Fin 2, |v.coeffs k| ≤ (7 : ℕ) :=
  ⟨centerLiftPoly m + (5 : ℤ) • e, BGV.phase_encrypt 5 s a e m,
    by rw [map_add, castPoly_centerLiftPoly,
      show (5 : ℤ) • e = ((5 : ℕ) : ℤ) • e from rfl,
      castPoly_smul_self, add_zero],
    fun k => (BGV.abs_encrypt_phase_le (B_e := 1) m he k).trans (by norm_num)⟩

-- W1a: Additive `n = 2` (`witCmpS 0 ≠ witCmpS 1`, `d = 2, t = 5, q = 2 ^ 44, b = 4, ℓ = 11`),
-- distinct input masks and errors, real `collectivePK` + 2-round `isKSK_rkg`
-- (`rkgNoiseBound = 90`), and ONE simultaneous `B_sm = 2 * B_e` satisfying both
-- `threshold_rkg_bgvLt_decrypt_eq` and `bgvPhase_partialDecrypt_multi_closeTo` with
-- `smudgingError < 1`.
private example :
    let q : ℕ := 2 ^ 44
    let a : Negacyclic (ZMod q) 2 := 1
    let pkShares : Fin 2 → Ciphertext 2 q := fun i =>
      PublicKey.keyGenDet 5 (castPoly (witCmpS i)) a (castPoly (1 : Negacyclic ℤ 2))
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 5 4 pk (castPoly (witCmpS i))
        (fun _ : Fin 11 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlk := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 5 pk h0 (castPoly (witCmpS i))
        (fun _ : Fin 11 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let sSum : Negacyclic (ZMod q) 2 := castPoly (∑ i : Fin 2, witCmpS i)
    let ctA := BGV.encrypt 5 sSum 1 1 1
    let ctB := BGV.encrypt 5 sSum witCmpAltMask witCmpAltErr 2
    let ct := BGV.bgvLt 5 4 11 rlk ctA ctB
    let B_v := BGV.bgvLtNoise 2 5 4 11 90 7 7
    let B_e := (B_v + 5 / 2) / 5
    let B_sm := 2 * B_e
    let e_sm : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![(B_sm : ℤ), (B_sm : ℤ)]
    let mOut : Negacyclic (ZMod 5) 2 := aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5)
    witCmpS 0 ≠ witCmpS 1 ∧
      bgvDecrypt 5 Finset.univ ct (fun i => bgvPartial 5 ct (castPoly (witCmpS i)) (e_sm i)) =
        mOut ∧
      CloseTo (multiAdditiveReal (Q := 1) 5 B_sm sSum (fun _ => ct) ({0} : Finset (Fin 2)))
        (multiAdditiveSim (Q := 1) 5 B_sm (fun _ => ct)
          (fun _ => castPoly (q := q) (centerLiftPoly mOut)) ({0} : Finset (Fin 2)) (by decide))
        ((1 : ℕ) * smudgingError 2 B_e B_sm) ∧
      ((1 : ℕ) : ℝ≥0) * smudgingError 2 B_e B_sm < 1 := by
  intro q a pkShares pk h0 rlk sSum ctA ctB ct B_v B_e B_sm e_sm mOut
  have hdec : 2 * (B_v + 2 * 5 * B_sm) < q := by
    dsimp only [B_sm, B_e, B_v]
    rw [witCmp_bgvLt5, witCmp_bgvPow4]
    norm_num [q]
  have hpkEq : pk =
      PublicKey.keyGenDet 5 sSum a (castPoly (∑ _ : Fin 2, (1 : Negacyclic ℤ 2))) := by
    simpa only [sSum, map_sum] using
      collectivePK_eq_keyGenDet 5 a (fun i => castPoly (witCmpS i))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) pkShares (fun _ => rfl)
  have hsum1 : ∀ k : Fin 2, |(∑ _ : Fin 2, (1 : Negacyclic ℤ 2)).coeffs k| ≤ ((2 * 1 : ℕ) : ℤ) :=
    fun k => (Negacyclic.abs_sum_coeffs_le Finset.univ (fun _ => (1 : Negacyclic ℤ 2)) k
      (fun _ _ => Negacyclic.abs_one_coeffs_le k)).trans_eq (by simp)
  obtain ⟨err, hrkg, herr⟩ := isKSK_rkg 5 4 pk a witCmpS (∑ _ : Fin 2, (1 : Negacyclic ℤ 2))
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    hpkEq witCmpS_bd hsum1 (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => Negacyclic.abs_one_coeffs_le)
  have hlt := BGV.bgvLt_phase_and_noise_le ⟨2, rfl⟩ 4 11 90 7 7 sSum rlk err ctA ctB 1 2
    (fun _ => witCmp_bgvEnc sSum 1 1 Negacyclic.abs_one_coeffs_le 1)
    (fun _ => witCmp_bgvEnc sSum witCmpAltMask witCmpAltErr witCmpAltErr_bd 2)
    (fun _ => by omega) (fun _ => by decide) (fun _ => hrkg)
    (fun _ j k => by simpa only [witCmp_rkg_bd] using herr j k)
  have hbgv := threshold_rkg_bgvLt_decrypt_eq (t := 5) (q := q) ⟨2, rfl⟩ 4 11 1 1 1 1 1 1 7 7 B_sm
    a pkShares witCmpS (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 1) (fun _ _ => 1) ctA ctB 1 2 e_sm (fun _ _ _ => rfl) (fun _ _ => witCmpS_bd)
    (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (fun _ _ => witCmp_bgvEnc sSum 1 1 Negacyclic.abs_one_coeffs_le 1)
    (fun _ _ => witCmp_bgvEnc sSum witCmpAltMask witCmpAltErr witCmpAltErr_bd 2)
    (fun _ _ => by decide)
    (fun _ _ _ k => by fin_cases k <;> simp [e_sm])
    (fun _ _ => witCmp_rkg_bd ▸ hdec)
  have hsim := bgvPhase_partialDecrypt_multi_closeTo (t := 5) (q := q) (n := 2) (Q := 1)
    (B_v := B_v) (B_sm := B_sm) sSum (fun _ => ct) (fun _ => mOut) (fun _ _ _ => hlt)
    ({0} : Finset (Fin 2)) (by decide)
  exact ⟨witCmpS_ne, hbgv, hsim, (mul_smudgingError_lt_one_iff 1 2 B_e B_sm).mpr (by omega)⟩

-- W1b: Shamir `2`-of-`3` (`k = 1, n = 3, q = CircleSTARK.mersenne31`, `S = {1, 2}, C = L = {0}`)
-- with distinct input masks and errors, reusing `CircleSTARK.prime_mersenne31` and proving
-- `bgvPhase_multiShamir_closeTo` with `smudgingError < 1`.
private example :
    let q : ℕ := CircleSTARK.mersenne31
    let hkn : 1 < 3 := by decide
    let hnq : 3 < q := by decide
    let S : Finset (Fin 3) := {1, 2}
    let s : Negacyclic (ZMod q) 2 := 1
    let rlk := kskEncrypt 1 s (s ^ 2) (fun _ : Fin 31 => 1) (fun _ => (5 : ℤ) • 1)
    let ctA := BGV.encrypt 5 s 1 1 1
    let ctB := BGV.encrypt 5 s witCmpAltMask witCmpAltErr 2
    let ct := BGV.bgvLt 5 1 31 rlk ctA ctB
    let B_v := BGV.bgvLtNoise 2 5 1 31 1 7 7
    let B_e := (B_v + 5 / 2) / 5
    let B_sm := (S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * B_e
    let mOut : Negacyclic (ZMod 5) 2 := aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5)
    CloseTo (multiShamirReal hkn hnq (Q := 1) 5 B_sm s (fun _ => ct) S {0})
      (multiShamirSim hkn hnq (Q := 1) 5 B_sm (fun _ => ct)
        (fun _ => castPoly (q := q) (centerLiftPoly mOut)) S {0} {0} (by decide))
      ((1 : ℕ) * smudgingError ((S \ {0}).card * 2 * Nat.factorial 3 ^ 2) B_e B_sm) ∧
    ((1 : ℕ) : ℝ≥0) * smudgingError ((S \ {0}).card * 2 * Nat.factorial 3 ^ 2) B_e B_sm < 1 := by
  intro q hkn hnq S s rlk ctA ctB ct B_v B_e B_sm mOut
  have hlt := BGV.bgvLt_phase_and_noise_le ⟨2, rfl⟩ 1 31 1 7 7 s rlk (fun _ => 1) ctA ctB 1 2
    (fun _ => witCmp_bgvEnc s 1 1 Negacyclic.abs_one_coeffs_le 1)
    (fun _ => witCmp_bgvEnc s witCmpAltMask witCmpAltErr witCmpAltErr_bd 2)
    (fun _ => by omega) (fun _ => by decide) (fun _ => isKSK_kskEncrypt 1 s _ _ _)
    (fun _ _ k => Negacyclic.abs_one_coeffs_le k)
  refine ⟨bgvPhase_multiShamir_closeTo (d := 2) (t := 5) (q := q) (k := 1) (n := 3) (Q := 1)
      (B_v := B_v) (B_sm := B_sm) hkn hnq s (fun _ => ct) (fun _ => mOut) S {0} {0}
      (by decide) (by decide) (fun _ _ _ => hlt), ?_⟩
  refine (mul_smudgingError_lt_one_iff 1 _ B_e B_sm).mpr ?_
  dsimp only [B_sm]
  omega

-- W2: Sharp boundary witnesses: `d = 0` (`Q = 1`), `t = 0` (`Q = 1`), `Q = 0` Shamir (`= 0`),
-- and `t = 1` `threshold_rkg_bgvLt_decrypt_eq` with `b = ℓ = 0` and arbitrary key shares.
private example (ct₀ : Ciphertext 0 17) (m₀ : Negacyclic (ZMod 5) 0)
    (pkShares : Fin 2 → Ciphertext 2 17) (s e_pk : Fin 2 → Negacyclic ℤ 2)
    (u e₀ e₁ r e₂ e₃ : Fin 2 → Fin 0 → Negacyclic ℤ 2)
    (ctA ctB : Ciphertext 2 17) (mA mB : Negacyclic (ZMod 1) 2) (e_sm : Fin 2 → Negacyclic ℤ 2) :
    CloseTo (multiAdditiveReal (Q := 1) 5 1 (0 : Negacyclic (ZMod 17) 0) (fun _ => ct₀)
        ({0} : Finset (Fin 2)))
      (multiAdditiveSim (Q := 1) 5 1 (fun _ => ct₀)
        (fun _ => castPoly (q := 17) (centerLiftPoly m₀)) ({0} : Finset (Fin 2)) (by decide)) 0 ∧
    CloseTo (multiAdditiveReal (Q := 1) 0 1 (0 : Negacyclic (ZMod 17) 2)
        (fun _ => ⟨1, 0⟩) ({0} : Finset (Fin 2)))
      (multiAdditiveSim (Q := 1) 0 1 (fun _ => ⟨1, 0⟩)
        (fun _ => castPoly (q := 17) (centerLiftPoly (0 : Negacyclic (ZMod 0) 2)))
        ({0} : Finset (Fin 2)) (by decide)) 0 ∧
    CloseTo (multiShamirReal (by decide : 1 < 3) (by decide : 3 < CircleSTARK.mersenne31)
        (Q := 0) 5 0 (0 : Negacyclic (ZMod CircleSTARK.mersenne31) 2) Fin.elim0 {1, 2} {0})
      (multiShamirSim (by decide : 1 < 3) (by decide : 3 < CircleSTARK.mersenne31)
        (Q := 0) 5 0 Fin.elim0 Fin.elim0 {1, 2} {0} {0} (by decide)) 0 ∧
    (let pk := collectivePK 1 pkShares
      let h0 := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound1Share 1 0 pk (castPoly (s i))
          (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
      let rlk := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound2Share 1 pk h0 (castPoly (s i))
          (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
      let ct := BGV.bgvLt 1 0 0 rlk ctA ctB
      bgvDecrypt 1 Finset.univ ct (fun i => bgvPartial 1 ct (castPoly (s i)) (e_sm i)) =
        aeval (mB - mA) (ltPoly 1)) := by
  have hd0 := bgvPhase_partialDecrypt_multi_closeTo (d := 0) (t := 5) (q := 17) (n := 2) (Q := 1)
    (B_v := 0) (B_sm := 1) 0 (fun _ => ct₀) (fun _ => m₀) (fun _ h => absurd rfl h)
    ({0} : Finset (Fin 2)) (by decide)
  have ht0 := bgvPhase_partialDecrypt_multi_closeTo (d := 2) (t := 0) (q := 17) (n := 2) (Q := 1)
    (B_v := 0) (B_sm := 1) 0 (fun _ => ⟨1, 0⟩) (fun _ => 0)
    (fun _ _ _ => ⟨0, by simp [Ciphertext.phase], by simp, fun _ => by simp⟩)
    ({0} : Finset (Fin 2)) (by decide)
  have hQ0 := bgvPhase_multiShamir_closeTo (d := 2) (t := 5) (q := CircleSTARK.mersenne31)
    (k := 1) (n := 3) (Q := 0) (B_v := 0) (B_sm := 0) (by decide)
    (by norm_num [CircleSTARK.mersenne31_eq]) 0 Fin.elim0 Fin.elim0
    {1, 2} {0} {0} (by decide) (by decide) (fun h => absurd rfl h)
  have h1 := threshold_rkg_bgvLt_decrypt_eq (t := 1) (q := 17) ⟨0, rfl⟩ 0 0 0 0 0 0 0 0 0 0 0
    1 pkShares s e_pk u e₀ e₁ r e₂ e₃ ctA ctB mA mB e_sm
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
    (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
  refine ⟨hd0.mono (by simp [smudgingError]), ht0.mono (by simp [smudgingError]), ?_, h1⟩
  have hQ0' : CloseTo
      (multiShamirReal (by decide : 1 < 3) (by decide : 3 < CircleSTARK.mersenne31)
        (Q := 0) 5 0 (0 : Negacyclic (ZMod CircleSTARK.mersenne31) 2) Fin.elim0 {1, 2} {0})
      (multiShamirSim (by decide : 1 < 3) (by decide : 3 < CircleSTARK.mersenne31)
        (Q := 0) 5 0 Fin.elim0 Fin.elim0 {1, 2} {0} {0} (by decide)) 0 := by
    have heq : (fun cIdx : Fin 0 =>
        castPoly (q := CircleSTARK.mersenne31)
          (centerLiftPoly (Fin.elim0 cIdx : Negacyclic (ZMod 5) 2))) =
        Fin.elim0 := funext fun i => i.elim0
    rw [heq] at hQ0
    exact hQ0.mono (by simp)
  exact hQ0'

-- W3: Closed full-corruption negative witness (`n = 2, d = 2, t = 5, q = 2 ^ 27, Q = 1`) with
-- distinct input masks and errors: proves input phase validity under `s`, the admitted `C = {0}`
-- `CloseTo` bound `< 1`, and exact `Game.advantage = 1` comparing `multiAdditiveReal` at `s` vs
-- zero secret `0` (`test` reads `v.1`).
private example :
    let q : ℕ := 2 ^ 27
    let s : Negacyclic (ZMod q) 2 := ∑ i : Fin 2, castPoly (witCmpS i)
    let rlk := kskEncrypt 1 s (s ^ 2) (fun _ : Fin 27 => 1) (fun _ => (5 : ℤ) • 1)
    let ctA := BGV.encrypt 5 s 1 1 1
    let ctB := BGV.encrypt 5 s witCmpAltMask witCmpAltErr 2
    let ct := BGV.bgvLt 5 1 27 rlk ctA ctB
    let B_v := BGV.bgvLtNoise 2 5 1 27 1 7 7
    let B_e := (B_v + 5 / 2) / 5
    let B_sm := 2 * 2 * B_e
    let mOut : Negacyclic (ZMod 5) 2 := aeval ((2 : Negacyclic (ZMod 5) 2) - 1) (ltPoly 5)
    let test : MultiAdditiveView 2 q 1 (Finset.univ : Finset (Fin 2)) → Bool :=
      fun v => decide (∑ i : Fin 2, v.1 ⟨i, Finset.mem_univ i⟩ = s)
    (∃ vA, ctA.phase s = castPoly vA ∧ castPoly (q := 5) vA = 1 ∧ ∀ k, |vA.coeffs k| ≤ (7 : ℕ)) ∧
    (∃ vB, ctB.phase s = castPoly vB ∧ castPoly (q := 5) vB = 2 ∧ ∀ k, |vB.coeffs k| ≤ (7 : ℕ)) ∧
    CloseTo (multiAdditiveReal (Q := 1) 5 B_sm s (fun _ => ct) ({0} : Finset (Fin 2)))
      (multiAdditiveSim (Q := 1) 5 B_sm (fun _ => ct)
        (fun _ => castPoly (q := q) (centerLiftPoly mOut)) ({0} : Finset (Fin 2)) (by decide))
      ((1 : ℕ) * smudgingError 2 B_e B_sm) ∧
    ((1 : ℕ) : ℝ≥0) * smudgingError 2 B_e B_sm < 1 ∧
    Game.advantage ((multiAdditiveReal 5 B_sm s (fun _ => ct) Finset.univ).map test)
      ((multiAdditiveReal 5 B_sm 0 (fun _ => ct) Finset.univ).map test) = 1 := by
  intro q s rlk ctA ctB ct B_v B_e B_sm mOut test
  have hphA := witCmp_bgvEnc s 1 1 Negacyclic.abs_one_coeffs_le 1
  have hphB := witCmp_bgvEnc s witCmpAltMask witCmpAltErr witCmpAltErr_bd 2
  have hlt := BGV.bgvLt_phase_and_noise_le ⟨2, rfl⟩ 1 27 1 7 7 s rlk (fun _ => 1) ctA ctB 1 2
    (fun _ => hphA) (fun _ => hphB) (fun _ => by omega) (fun _ => by decide)
    (fun _ => isKSK_kskEncrypt 1 s _ _ _) (fun _ _ k => Negacyclic.abs_one_coeffs_le k)
  have hsim := bgvPhase_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := q) (n := 2) (Q := 1)
    (B_v := B_v) (B_sm := B_sm) s (fun _ => ct) (fun _ => mOut) (fun _ _ _ => hlt)
    ({0} : Finset (Fin 2)) (by decide)
  have hmap (k : Negacyclic (ZMod q) 2) :
      (multiAdditiveReal 5 B_sm k (fun _ => ct) Finset.univ).map test =
        _root_.PMF.pure (decide (k = s)) := by
    rw [multiAdditiveReal, _root_.PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun sh hsh =>
      Probability.PMF.map_eq_pure_iff.mpr fun _ hx => ?_
    obtain ⟨_, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hx
    simp only [test, ProbComp.sum_sampleAdditiveShares k hsh]
  have hsne : (0 : Negacyclic (ZMod q) 2) ≠ s := by
    intro h
    have h0 := congrArg (fun p : Negacyclic (ZMod q) 2 => p.coeffs 0) h
    simp only [s, Fin.sum_univ_two, witCmpS, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_zero, Pi.zero_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom] at h0
    exact absurd h0 (by decide)
  refine ⟨hphA, hphB, hsim, (mul_smudgingError_lt_one_iff 1 2 B_e B_sm).mpr (by omega), ?_⟩
  rw [hmap s, hmap 0, decide_eq_true rfl, decide_eq_false hsne]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
