/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PolyEvalBSGS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Collective-RKG Baby-Step/Giant-Step Polynomial Evaluation for Threshold RLWE FHE

Composes homomorphic Paterson–Stockmeyer baby-step/giant-step (BSGS) polynomial evaluation
(`BGV.bgvPolyEvalBSGS`, `BFV.bfvPolyEvalBSGS`) with 2-round collective relinearization key
generation (`ThresholdFHE.isKSK_rkg`), 1-round additive `n`-of-`n` and `(k_sh + 1)`-of-`n` Shamir
threshold decryption, and unconditional `Q`-query smudging simulation over `Negacyclic (ZMod q) d`:

1. **Additive `n`-of-`n` threshold BSGS decryption (`threshold_bgvPolyEvalBSGS_decrypt_eq`,
   `threshold_bfvPolyEvalBSGS_decrypt_eq`)**: recovers
   `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m` directly at the ring level (no prime
   modulus `t` or CRT primitive root `ζ` required). Key-switching hypotheses are guarded by
   `2 < k ∨ (0 < k ∧ 0 < r) →` and `hph_in` by `1 < k * 2 ^ r →`; `0 < q` is derived from `hdec`.
2. **Shamir `(k_sh + 1)`-of-`n` threshold BSGS decryption (`shamir_bgvPolyEvalBSGS_decrypt_eq`,
   `shamir_bfvPolyEvalBSGS_decrypt_eq`)**: recovers the evaluated polynomial for any qualifying
   committee `S` (`k_sh + 1 ≤ S.card`) with `Nat.Coprime (Nat.factorial n) t` and prime `q`.
3. **End-to-end 2-round collective-RKG corollaries (`threshold_rkg_bgvPolyEvalBSGS_decrypt_eq`,
   `threshold_rkg_bfvPolyEvalBSGS_decrypt_eq`)**: composes `ThresholdFHE.isKSK_rkg` directly with
   BSGS evaluation and 1-round additive decryption so no party ever holds `∑ i, s i`.
4. **`Q`-query smudging simulation (`threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo`,
   `shamir_bgvPolyEvalBSGS_multiShamir_closeTo`,
   `threshold_bfvPolyEvalBSGS_partialDecrypt_multi_closeTo`,
   `shamir_bfvPolyEvalBSGS_multiShamir_closeTo`)**: proves unconditional `ℝ≥0` `CloseTo`
   simulation bounds on `Q` evaluated outputs against proper additive (`C ≠ Finset.univ`) or
   bounded Shamir (`C ⊆ L`, `L.card = k_sh`) coalitions, with key-switching premises guarded by
   `Q ≠ 0 →` and `2 < k ∨ (0 < k ∧ 0 < r) →`. BGV simulation targets are
   `castPoly (centerLiftPoly (f.eval₂ _ m))` with quotient error bound
   `(bgvPolyEvalBSGSNoise ... + t / 2) / t`, valid for all `t : ℕ` (including `t = 0`).

## Scope

* Reuses `BGV.bgvPolyEvalBSGS`, `BGV.bgvPolyEvalBSGS_phase_and_noise_le`, `BFV.bfvPolyEvalBSGS`,
  `BFV.bfvPolyEvalBSGS_phase_and_noise_le`, `ThresholdFHE.isKSK_rkg`,
  `ThresholdFHE.{bgv_decrypt_correct,bfv_decrypt_correct}`,
  `ThresholdFHE.{shamirBgvDecrypt_correct,shamirBfvDecrypt_correct}`,
  `ThresholdFHE.partialDecrypt_multi_closeTo`, and `ThresholdFHE.multiShamir_closeTo` directly.
* Passive (honest-but-curious) model with fixed corrupt coalition `C`. The `CloseTo` theorems
  simulate the combined evaluated-output transcripts using `noncomputable` ideal `PMF`s with no
  PPT witness. Non-scalar multiplication counts and subexpression sharing are not certified in
  `Cslib.Circuits` or in an arithmetic-query model. Distributed key-generation transcripts,
  active/malicious security, adaptive corruption, probabilistic/sub-Gaussian noise bounds, and
  runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvPolyEvalBSGS_decrypt_eq`: additive `n`-of-`n`
  threshold BGV BSGS polynomial-evaluation decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvPolyEvalBSGS_decrypt_eq`: additive `n`-of-`n`
  threshold BFV BSGS polynomial-evaluation decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvPolyEvalBSGS_decrypt_eq`: Shamir `(k_sh + 1)`-of-`n`
  threshold BGV BSGS polynomial-evaluation decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bfvPolyEvalBSGS_decrypt_eq`: Shamir `(k_sh + 1)`-of-`n`
  threshold BFV BSGS polynomial-evaluation decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bgvPolyEvalBSGS_decrypt_eq`: end-to-end 2-round
  collective-RKG additive threshold BGV BSGS decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bfvPolyEvalBSGS_decrypt_eq`: end-to-end 2-round
  collective-RKG additive threshold BFV BSGS decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo`: additive
  `Q`-query smudging simulation on `BGV.bgvPolyEvalBSGS` outputs.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bgvPolyEvalBSGS_multiShamir_closeTo`: Shamir `Q`-query
  smudging simulation on `BGV.bgvPolyEvalBSGS` outputs.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bfvPolyEvalBSGS_partialDecrypt_multi_closeTo`: additive
  `Q`-query smudging simulation on `BFV.bfvPolyEvalBSGS` outputs.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bfvPolyEvalBSGS_multiShamir_closeTo`: Shamir `Q`-query
  smudging simulation on `BFV.bfvPolyEvalBSGS` outputs.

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
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012, LNCS 7417, pp. 868–886, Springer, 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM J. Comput. 2(1), pp. 60–66, 1973.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS Cslib.Probability
open scoped NNReal

/-! ### 1. Shared Private Helpers -/

private theorem abs_sum_int_shares_le {d n B_s : ℕ} {s : Fin n → Negacyclic ℤ d}
    (hs : ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)) (idx : Fin d) :
    |(∑ i : Fin n, s i).coeffs idx| ≤ ((n * B_s : ℕ) : ℤ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ s idx (fun i _ => hs i idx)

private theorem exists_bgv_err_of_phase_le {d t q B_v : ℕ} {ct : Ciphertext d q}
    {s : Negacyclic (ZMod q) d} {m : Negacyclic (ZMod t) d} {v : Negacyclic ℤ d}
    (hph : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ (B_v : ℤ)) :
    ∃ e : Negacyclic ℤ d,
      ct.phase s = castPoly (centerLiftPoly m) + castPoly ((t : ℤ) • e) ∧
      ∀ i : Fin d, |e.coeffs i| ≤ (((B_v + t / 2) / t : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hv_eq : centerLiftPoly m = v := by
      ext i
      have hi := congrArg (fun p : Negacyclic (ZMod 0) d => p.coeffs i) hmod
      rw [coeffs_centerLiftPoly, ← hi, coeffs_mapPoly, Int.coe_castRingHom]
      rfl
    exact ⟨0, by simp only [hv_eq, Nat.cast_zero, zero_smul, map_zero, add_zero, hph],
      fun _ => by simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero, Nat.div_zero,
        Nat.cast_zero, le_rfl]⟩
  have : NeZero t := ⟨ht.ne'⟩
  obtain ⟨e, heq⟩ := exists_quot_of_castPoly_eq t v (centerLiftPoly m)
    (by rw [hmod, castPoly_centerLiftPoly])
  refine ⟨e, by rw [hph, heq, map_add], fun i => ?_⟩
  have hmul : |e.coeffs i| * (t : ℤ) ≤ ((B_v + t / 2 : ℕ) : ℤ) := by
    have hq := quot_coeff_eq heq i
    have h1 : (t : ℤ) * |e.coeffs i| = |v.coeffs i - (centerLiftPoly m).coeffs i| := by
      rw [← hq, abs_mul, Int.abs_natCast]
    have h2 := abs_sub (v.coeffs i) ((centerLiftPoly m).coeffs i)
    have h3 := abs_centerLiftPoly_le m i
    rw [Nat.cast_add]
    linarith [hv i]
  simpa only [← Int.natCast_ediv] using Int.le_ediv_of_mul_le (Int.natCast_pos.mpr ht) hmul

private theorem closeTo_ofReal_sum_eq_nnreal {α : Type*} {μ ν : PMF α} {d Q B_sm : ℕ}
    {B_e : Fin Q → ℕ}
    (h : CloseTo μ ν (∑ k : Fin Q,
      ENNReal.ofReal (((d : ℝ) * (B_e k : ℝ)) / (2 * (B_sm : ℝ) + 1)))) :
    CloseTo μ ν (∑ k : Fin Q, ((((d * B_e k : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  intro event
  refine (h event).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div]
  push_cast
  rfl

/-! ### 2. Additive `n`-of-`n` Threshold BSGS Polynomial Evaluation -/

/-- Additive `n`-of-`n` threshold BGV BSGS polynomial-evaluation decryption correctness at the ring
level (no `t.Prime` or primitive root `ζ` required): key-switching hypotheses are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, `hph_in` by `1 < k * 2 ^ r →`, and `0 < q` is derived from `hdec`. -/
theorem threshold_bgvPolyEvalBSGS_decrypt_eq {d t q n : ℕ}
    (b ℓ B_ksk B_in B_sm k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) →
      IsKSK b (∑ i, s i) ((∑ i, s i) ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_int j).coeffs idx| ≤ (B_ksk : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      ct.phase (∑ i, s i) = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ B_ksk B_in k r f.coeff + n * t * B_sm) < q) :
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct
    bgvDecrypt t Finset.univ ctOut (fun i => bgvPartial t ctOut (s i) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro ctOut
  obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_in k r f.coeff
    (fun _ => by omega) hq_decomp (∑ i, s i) rlk e_int hrlk he ct m hph_in
  exact bgv_decrypt_correct (∑ i, s i) s rfl ctOut v _ e_sm hph
    (hmod.trans (sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp)) hv hsm hdec

/-- Additive `n`-of-`n` threshold BFV BSGS polynomial-evaluation decryption correctness: secret
shares `s : Fin n → Negacyclic ℤ d` satisfy `‖s i‖_∞ ≤ B_s` (total bound `n * B_s`).
Key-switching and secret-bound hypotheses are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →`, `hph_in` by
`1 < k * 2 ^ r →`, and `0 < q` is derived from `hdec`. -/
theorem threshold_bfvPolyEvalBSGS_decrypt_eq {d t q n : ℕ} [NeZero t]
    (b ℓ B_ksk B_s B_in B_sm k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic ℤ d)
    (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) →
      IsKSK b (castPoly (∑ i, s i)) ((castPoly (∑ i, s i)) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_rlk j).coeffs idx| ≤ (B_ksk : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly (∑ i, s i)) ct (BFV.plainLift m) v_in ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ B_ksk (n * B_s) B_in k r f.coeff +
      n * B_sm) + (q % t) * (t - 1)) < q) :
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct
    bfvDecrypt t Finset.univ ctOut (fun i => bfvPartial ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro ctOut
  obtain ⟨v, hph, hv⟩ := BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk (n * B_s) B_in k r
    f.coeff (fun _ => by omega) hq_decomp (∑ i, s i) (fun h => abs_sum_int_shares_le (hs h))
    rlk e_rlk hrlk he ct m hph_in
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp]
  exact bfv_decrypt_correct (castPoly (∑ i, s i)) (fun i => castPoly (s i)) (map_sum _ _ _).symm
    ctOut _ v e_sm hph hv hsm hdec

/-! ### 3. Shamir `(k_sh + 1)`-of-`n` Threshold BSGS Polynomial Evaluation -/

/-- `(k_sh + 1)`-of-`n` Shamir threshold BGV BSGS polynomial-evaluation decryption correctness for
any qualifying committee `S` (`k_sh + 1 ≤ S.card`). Key-switching hypotheses are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →` and `hph_in` by `1 < k * 2 ^ r →`. -/
theorem shamir_bgvPolyEvalBSGS_decrypt_eq {d t q k_sh n : ℕ} [Fact q.Prime]
    (hkn : k_sh < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (b ℓ B_ksk B_in B_sm k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d)
    (rnd : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k_sh + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_int j).coeffs idx| ≤ (B_ksk : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i ∈ S, ∀ idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (Nat.factorial n ^ 2 * BGV.bgvPolyEvalBSGSNoise d t b ℓ B_ksk B_in k r f.coeff +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct
    let shares := shamirShare hkn hnq rnd s
    shamirBgvDecrypt t hcop S ctOut (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro ctOut shares
  obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_in k r f.coeff
    (fun _ => (Fact.out : q.Prime).pos) hq_decomp s rlk e_int hrlk he ct m hph_in
  exact shamirBgvDecrypt_correct hkn hnq hcop rnd s S hS ctOut v _ e_sm hph
    (hmod.trans (sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp)) hv hsm hdec

/-- `(k_sh + 1)`-of-`n` Shamir threshold BFV BSGS polynomial-evaluation decryption correctness for
any qualifying committee `S` (`k_sh + 1 ≤ S.card`). Key-switching and secret-bound hypotheses are
guarded by `2 < k ∨ (0 < k ∧ 0 < r) →` and `hph_in` by `1 < k * 2 ^ r →`. -/
theorem shamir_bfvPolyEvalBSGS_decrypt_eq {d t q k_sh n : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k_sh < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (b ℓ B_ksk B_s B_in B_sm k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ idx, |s.coeffs idx| ≤ (B_s : ℤ))
    (rnd : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k_sh + 1 ≤ S.card)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_rlk j).coeffs idx| ≤ (B_ksk : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift m) v_in ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i ∈ S, ∀ idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 *
          BFV.bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r f.coeff +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct
    let shares := shamirShare hkn hnq rnd (castPoly s)
    shamirBfvDecrypt t hcop S ctOut (fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro ctOut shares
  obtain ⟨v, hph, hv⟩ := BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_s B_in k r f.coeff
    (fun _ => (Fact.out : q.Prime).pos) hq_decomp s hs rlk e_rlk hrlk he ct m hph_in
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp]
  exact shamirBfvDecrypt_correct hkn hnq hcop rnd (castPoly s) S hS ctOut _ v e_sm hph hv hsm hdec

/-! ### 4. End-to-End 2-Round Collective-RKG BSGS Corollaries -/

/-- End-to-end 2-round collective-RKG + additive `n`-of-`n` threshold BGV BSGS evaluation: no
party ever holds `∑ i, s i` from relinearization key generation through polynomial evaluation and
1-round threshold decryption. All `rkg` hypotheses are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem threshold_rkg_bgvPolyEvalBSGS_decrypt_eq
    {d t q n b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm k r : ℕ}
    (f : Polynomial ℤ) (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (pk : Ciphertext d q) (a : Negacyclic (ZMod q) d)
    (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : 2 < k ∨ (0 < k ∧ 0 < r) →
      pk = PublicKey.keyGenDet t (castPoly (∑ i, s i)) a (castPoly e_pk))
    (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ idx, |e_pk.coeffs idx| ≤ (B_pk : ℤ))
    (hu : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(u i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₀ i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₁ i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hrr : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(rr i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₂ i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₃ i j).coeffs idx| ≤ (B_e2 : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      ct.phase (castPoly (∑ i, s i)) = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (BGV.bgvPolyEvalBSGSNoise d t b ℓ
        (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) B_in k r f.coeff + n * t * B_sm) < q) :
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (castPoly (s i))
        (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct
    bgvDecrypt t Finset.univ ctOut (fun i => bgvPartial t ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro h0 rlk ctOut
  by_cases hg : 2 < k ∨ (0 < k ∧ 0 < r)
  · obtain ⟨err, hrlk, herr⟩ := isKSK_rkg t b pk a s e_pk u e₀ e₁ rr e₂ e₃ (hpk hg) (hs hg)
      (hepk hg) (hu hg) (he₀ hg) (he₁ hg) (hrr hg) (he₂ hg) (he₃ hg)
    exact threshold_bgvPolyEvalBSGS_decrypt_eq b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2)
      B_in B_sm k r f hsupp hq_decomp (fun i => castPoly (s i)) rlk err
      (fun _ => by simpa only [map_sum] using hrlk) (fun _ => herr) ct m
      e_sm (fun h => by simpa only [map_sum] using hph_in h) hsm hdec
  · exact threshold_bgvPolyEvalBSGS_decrypt_eq b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2)
      B_in B_sm k r f hsupp hq_decomp (fun i => castPoly (s i)) rlk (fun _ => 0)
      (fun h => absurd h hg) (fun h => absurd h hg) ct m e_sm
      (fun h => by simpa only [map_sum] using hph_in h) hsm hdec

/-- End-to-end 2-round collective-RKG + additive `n`-of-`n` threshold BFV BSGS evaluation: no
party ever holds `∑ i, s i` from relinearization key generation through polynomial evaluation and
1-round threshold decryption. All `rkg` hypotheses are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem threshold_rkg_bfvPolyEvalBSGS_decrypt_eq
    {d t q n b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm k r : ℕ} [NeZero t]
    (f : Polynomial ℤ) (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (pk : Ciphertext d q) (a : Negacyclic (ZMod q) d)
    (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : 2 < k ∨ (0 < k ∧ 0 < r) →
      pk = PublicKey.keyGenDet 1 (castPoly (∑ i, s i)) a (castPoly e_pk))
    (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ idx, |e_pk.coeffs idx| ≤ (B_pk : ℤ))
    (hu : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(u i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₀ i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₁ i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hrr : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(rr i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₂ i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃ : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i j idx, |(e₃ i j).coeffs idx| ≤ (B_e2 : ℤ))
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly (∑ i, s i)) ct (BFV.plainLift m) v_in ∧
      ∀ idx : Fin d, |v_in.coeffs idx| ≤ (B_in : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (BFV.bfvPolyEvalBSGSNoise d t q b ℓ
        (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) (n * B_s) B_in k r f.coeff + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (castPoly (s i))
        (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct
    bfvDecrypt t Finset.univ ctOut (fun i => bfvPartial ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro h0 rlk ctOut
  by_cases hg : 2 < k ∨ (0 < k ∧ 0 < r)
  · obtain ⟨err, hrlk, herr⟩ := isKSK_rkg 1 b pk a s e_pk u e₀ e₁ rr e₂ e₃ (hpk hg) (hs hg)
      (hepk hg) (hu hg) (he₀ hg) (he₁ hg) (hrr hg) (he₂ hg) (he₃ hg)
    exact threshold_bfvPolyEvalBSGS_decrypt_eq b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2)
      B_s B_in B_sm k r f hsupp hq_decomp s hs rlk err
      (fun _ => by simpa only [Nat.cast_one, one_smul] using hrlk) (fun _ => herr)
      ct m e_sm hph_in hsm hdec
  · exact threshold_bfvPolyEvalBSGS_decrypt_eq b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2)
      B_s B_in B_sm k r f hsupp hq_decomp s hs rlk (fun _ => 0)
      (fun h => absurd h hg) (fun h => absurd h hg) ct m e_sm hph_in hsm hdec

/-! ### 5. `Q`-Query Smudging Simulation on BSGS Evaluated Outputs -/

private theorem bgvPolyEvalBSGS_phase_split {d t q Q b ℓ B_ksk k r : ℕ}
    (hq_pos : 0 < q) (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_int j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      (cts idx).phase s = castPoly v_in ∧ castPoly (q := t) v_in = ms idx ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (idx : Fin Q) :
    ∃ e : Negacyclic ℤ d,
      (BGV.bgvPolyEvalBSGS b ℓ rlk k r (fs idx).coeff (cts idx)).phase s =
        castPoly (q := q) (centerLiftPoly
          ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx))) +
        castPoly ((t : ℤ) • e) ∧
      ∀ j : Fin d, |e.coeffs j| ≤
        (((BGV.bgvPolyEvalBSGSNoise d t b ℓ B_ksk (B_in idx) k r (fs idx).coeff + t / 2) / t : ℕ) :
          ℤ) := by
  have hQ : Q ≠ 0 := Nat.ne_of_gt ((Nat.zero_le idx.val).trans_lt idx.isLt)
  obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk (B_in idx) k r
    (fs idx).coeff (fun _ => hq_pos) (hq_decomp hQ) s rlk e_int (hrlk hQ) (he hQ)
    (cts idx) (ms idx) (hph_in idx)
  exact exists_bgv_err_of_phase_le hph
    (hmod.trans (sum_range_zsmul_eq_eval₂ (S := ZMod t) (fs idx) (ms idx) (hsupp idx))) hv

private theorem bfvPolyEvalBSGS_phase_split {d t q Q b ℓ B_ksk B_s k r : ℕ}
    (hq_pos : 0 < q) (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d)
    (hs : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j : Fin d, |s.coeffs j| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_rlk j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) (cts idx) (BFV.plainLift (ms idx)) v_in ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (idx : Fin Q) :
    ∃ e : Negacyclic ℤ d,
      (BFV.bfvPolyEvalBSGS t b ℓ rlk k r (fs idx).coeff (cts idx)).phase (castPoly s) =
        castPoly (q := q) ((BFV.delta q t : ℤ) •
          BFV.plainLift ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx))) +
        castPoly ((1 : ℤ) • e) ∧
      ∀ j : Fin d, |e.coeffs j| ≤
        (BFV.bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s (B_in idx) k r (fs idx).coeff : ℤ) := by
  have hQ : Q ≠ 0 := Nat.ne_of_gt ((Nat.zero_le idx.val).trans_lt idx.isLt)
  obtain ⟨v, hph, hv⟩ := BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_s (B_in idx) k r
    (fs idx).coeff (fun _ => hq_pos) (hq_decomp hQ) s (hs hQ) rlk e_rlk (hrlk hQ)
    (he hQ) (cts idx) (ms idx) (hph_in idx)
  rw [sum_range_zsmul_eq_eval₂ (S := ZMod t) (fs idx) (ms idx) (hsupp idx)] at hph
  exact ⟨v, by simpa only [BFV.PhaseRel, map_add, one_smul] using hph, hv⟩

/-- Additive `n`-of-`n` `Q`-query unconditional smudging simulation on `BGV.bgvPolyEvalBSGS`
outputs against any proper corrupt coalition `C ≠ Finset.univ` (all `t : ℕ`, including `t = 0`),
with simulator targets `castPoly (centerLiftPoly ((fs idx).eval₂ _ (ms idx)))`. Key-switching
premises are guarded by `Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo
    {d t q n Q b ℓ B_ksk B_sm k r : ℕ} [NeZero q]
    (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_int j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      (cts idx).phase s = castPoly v_in ∧ castPoly (q := t) v_in = ms idx ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let ctsOut := fun idx => BGV.bgvPolyEvalBSGS b ℓ rlk k r (fs idx).coeff (cts idx)
    let targets := fun idx =>
      castPoly (q := q) (centerLiftPoly
        ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx)))
    let B_e := fun idx =>
      (BGV.bgvPolyEvalBSGSNoise d t b ℓ B_ksk (B_in idx) k r (fs idx).coeff + t / 2) / t
    CloseTo (multiAdditiveReal (t : ℤ) B_sm s ctsOut C)
      (multiAdditiveSim (t : ℤ) B_sm ctsOut targets C hC)
      (∑ idx : Fin Q, ((((d * B_e idx : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  intro ctsOut targets B_e
  choose errs he_ph he_bd using bgvPolyEvalBSGS_phase_split (NeZero.pos q) hq_decomp s rlk e_int
    hrlk he fs hsupp cts ms B_in hph_in
  exact closeTo_ofReal_sum_eq_nnreal
    (partialDecrypt_multi_closeTo (B_sm := B_sm) (t : ℤ) s ctsOut targets errs B_e he_ph he_bd C hC)

/-- `(k_sh + 1)`-of-`n` Shamir `Q`-query unconditional smudging simulation on `BGV.bgvPolyEvalBSGS`
outputs against any unauthorized coalition `C ⊆ L` (`L.card = k_sh`) and participating committee `S`
(all `t : ℕ`, including `t = 0`), with simulator targets
`castPoly (centerLiftPoly ((fs idx).eval₂ _ (ms idx)))`. Key-switching premises are guarded by
`Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem shamir_bgvPolyEvalBSGS_multiShamir_closeTo
    {d t q k_sh n Q b ℓ B_ksk B_sm k r : ℕ} [Fact q.Prime]
    (hkn : k_sh < n) (hnq : n < q)
    (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_int j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      (cts idx).phase s = castPoly v_in ∧ castPoly (q := t) v_in = ms idx ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k_sh) :
    let ctsOut := fun idx => BGV.bgvPolyEvalBSGS b ℓ rlk k r (fs idx).coeff (cts idx)
    let targets := fun idx =>
      castPoly (q := q) (centerLiftPoly
        ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx)))
    let B_e := fun idx =>
      (BGV.bgvPolyEvalBSGSNoise d t b ℓ B_ksk (B_in idx) k r (fs idx).coeff + t / 2) / t
    CloseTo (multiShamirReal hkn hnq (t : ℤ) B_sm s ctsOut S C)
      (multiShamirSim hkn hnq (t : ℤ) B_sm ctsOut targets S C L hCL)
      (∑ idx : Fin Q,
        ((((S \ C).card * d * Nat.factorial n ^ 2 * B_e idx : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) := by
  intro ctsOut targets B_e
  choose errs he_ph he_bd using bgvPolyEvalBSGS_phase_split (Fact.out : q.Prime).pos hq_decomp s
    rlk e_int hrlk he fs hsupp cts ms B_in hph_in
  exact multiShamir_closeTo hkn hnq (t : ℤ) B_sm s ctsOut targets errs B_e S C L hCL hL he_ph he_bd

/-- Additive `n`-of-`n` `Q`-query unconditional smudging simulation on `BFV.bfvPolyEvalBSGS`
outputs against any proper corrupt coalition `C ≠ Finset.univ` (all `t : ℕ`, including `t = 0`).
Key-switching and secret-bound premises are guarded by `Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem threshold_bfvPolyEvalBSGS_partialDecrypt_multi_closeTo
    {d t q n Q b ℓ B_ksk B_s B_sm k r : ℕ} [NeZero q]
    (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d)
    (hs : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j : Fin d, |s.coeffs j| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_rlk j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) (cts idx) (BFV.plainLift (ms idx)) v_in ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let ctsOut := fun idx => BFV.bfvPolyEvalBSGS t b ℓ rlk k r (fs idx).coeff (cts idx)
    let targets := fun idx =>
      castPoly (q := q) ((BFV.delta q t : ℤ) •
        BFV.plainLift ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx)))
    let B_e := fun idx => BFV.bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s (B_in idx) k r (fs idx).coeff
    CloseTo (multiAdditiveReal 1 B_sm (castPoly s) ctsOut C)
      (multiAdditiveSim 1 B_sm ctsOut targets C hC)
      (∑ idx : Fin Q, ((((d * B_e idx : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  intro ctsOut targets B_e
  choose errs he_ph he_bd using bfvPolyEvalBSGS_phase_split (NeZero.pos q) hq_decomp s hs rlk
    e_rlk hrlk he fs hsupp cts ms B_in hph_in
  exact closeTo_ofReal_sum_eq_nnreal
    (partialDecrypt_multi_closeTo (B_sm := B_sm) 1 (castPoly s) ctsOut targets errs B_e
      he_ph he_bd C hC)

/-- `(k_sh + 1)`-of-`n` Shamir `Q`-query unconditional smudging simulation on `BFV.bfvPolyEvalBSGS`
outputs against any unauthorized coalition `C ⊆ L` (`L.card = k_sh`) and participating committee `S`
(all `t : ℕ`, including `t = 0`). Key-switching and secret-bound premises are guarded by
`Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) →`. -/
theorem shamir_bfvPolyEvalBSGS_multiShamir_closeTo
    {d t q k_sh n Q b ℓ B_ksk B_s B_sm k r : ℕ} [Fact q.Prime]
    (hkn : k_sh < n) (hnq : n < q)
    (hq_decomp : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d)
    (hs : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j : Fin d, |s.coeffs j| ≤ (B_s : ℤ))
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : Q ≠ 0 → 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(e_rlk j).coeffs idx| ≤ (B_ksk : ℤ))
    (fs : Fin Q → Polynomial ℤ) (hsupp : ∀ idx i, k * 2 ^ r ≤ i → (fs idx).coeff i = 0)
    (cts : Fin Q → Ciphertext d q) (ms : Fin Q → Negacyclic (ZMod t) d) (B_in : Fin Q → ℕ)
    (hph_in : ∀ idx : Fin Q, 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) (cts idx) (BFV.plainLift (ms idx)) v_in ∧
      ∀ j : Fin d, |v_in.coeffs j| ≤ (B_in idx : ℤ))
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k_sh) :
    let ctsOut := fun idx => BFV.bfvPolyEvalBSGS t b ℓ rlk k r (fs idx).coeff (cts idx)
    let targets := fun idx =>
      castPoly (q := q) ((BFV.delta q t : ℤ) •
        BFV.plainLift ((fs idx).eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (ms idx)))
    let B_e := fun idx => BFV.bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s (B_in idx) k r (fs idx).coeff
    CloseTo (multiShamirReal hkn hnq 1 B_sm (castPoly s) ctsOut S C)
      (multiShamirSim hkn hnq 1 B_sm ctsOut targets S C L hCL)
      (∑ idx : Fin Q,
        ((((S \ C).card * d * Nat.factorial n ^ 2 * B_e idx : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) := by
  intro ctsOut targets B_e
  choose errs he_ph he_bd using bfvPolyEvalBSGS_phase_split (Fact.out : q.Prime).pos hq_decomp s hs
    rlk e_rlk hrlk he fs hsupp cts ms B_in hph_in
  exact multiShamir_closeTo hkn hnq 1 B_sm (castPoly s) ctsOut targets errs B_e S C L hCL hL
    he_ph he_bd

/-! ### 6. Independent Concrete Witnesses -/

private def witEvalCoeffs : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | _ => 0

private noncomputable def witEvalPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 4, Polynomial.monomial i (witEvalCoeffs i)

private theorem coeff_witEvalPoly : witEvalPoly.coeff = witEvalCoeffs := by
  funext i
  simp only [witEvalPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  match i with
  | 0 | 1 | 2 | 3 => simp [witEvalCoeffs]
  | n + 4 => simp [witEvalCoeffs, show ¬ n + 4 < 4 by omega]

private theorem witEvalPoly_supp {k r : ℕ} (h : 4 ≤ k * 2 ^ r) (i : ℕ) (hi : k * 2 ^ r ≤ i) :
    witEvalPoly.coeff i = 0 := by
  rw [congrFun coeff_witEvalPoly i]
  match i with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

private theorem witEvalPoly_eval_one_two :
    witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (Negacyclic.ofCoeffs ![1, 2]) =
      Negacyclic.ofCoeffs ![1, 3] := by
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod 5) witEvalPoly _ (witEvalPoly_supp (k := 2) (r := 1)
    (by decide))]
  ext i
  simp only [congrFun coeff_witEvalPoly, witEvalCoeffs, pow_zero, pow_succ]
  fin_cases i <;> decide

private theorem wit_prime_q_bsgs : Nat.Prime 206158430209 := by
  refine Cslib.Pratt.prime_of_certifies (cert :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨206158430209, 22, 3 :: List.replicate 36 2⟩]) ?_
  decide +kernel

private theorem wit_bfv_mulN_le {q b ℓ B_ksk B_s B₁ B₂ M₁ M₂ K : ℕ}
    (hq : 0 < q) (h1 : B₁ ≤ M₁) (h2 : B₂ ≤ M₂) (hm : 10 * M₁ * M₂ ≤ q)
    (hK : 2 * (5 * ((2 * B_s + 3) / 2) + 4) * (M₁ + M₂) + 1 +
      16 * (q % 5) * (1 + (2 * B_s + 3) / 2) + (1 + 2 * B_s + 4 * B_s ^ 2) +
      ℓ * 2 * (2 ^ b - 1) * B_ksk ≤ K) :
    BFV.mulNoise 2 5 q b ℓ B_ksk B_s B₁ B₂ ≤ K := by
  have hqR : (0 : ℚ) < q := by exact_mod_cast hq
  have hm' : 5 * (2 * B₁ * B₂) ≤ q := by nlinarith
  have hterm : (5 : ℚ) / (q : ℚ) * ((2 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hqR]
    exact_mod_cast hm'
  have htnb : BFV.tensorNoiseBound 2 5 q B_s B₁ B₂ ≤
      ((2 * (5 * ((2 * B_s + 3) / 2) + 4) * (B₁ + B₂) + 1 +
        16 * (q % 5) * (1 + (2 * B_s + 3) / 2) + (1 + 2 * B_s + 4 * B_s ^ 2) : ℕ) : ℚ) := by
    have hcoeff : ((5 - 1 : ℕ) : ℚ) = 4 := by norm_num
    have hrnd : (0 : ℚ) ≤ 1 + 2 * (B_s : ℚ) + 4 * (B_s : ℚ) ^ 2 := by positivity
    simp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound, hcoeff]
    cast_linarith [hterm, hrnd]
  have hfl := Nat.floor_le_of_le htnb
  have hmul : 2 * (5 * ((2 * B_s + 3) / 2) + 4) * (B₁ + B₂) ≤
      2 * (5 * ((2 * B_s + 3) / 2) + 4) * (M₁ + M₂) := Nat.mul_le_mul_left _ (by omega)
  dsimp only [BFV.mulNoise]
  omega

private theorem wit_abs_ofCoeffs_le {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (idx : Fin 2) :
    |(Negacyclic.ofCoeffs ![a, b] : Negacyclic ℤ 2).coeffs idx| ≤ (1 : ℤ) := by
  fin_cases idx
  · exact ha
  · exact hb

private theorem wit_bgv_phase_in {q : ℕ} (s a : Negacyclic (ZMod q) 2)
    (m : Negacyclic (ZMod 5) 2) (hm : ∀ idx : Fin 2, |(centerLiftPoly m).coeffs idx| ≤ 2) :
    ∃ v_in : Negacyclic ℤ 2,
      (Ciphertext.mk a (a * s + castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2)))).phase
        s = castPoly v_in ∧ castPoly (q := 5) v_in = m ∧
      ∀ idx : Fin 2, |v_in.coeffs idx| ≤ (7 : ℤ) := by
  refine ⟨centerLiftPoly m + (5 : ℤ) • 1, add_sub_cancel_left _ _,
    by rw [map_add, castPoly_centerLiftPoly,
      show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, castPoly_smul_self, add_zero], fun idx => ?_⟩
  calc |(centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2)).coeffs idx|
      = |(centerLiftPoly m).coeffs idx + 5 * (1 : Negacyclic ℤ 2).coeffs idx| := rfl
    _ ≤ |(centerLiftPoly m).coeffs idx| + |5 * (1 : Negacyclic ℤ 2).coeffs idx| := abs_add_le _ _
    _ = |(centerLiftPoly m).coeffs idx| + 5 * |(1 : Negacyclic ℤ 2).coeffs idx| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 5)]
    _ ≤ 2 + 5 * 1 := by linarith [hm idx, Negacyclic.abs_one_coeffs_le idx]
    _ = 7 := by norm_num

private theorem wit_w1a_bgv_nv :
    BGV.bgvPolyEvalBSGSNoise 2 5 4 14 70 7 2 2 witEvalPoly.coeff = 12723082323799577 := by
  rw [coeff_witEvalPoly]
  decide

private theorem wit_bfv_bsgs_le {q b ℓ B_ksk B_s rem m₁ m₂ m₃ m₄ m₅ K : ℕ}
    (hq : 0 < q) (hrem : q % 5 = rem)
    (hlim :
      let c := 2 * (5 * ((2 * B_s + 3) / 2) + 4)
      let k := 1 + 16 * rem * (1 + (2 * B_s + 3) / 2) + (1 + 2 * B_s + 4 * B_s ^ 2) +
        ℓ * 2 * (2 ^ b - 1) * B_ksk
      10 ≤ q ∧ c * (1 + 1) + k ≤ m₁ ∧
      10 * m₁ * m₁ ≤ q ∧ c * (m₁ + m₁) + k ≤ m₂ ∧
      10 * m₁ * (1 + 4 * rem) ≤ q ∧ c * (m₁ + (1 + 4 * rem)) + k ≤ m₃ ∧
      c * (m₁ + 0) + k ≤ m₄ ∧
      10 * m₂ * (m₄ + rem) ≤ q ∧ c * (m₂ + (m₄ + rem)) + k ≤ m₅ ∧
      (1 + 5 * rem + m₃ + rem) + m₅ + rem ≤ K) :
    BFV.bfvPolyEvalBSGSNoise 2 5 q b ℓ B_ksk B_s 1 2 2 witEvalPoly.coeff ≤ K := by
  rcases hlim with ⟨hm1, hK1, hm2, hK2, hm3, hK3, hK4, hm5, hK5, hfin⟩
  rw [coeff_witEvalPoly]
  let mn := BFV.mulNoise 2 5 q b ℓ B_ksk B_s
  have hstep {B₁ B₂ M₁ M₂ K' : ℕ} (h1 : B₁ ≤ M₁) (h2 : B₂ ≤ M₂) (hm : 10 * M₁ * M₂ ≤ q)
      (hK : 2 * (5 * ((2 * B_s + 3) / 2) + 4) * (M₁ + M₂) +
        (1 + 16 * rem * (1 + (2 * B_s + 3) / 2) + (1 + 2 * B_s + 4 * B_s ^ 2) +
          ℓ * 2 * (2 ^ b - 1) * B_ksk) ≤ K') : mn B₁ B₂ ≤ K' := by
    apply wit_bfv_mulN_le hq h1 h2 hm
    rw [hrem]
    simpa only [Nat.add_assoc] using hK
  have hb2 : mn 1 1 ≤ m₁ := hstep le_rfl le_rfl (by omega) hK1
  have hg1 : mn (mn 1 1) (mn 1 1) ≤ m₂ := hstep hb2 hb2 hm2 hK2
  have hc1 : mn (mn 1 1) (1 + 4 * rem) ≤ m₃ := hstep hb2 le_rfl hm3 hK3
  have hz1 : mn (mn 1 1) 0 ≤ m₄ := hstep hb2 le_rfl (by simp) hK4
  have hhi : mn (mn (mn 1 1) (mn 1 1)) (0 + mn (mn 1 1) 0 + rem) ≤ m₅ :=
    hstep hg1 (by omega : _ ≤ m₄ + rem) hm5 hK5
  have hval : ∀ (f : ℕ → ℕ → ℕ),
      polyEvalBSGSWith (fun a b => a + b + rem) f (fun c a => c.natAbs * (a + rem))
        0 0 2 2 witEvalCoeffs 1 =
      (0 + 2 * (0 + rem) + rem + 1 * (1 + rem) + rem +
        f (f 1 1) (0 + 1 * (0 + rem) + rem + 1 * (1 + rem) + rem) + rem) +
      f (f (f 1 1) (f 1 1)) (0 + f (f 1 1) 0 + rem) + rem := fun _ => rfl
  rw [BFV.bfvPolyEvalBSGSNoise, hrem, hval mn,
    show 0 + 1 * (0 + rem) + rem + 1 * (1 + rem) + rem = 1 + 4 * rem by omega]
  omega

private theorem wit_w1a_bfv_le :
    BFV.bfvPolyEvalBSGSNoise 2 5 (2 ^ 56) 4 14 70 2 1 2 2 witEvalPoly.coeff ≤ 200000000 :=
  wit_bfv_bsgs_le (rem := 1) (m₁ := 30000) (m₂ := 3000000) (m₃ := 1500000) (m₄ := 1200000)
    (m₅ := 180000000) (by norm_num) (by decide) (by norm_num)

private theorem wit_w1b_bgv_nv :
    BGV.bgvPolyEvalBSGSNoise 2 5 1 38 1 7 2 2 witEvalPoly.coeff = 347592897 := by
  rw [coeff_witEvalPoly]
  decide

private theorem wit_w1b_bfv_le :
    BFV.bfvPolyEvalBSGSNoise 2 5 206158430209 1 38 1 3 1 2 2 witEvalPoly.coeff ≤ 10000000 :=
  wit_bfv_bsgs_le (rem := 4) (m₁ := 600) (m₂ := 70000) (m₃ := 36000) (m₄ := 35000)
    (m₅ := 6000000) (by norm_num) (by decide) (by norm_num)

private theorem wit_w1a_s_bd (i : Fin 2) (idx : Fin 2) :
    |((![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]] :
      Fin 2 → Negacyclic ℤ 2) i).coeffs idx| ≤ (1 : ℤ) := by
  fin_cases i
  · exact wit_abs_ofCoeffs_le (by norm_num) (by norm_num) idx
  · exact wit_abs_ofCoeffs_le (by norm_num) (by norm_num) idx

private theorem wit_rkg_eq_70 : rkgNoiseBound 2 2 1 1 1 1 1 1 = 70 := by
  norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]

-- W1a: Additive `n = 2` (`s 0 ≠ s 1`, `d = 2, t = 5, q = 2 ^ 56, b = 4, ℓ = 14, k = 2, r = 2`),
-- real 2-round collective `RKG` (`rkgNoiseBound = 70`), jointly instantiating end-to-end BGV and
-- BFV decryption to `![1, 3] mod 5`.
private example :
    let q := 2 ^ 56
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let pkBgv := PublicKey.keyGenDet 5 (castPoly (∑ i, s i)) a (castPoly (1 : Negacyclic ℤ 2))
    let pkBfv := PublicKey.keyGenDet 1 (castPoly (∑ i, s i)) a (castPoly (1 : Negacyclic ℤ 2))
    let h0Bgv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 5 4 pkBgv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlkBgv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 5 pkBgv h0Bgv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let h0Bfv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 1 4 pkBfv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlkBfv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 1 pkBfv h0Bfv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ctBgv : Ciphertext 2 q := ⟨a, a * castPoly (∑ i, s i) +
      castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2))⟩
    let ctBfv : Ciphertext 2 q := ⟨a, a * castPoly (∑ i, s i) +
      castPoly ((BFV.delta q 5 : ℤ) • BFV.plainLift m + 1)⟩
    let outBgv := BGV.bgvPolyEvalBSGS 4 14 rlkBgv 2 2 witEvalPoly.coeff ctBgv
    let outBfv := BFV.bfvPolyEvalBSGS 5 4 14 rlkBfv 2 2 witEvalPoly.coeff ctBfv
    s 0 ≠ s 1 ∧
      bgvDecrypt 5 Finset.univ outBgv (fun i => bgvPartial 5 outBgv (castPoly (s i)) 1) =
        Negacyclic.ofCoeffs ![1, 3] ∧
      bfvDecrypt 5 Finset.univ outBfv (fun i => bfvPartial outBfv (castPoly (s i)) 1) =
        Negacyclic.ofCoeffs ![1, 3] := by
  intro q s a pkBgv pkBfv h0Bgv rlkBgv h0Bfv rlkBfv m ctBgv ctBfv outBgv outBfv
  refine ⟨fun h => by
    have := congrArg (fun p => p.coeffs 0) h
    norm_num [s] at this, ?_, ?_⟩
  · have hok := threshold_rkg_bgvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 2 ^ 56)
      (n := 2) (b := 4) (ℓ := 14) (B_s := 1) (B_pk := 1) (B_u := 1) (B_e1 := 1)
      (B_r := 1) (B_e2 := 1) (B_in := 7) (B_sm := 1) (k := 2) (r := 2)
      witEvalPoly (witEvalPoly_supp (by decide)) (fun _ => by norm_num) pkBgv a s 1
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => rfl) (fun _ => wit_w1a_s_bd) (fun _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ctBgv m (fun _ => 1)
      (fun _ => by
        dsimp only [ctBgv]
        rw [map_sum]
        exact wit_bgv_phase_in (∑ x, castPoly (s x)) a m (fun idx => by fin_cases idx <;> decide))
      (fun _ => Negacyclic.abs_one_coeffs_le)
      (by
        rw [wit_rkg_eq_70, wit_w1a_bgv_nv]
        norm_num)
    exact hok.trans witEvalPoly_eval_one_two
  · have hok := threshold_rkg_bfvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 2 ^ 56)
      (n := 2) (b := 4) (ℓ := 14) (B_s := 1) (B_pk := 1) (B_u := 1) (B_e1 := 1)
      (B_r := 1) (B_e2 := 1) (B_in := 1) (B_sm := 1) (k := 2) (r := 2)
      witEvalPoly (witEvalPoly_supp (by decide)) (fun _ => by norm_num) pkBfv a s 1
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => rfl) (fun _ => wit_w1a_s_bd) (fun _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ctBfv m (fun _ => 1)
      (fun _ => ⟨1, add_sub_cancel_left _ _, Negacyclic.abs_one_coeffs_le⟩)
      (fun _ => Negacyclic.abs_one_coeffs_le)
      (by
        rw [wit_rkg_eq_70, show (2 : ℕ) * 1 = 2 by norm_num, show (2 ^ 56) % 5 = 1 by decide]
        exact lt_of_le_of_lt
          (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
            (Nat.mul_le_mul_left 5 (Nat.add_le_add_right wit_w1a_bfv_le 2)) 4))
          (by norm_num))
    exact hok.trans witEvalPoly_eval_one_two

-- W1b: Shamir `2`-of-`3` (`k_sh = 1, n = 3`, prime `q = 206158430209 = 3 * 2 ^ 36 + 1`, `d = 2`,
-- `t = 5, b = 1, ℓ = 38, k = 2, r = 2`, committee `S = {1, 2}`), jointly instantiating Shamir BGV
-- and BFV BSGS decryption to `![1, 3] mod 5`.
private example :
    ∃ hq : Fact (Nat.Prime 206158430209),
      let _ := hq
      let q := 206158430209
      let hkn : 1 < 3 := by decide
      let hnq : 3 < q := by norm_num [q]
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {1, 2}
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
      let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
      let rnd : Fin 2 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 1
      let shares := shamirShare hkn hnq rnd (castPoly s)
      let rlkBgv := kskEncrypt 1 (castPoly s) ((castPoly s) ^ 2)
        (fun _ : Fin 38 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • 1)
      let rlkBfv := kskEncrypt 1 (castPoly s) ((castPoly s) ^ 2)
        (fun _ : Fin 38 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (1 : Negacyclic ℤ 2))
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let ctBgv : Ciphertext 2 q := ⟨a, a * castPoly s +
        castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2))⟩
      let ctBfv : Ciphertext 2 q := ⟨a, a * castPoly s +
        castPoly ((BFV.delta q 5 : ℤ) • BFV.plainLift m + 1)⟩
      let outBgv := BGV.bgvPolyEvalBSGS 1 38 rlkBgv 2 2 witEvalPoly.coeff ctBgv
      let outBfv := BFV.bfvPolyEvalBSGS 5 1 38 rlkBfv 2 2 witEvalPoly.coeff ctBfv
      shamirBgvDecrypt 5 hcop S outBgv (fun i => shamirPartial 3 5 outBgv (shares i) 1) =
          Negacyclic.ofCoeffs ![1, 3] ∧
        shamirBfvDecrypt 5 hcop S outBfv (fun i => shamirPartial 3 1 outBfv (shares i) 1) =
          Negacyclic.ofCoeffs ![1, 3] := by
  refine ⟨⟨wit_prime_q_bsgs⟩, ?_⟩
  intro _ q hkn hnq hcop S s a rnd shares rlkBgv rlkBfv m ctBgv ctBfv outBgv outBfv
  refine ⟨?_, ?_⟩
  · have hok := shamir_bgvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 206158430209)
      (k_sh := 1) (n := 3) (by decide) (by norm_num) (by decide) 1 38 1 7 1 2 2 witEvalPoly
      (witEvalPoly_supp (by decide)) (fun _ => by norm_num) (castPoly s) rnd S (by decide)
      rlkBgv (fun _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ => Negacyclic.abs_one_coeffs_le) ctBgv m (fun _ => 1)
      (fun _ => wit_bgv_phase_in (castPoly s) a m (fun idx => by fin_cases idx <;> decide))
      (fun _ _ => Negacyclic.abs_one_coeffs_le) (by
        rw [wit_w1b_bgv_nv]
        simp only [S, show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
        norm_num [Nat.factorial])
    exact hok.trans witEvalPoly_eval_one_two
  · have hok := shamir_bfvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 206158430209)
      (k_sh := 1) (n := 3) (by decide) (by norm_num) (by decide) 1 38 1 3 1 1 2 2 witEvalPoly
      (witEvalPoly_supp (by decide)) (fun _ => by norm_num) s
      (fun _ idx => by
        dsimp only [s]
        fin_cases idx <;> norm_num) rnd S (by decide)
      rlkBfv (fun _ => 1) (fun _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ => Negacyclic.abs_one_coeffs_le) ctBfv m (fun _ => 1)
      (fun _ => ⟨1, add_sub_cancel_left _ _, Negacyclic.abs_one_coeffs_le⟩)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      (by
        rw [show S.card = 2 by decide, show Nat.factorial 3 = 6 by decide,
          show (6 : ℕ) ^ 2 = 36 by norm_num, show 206158430209 % 5 = 4 by decide]
        exact lt_of_le_of_lt
          (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
            (Nat.mul_le_mul_left 5 (Nat.add_le_add_right
              (Nat.mul_le_mul_left 36 wit_w1b_bfv_le) (2 * 36 * 1)))
            (4 * (36 * (5 - 1)))))
          (by norm_num))
    exact hok.trans witEvalPoly_eval_one_two

-- W1c: Additive `Q = 1` smudging simulation (`C = {0}`, `B_sm = 3 * 10 ^ 15`) instantiating
-- `threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo` and
-- `threshold_bfvPolyEvalBSGS_partialDecrypt_multi_closeTo` with `CloseTo` bounds strictly `< 1`.
private example :
    let q := 2 ^ 56
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let rlkBgv := kskEncrypt 4 (castPoly (∑ i, s i)) ((castPoly (∑ i, s i)) ^ 2)
      (fun _ : Fin 14 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • (70 : ℤ) • 1)
    let rlkBfv := kskEncrypt 4 (castPoly (∑ i, s i)) ((castPoly (∑ i, s i)) ^ 2)
      (fun _ : Fin 14 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (70 : ℤ) • 1)
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ctBgv : Ciphertext 2 q := ⟨a, a * castPoly (∑ i, s i) +
      castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2))⟩
    let ctBfv : Ciphertext 2 q := ⟨a, a * castPoly (∑ i, s i) +
      castPoly ((BFV.delta q 5 : ℤ) • BFV.plainLift m + 1)⟩
    let outBgv := BGV.bgvPolyEvalBSGS 4 14 rlkBgv 2 2 witEvalPoly.coeff ctBgv
    let outBfv := BFV.bfvPolyEvalBSGS 5 4 14 rlkBfv 2 2 witEvalPoly.coeff ctBfv
    let tgtBgv := castPoly (q := q) (centerLiftPoly
      (witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m))
    let tgtBfv := castPoly (q := q) ((BFV.delta q 5 : ℤ) •
      BFV.plainLift (witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m))
    let eBgv := (BGV.bgvPolyEvalBSGSNoise 2 5 4 14 70 7 2 2 witEvalPoly.coeff + 5 / 2) / 5
    let eBfv := BFV.bfvPolyEvalBSGSNoise 2 5 q 4 14 70 2 1 2 2 witEvalPoly.coeff
    (CloseTo (multiAdditiveReal (n := 2) 5 3000000000000000 (castPoly (∑ i, s i))
        (fun _ : Fin 1 => outBgv) {0})
      (multiAdditiveSim (n := 2) 5 3000000000000000 (fun _ : Fin 1 => outBgv)
        (fun _ => tgtBgv) {0} (by decide))
      ((((2 * eBgv : ℕ) : ℝ≥0) / (2 * 3000000000000000 + 1) : ℝ≥0)) ∧
      (((2 * eBgv : ℕ) : ℝ≥0) / (2 * 3000000000000000 + 1) : ℝ≥0) < 1) ∧
    (CloseTo (multiAdditiveReal (n := 2) 1 3000000000000000 (castPoly (∑ i, s i))
        (fun _ : Fin 1 => outBfv) {0})
      (multiAdditiveSim (n := 2) 1 3000000000000000 (fun _ : Fin 1 => outBfv)
        (fun _ => tgtBfv) {0} (by decide))
      ((((2 * eBfv : ℕ) : ℝ≥0) / (2 * 3000000000000000 + 1) : ℝ≥0)) ∧
      (((2 * eBfv : ℕ) : ℝ≥0) / (2 * 3000000000000000 + 1) : ℝ≥0) < 1) := by
  intro q s a rlkBgv rlkBfv m ctBgv ctBfv outBgv outBfv tgtBgv tgtBfv eBgv eBfv
  have h70 (idx : Fin 2) : |((70 : ℤ) • (1 : Negacyclic ℤ 2)).coeffs idx| ≤ (70 : ℤ) := by
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      show |(70 : ℤ)| = 70 by norm_num, mul_one] using
      mul_le_mul_of_nonneg_left (Negacyclic.abs_one_coeffs_le idx) (by norm_num : (0 : ℤ) ≤ 70)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [q, outBgv, tgtBgv, eBgv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_ofNat] using
      threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := 2 ^ 56)
        (n := 2) (Q := 1) (b := 4) (ℓ := 14) (B_ksk := 70) (B_sm := 3000000000000000)
        (k := 2) (r := 2) (fun _ _ => by norm_num) (castPoly (∑ i, s i)) rlkBgv (fun _ => 70 • 1)
        (fun _ _ => isKSK_kskEncrypt 4 _ _ _ _) (fun _ _ _ => h70) (fun _ => witEvalPoly)
        (fun _ => witEvalPoly_supp (by decide)) (fun _ => ctBgv) (fun _ => m) (fun _ => 7)
        (fun _ _ => wit_bgv_phase_in _ a m (fun idx => by fin_cases idx <;> decide)) {0} (by decide)
  · dsimp only [eBgv]
    rw [wit_w1a_bgv_nv]
    norm_num
  · simpa only [q, outBfv, tgtBfv, eBfv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_ofNat] using
      threshold_bfvPolyEvalBSGS_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := 2 ^ 56)
        (n := 2) (Q := 1) (b := 4) (ℓ := 14) (B_ksk := 70) (B_s := 2) (B_sm := 3000000000000000)
        (k := 2) (r := 2) (fun _ _ => by norm_num) (∑ i, s i)
        (fun _ _ => abs_sum_int_shares_le wit_w1a_s_bd) rlkBfv (fun _ => 70 • 1)
        (fun _ _ => isKSK_kskEncrypt 4 _ _ _ _) (fun _ _ _ => h70) (fun _ => witEvalPoly)
        (fun _ => witEvalPoly_supp (by decide)) (fun _ => ctBfv) (fun _ => m) (fun _ => 1)
        (fun _ _ => ⟨1, add_sub_cancel_left _ _, Negacyclic.abs_one_coeffs_le⟩) {0} (by decide)
  · rw [div_lt_one (by norm_num : (0 : ℝ≥0) < 2 * 3000000000000000 + 1)]
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left 2 wit_w1a_bfv_le) (by norm_num)

-- W1d: Shamir `Q = 1` smudging simulation (`S = {1, 2}`, `C = L = {0}`, `B_sm = 6 * 10 ^ 9`)
-- directly instantiating `shamir_bgvPolyEvalBSGS_multiShamir_closeTo` and
-- `shamir_bfvPolyEvalBSGS_multiShamir_closeTo` with `CloseTo` bounds strictly `< 1`.
private example :
    ∃ hq : Fact (Nat.Prime 206158430209),
      let _ := hq
      let q := 206158430209
      let hkn : 1 < 3 := by decide
      let hnq : 3 < q := by norm_num [q]
      let S : Finset (Fin 3) := {1, 2}
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
      let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
      let rlkBgv := kskEncrypt 1 (castPoly s) ((castPoly s) ^ 2)
        (fun _ : Fin 38 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • 1)
      let rlkBfv := kskEncrypt 1 (castPoly s) ((castPoly s) ^ 2)
        (fun _ : Fin 38 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (1 : Negacyclic ℤ 2))
      let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
      let ctBgv : Ciphertext 2 q := ⟨a, a * castPoly s +
        castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2))⟩
      let ctBfv : Ciphertext 2 q := ⟨a, a * castPoly s +
        castPoly ((BFV.delta q 5 : ℤ) • BFV.plainLift m + 1)⟩
      let outBgv := BGV.bgvPolyEvalBSGS 1 38 rlkBgv 2 2 witEvalPoly.coeff ctBgv
      let outBfv := BFV.bfvPolyEvalBSGS 5 1 38 rlkBfv 2 2 witEvalPoly.coeff ctBfv
      let tgtBgv := castPoly (q := q) (centerLiftPoly
        (witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m))
      let tgtBfv := castPoly (q := q) ((BFV.delta q 5 : ℤ) •
        BFV.plainLift (witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) m))
      let eBgv := (BGV.bgvPolyEvalBSGSNoise 2 5 1 38 1 7 2 2 witEvalPoly.coeff + 5 / 2) / 5
      let eBfv := BFV.bfvPolyEvalBSGSNoise 2 5 q 1 38 1 3 1 2 2 witEvalPoly.coeff
      (CloseTo (multiShamirReal hkn hnq 5 6000000000 (castPoly s) (fun _ : Fin 1 => outBgv) S {0})
        (multiShamirSim hkn hnq 5 6000000000 (fun _ : Fin 1 => outBgv) (fun _ => tgtBgv) S {0} {0}
          (by decide))
        ((((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * eBgv : ℕ) : ℝ≥0) / (2 * 6000000000 + 1) :
          ℝ≥0) ∧
        (((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * eBgv : ℕ) : ℝ≥0) / (2 * 6000000000 + 1) < 1) ∧
      (CloseTo (multiShamirReal hkn hnq 1 6000000000 (castPoly s) (fun _ : Fin 1 => outBfv) S {0})
        (multiShamirSim hkn hnq 1 6000000000 (fun _ : Fin 1 => outBfv) (fun _ => tgtBfv) S {0} {0}
          (by decide))
        ((((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * eBfv : ℕ) : ℝ≥0) / (2 * 6000000000 + 1) :
          ℝ≥0) ∧
        (((S \ {0}).card * 2 * Nat.factorial 3 ^ 2 * eBfv : ℕ) : ℝ≥0) /
          (2 * 6000000000 + 1) < 1) := by
  refine ⟨⟨wit_prime_q_bsgs⟩, ?_⟩
  intro _ q hkn hnq S s a rlkBgv rlkBfv m ctBgv ctBfv outBgv outBfv tgtBgv tgtBfv eBgv eBfv
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [q, outBgv, tgtBgv, eBgv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_ofNat] using
      shamir_bgvPolyEvalBSGS_multiShamir_closeTo (d := 2) (t := 5) (q := 206158430209) (k_sh := 1)
        (n := 3) (Q := 1) (b := 1) (ℓ := 38) (B_ksk := 1) (B_sm := 6000000000) (k := 2) (r := 2)
        hkn hnq (fun _ _ => by norm_num) (castPoly s) rlkBgv (fun _ => 1)
        (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
        (fun _ => witEvalPoly) (fun _ => witEvalPoly_supp (by decide)) (fun _ => ctBgv)
        (fun _ => m) (fun _ => 7)
        (fun _ _ => wit_bgv_phase_in _ a m (fun idx => by fin_cases idx <;> decide))
        S {0} {0} (by decide) (by decide)
  · dsimp only [eBgv, S]
    rw [wit_w1b_bgv_nv]
    simp only [show (({1, 2} : Finset (Fin 3)) \ {0}).card = 2 by decide, Nat.factorial]
    norm_num
  · simpa only [q, outBfv, tgtBfv, eBfv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_ofNat] using
      shamir_bfvPolyEvalBSGS_multiShamir_closeTo (d := 2) (t := 5) (q := 206158430209) (k_sh := 1)
        (n := 3) (Q := 1) (b := 1) (ℓ := 38) (B_ksk := 1) (B_s := 3) (B_sm := 6000000000)
        (k := 2) (r := 2) hkn hnq (fun _ _ => by norm_num) s
        (fun _ _ idx => by
          dsimp only [s]
          fin_cases idx <;> norm_num)
        rlkBfv (fun _ => 1) (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _)
        (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => witEvalPoly)
        (fun _ => witEvalPoly_supp (by decide)) (fun _ => ctBfv) (fun _ => m) (fun _ => 1)
        (fun _ _ => ⟨1, add_sub_cancel_left _ _, Negacyclic.abs_one_coeffs_le⟩)
        S {0} {0} (by decide) (by decide)
  · simp only [S, show (({1, 2} : Finset (Fin 3)) \ {0}).card = 2 by decide, Nat.factorial]
    rw [div_lt_one (by norm_num : (0 : ℝ≥0) < 2 * 6000000000 + 1)]
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left (2 * 2 * 6 ^ 2) wit_w1b_bfv_le) (by norm_num)

-- W2: Boundaries (`k = 0` empty polynomial with `b = ℓ = 0` and arbitrary `rlk`, plus `Q = 0`
-- exact distance `0` for both additive and Shamir at `b = ℓ = 0` and arbitrary `rlk`).
private example :
    ∀ (rlk : KeySwitchKey 2 17 0) (ct : Ciphertext 2 17),
      have hq : Nat.Prime 17 := by decide
      letI : Fact (Nat.Prime 17) := ⟨hq⟩
      let s : Fin 2 → Negacyclic (ZMod 17) 2 := ![1, 2]
      BGV.bgvPolyEvalBSGS 0 0 rlk 0 2 (0 : Polynomial ℤ).coeff ct = 0 ∧
        BFV.bfvPolyEvalBSGS 5 0 0 rlk 0 2 (0 : Polynomial ℤ).coeff ct = BFV.trivialCt 5 0 ∧
        CloseTo (multiAdditiveReal (d := 2) (q := 17) (n := 2) (Q := 0) 5 0 (∑ i, s i)
            Fin.elim0 {0})
          (multiAdditiveSim (d := 2) (q := 17) (n := 2) (Q := 0) 5 0 Fin.elim0 Fin.elim0 {0}
            (by decide)) 0 ∧
        CloseTo (multiShamirReal (d := 2) (q := 17) (k := 1) (n := 2) (Q := 0)
            (by decide) (by decide) 1 0 0 Fin.elim0 {0, 1} {0})
          (multiShamirSim (d := 2) (q := 17) (k := 1) (n := 2) (Q := 0)
            (by decide) (by decide) 1 0 Fin.elim0 Fin.elim0 {0, 1} {0} {0} (by decide)) 0 := by
  intro rlk ct
  have hq : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨BGV.bgvPolyEvalBSGS_zero 0 0 rlk 2 _ ct, BFV.bfvPolyEvalBSGS_zero 5 0 0 rlk 2 _ ct,
    ?_, ?_⟩
  · have hok := threshold_bgvPolyEvalBSGS_partialDecrypt_multi_closeTo (d := 2) (t := 5) (q := 17)
      (n := 2) (Q := 0) (b := 0) (ℓ := 0) (B_ksk := 0) (B_sm := 0) (k := 0) (r := 0)
      (fun h => absurd rfl h) (∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod 17) 2) i)
      rlk Fin.elim0 (fun h => absurd rfl h) (fun h => absurd rfl h) Fin.elim0 (fun idx => idx.elim0)
      Fin.elim0 Fin.elim0 Fin.elim0 (fun idx => idx.elim0) {0} (by decide)
    convert hok using 1
    · exact congrArg (fun f => multiAdditiveReal 5 0 _ f {0}) (funext fun idx => idx.elim0)
    · exact (congrArg (fun f => multiAdditiveSim 5 0 f _ {0} _) (funext fun idx => idx.elim0)).trans
        (congrArg (fun g => multiAdditiveSim 5 0 _ g {0} _) (funext fun idx => idx.elim0))
    · simp
  · have hok := shamir_bfvPolyEvalBSGS_multiShamir_closeTo (d := 2) (t := 5) (q := 17)
      (k_sh := 1) (n := 2) (Q := 0) (b := 0) (ℓ := 0) (B_ksk := 0) (B_s := 0) (B_sm := 0)
      (k := 0) (r := 0) (by decide) (by decide) (fun h => absurd rfl h) 0
      (fun h => absurd rfl h) rlk Fin.elim0 (fun h => absurd rfl h) (fun h => absurd rfl h)
      Fin.elim0 (fun idx => idx.elim0) Fin.elim0 Fin.elim0 Fin.elim0 (fun idx => idx.elim0)
      {0, 1} {0} {0} (by decide) (by decide)
    convert hok using 1
    · exact congrArg (fun f => multiShamirReal _ _ 1 0 0 f {0, 1} {0})
        (funext fun idx => idx.elim0)
    · exact (congrArg (fun f => multiShamirSim _ _ 1 0 f _ {0, 1} {0} {0} _)
        (funext fun idx => idx.elim0)).trans
        (congrArg (fun g => multiShamirSim _ _ 1 0 _ g {0, 1} {0} {0} _)
          (funext fun idx => idx.elim0))
    · simp

-- W3: Closed negative `n = 2, C = Finset.univ` witness running real `BGV.bgvPolyEvalBSGS`
-- (`d = 2, t = 5, q = 2 ^ 16, b = 4, ℓ = 4, k = 2, r = 1, B_ksk = 1, B_in = 7, B_sm = 2500`):
-- verifies all non-`hC` premises, admitted `CloseTo` RHS `4710 / 5001 < 1` in `ℝ≥0`, and exact
-- `Game.advantage = 1` distinguishing `s₀` from `s₁`.
private example :
    let q := 2 ^ 16
    let s₀ : Fin 2 → Negacyclic (ZMod q) 2 := ![Negacyclic.ofCoeffs ![1, 0], 0]
    let s₁ : Fin 2 → Negacyclic (ZMod q) 2 := ![0, 0]
    let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let rlk := kskEncrypt 4 (∑ i, s₀ i) ((∑ i, s₀ i) ^ 2)
      (fun _ : Fin 4 => Negacyclic.ofCoeffs ![1, 2]) (fun _ => (5 : ℤ) • 1)
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ct : Ciphertext 2 q := ⟨a, a * ∑ i, s₀ i +
      castPoly (centerLiftPoly m + (5 : ℤ) • (1 : Negacyclic ℤ 2))⟩
    let ctOut := BGV.bgvPolyEvalBSGS 4 4 rlk 2 1 witEvalPoly.coeff ct
    let D : MultiAdditiveView 2 q 1 (Finset.univ : Finset (Fin 2)) → Bool :=
      fun v => decide (∑ i : (Finset.univ : Finset (Fin 2)), v.1 i = ∑ i, s₀ i)
    let B_e := (BGV.bgvPolyEvalBSGSNoise 2 5 4 4 1 7 2 1 witEvalPoly.coeff + 5 / 2) / 5
    q ≤ 2 ^ (4 * 4) ∧
      IsKSK 4 (∑ i, s₀ i) ((∑ i, s₀ i) ^ 2) rlk (fun _ => (5 : ℤ) • 1) ∧
      (∃ v_in : Negacyclic ℤ 2, ct.phase (∑ i, s₀ i) = castPoly v_in ∧
        castPoly (q := 5) v_in = m ∧ ∀ idx, |v_in.coeffs idx| ≤ (7 : ℤ)) ∧
      (((2 * B_e : ℕ) : ℝ≥0) / (2 * 2500 + 1) : ℝ≥0) < 1 ∧
      Game.advantage
        ((multiAdditiveReal 5 2500 (∑ i, s₀ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D)
        ((multiAdditiveReal 5 2500 (∑ i, s₁ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D) =
          1 := by
  intro q s₀ s₁ a rlk m ct ctOut D B_e
  have hne : ∑ i : Fin 2, s₁ i ≠ ∑ i : Fin 2, s₀ i := by decide
  have hmap (s : Fin 2 → Negacyclic (ZMod q) 2) :
      (multiAdditiveReal 5 2500 (∑ i, s i) (fun _ : Fin 1 => ctOut) Finset.univ).map D =
        PMF.pure (decide (∑ i : Fin 2, s i = ∑ i : Fin 2, s₀ i)) := by
    rw [multiAdditiveReal,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase (0 : Fin 2) (∑ i, s i),
      PMF.bind_map, PMF.map_bind]
    refine (congrArg _ (funext fun rest => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    refine (congrArg (fun f => PMF.map f _) (funext fun _ => ?_)).trans (PMF.map_const _ _)
    have hsum : ∑ i : (Finset.univ : Finset (Fin 2)),
        ProbComp.completeSharesErase (0 : Fin 2) (∑ i, s i) rest i.val = ∑ i : Fin 2, s i := by
      rw [Finset.sum_coe_sort Finset.univ,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 2))]
      simp only [ProbComp.completeSharesErase, ↓reduceDIte]
      have hr : ∑ x ∈ Finset.univ.erase (0 : Fin 2),
          (if hx : x = 0 then ∑ i, s i - ∑ k : ↥(Finset.univ.erase (0 : Fin 2)), rest k
            else rest ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩) =
          ∑ k : ↥(Finset.univ.erase (0 : Fin 2)), rest k := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : Fin 2))]
        exact Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [(Finset.mem_erase.mp hx).1]
      rw [hr]
      abel
    simp only [Function.comp_apply, Function.const_apply, D, hsum]
  refine ⟨by norm_num [q], isKSK_kskEncrypt 4 _ _ _ _,
    wit_bgv_phase_in _ _ _ (fun idx => by fin_cases idx <;> decide), ?_, ?_⟩
  · have hnv : BGV.bgvPolyEvalBSGSNoise 2 5 4 4 1 7 2 1 witEvalPoly.coeff = 11777 := by
      rw [coeff_witEvalPoly]
      decide
    dsimp only [B_e]
    rw [hnv]
    norm_num
  · rw [hmap s₀, hmap s₁, decide_eq_true rfl, decide_eq_false hne]
    exact Game.advantage_pure_of_ne (by decide)

end Cslib.Crypto.RLWE.ThresholdFHE
