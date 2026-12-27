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
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Collective-RKG BSGS Polynomial Evaluation for BGV and BFV

Composes 1-round collective public-key generation (`ThresholdFHE.collectivePK`), 2-round collective
relinearization key generation (`ThresholdFHE.isKSK_rkg`), homomorphic Paterson–Stockmeyer
baby-step/giant-step (BSGS) polynomial evaluation (`BGV.bgvPolyEvalBSGS`, `BFV.bfvPolyEvalBSGS`),
and 1-round additive `n`-of-`n` threshold decryption (`ThresholdFHE.bgvDecrypt`,
`ThresholdFHE.bfvDecrypt`) over `Negacyclic (ZMod q) d`:

1. **BGV (`threshold_rkg_bgvPolyEvalBSGS_decrypt_eq`)**: recovers
   `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m` directly at the ring level (no prime
   modulus `t` or CRT primitive root `ζ` required; valid for all `t : ℕ`, where `t = 0` is the
   noiseless `scale = 0` case over `ZMod 0 = ℤ`).
2. **BFV (`threshold_rkg_bfvPolyEvalBSGS_decrypt_eq`)**: recovers the same ring-level polynomial
   evaluation under `[NeZero t]` (avoiding `BFV.delta q 0 = 0`, `q % 0 = q`, and `BFV.mul 0 = 0`).

Key-switching and `collectivePK`/`RKG` hypotheses are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →` and
`hph_in` by `1 < k * 2 ^ r →`; `0 < q` is derived from `hdec`.

## Scope

* Deterministic algebraic correctness only (no protocol privacy or computational RLWE security
  claim). Each party's `collectivePK` share, `RKG` round share, and `bgvPartial`/`bfvPartial`
  takes only `s i`, so for `2 ≤ n` no single party holds `∑ i, s i` (`n = 1` is also covered
  deterministically).
* `ThresholdFHE.isKSK_rkg` genuinely requires per-share integer bounds `|(s i).coeffs idx| ≤ B_s`;
  consequently these theorems do **not** accept or simulate uniform `ZMod q` additive shares drawn
  by `ThresholdFHE.multiAdditiveReal` (see
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Concrete/Smudging.lean` for the
  heterogeneous `ℝ≥0` `smudgingError` simulation bridges `multiAdditive_closeTo_smudgingError` and
  `multiShamir_closeTo_smudgingError`, whose ideal simulators are `noncomputable` `PMF`s over
  fixed non-adaptive ciphertexts with fresh uniform share resampling).
* Input ciphertext `ct` is arbitrary subject to the lifted BGV/BFV phase invariant (not restricted
  to `PublicKey.encryptDet`).
* Non-scalar multiplication counts and subexpression sharing are not certified in `Cslib.Circuits`
  or in an arithmetic-query model. Active/malicious security, adaptive corruption,
  probabilistic/sub-Gaussian noise bounds, and runtime certificates are out of scope.
* Reuses `BGV.bgvPolyEvalBSGS_phase_and_noise_le`, `BFV.bfvPolyEvalBSGS_phase_and_noise_le`,
  `sum_range_zsmul_eq_eval₂`, `ThresholdFHE.{collectivePK_eq_keyGenDet,isKSK_rkg}`,
  `ThresholdFHE.{bgv_decrypt_correct,bfv_decrypt_correct}`, `BGV.{encrypt,phase_encrypt}`,
  `BGV.abs_encrypt_phase_le`, `BFV.{encrypt,phase_encrypt}`, and
  `Negacyclic.{abs_one_coeffs_le,abs_sum_coeffs_le}`.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bgvPolyEvalBSGS_decrypt_eq`: end-to-end 1-round
  collective-`PK` + 2-round collective-`RKG` + additive threshold BGV BSGS decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_rkg_bfvPolyEvalBSGS_decrypt_eq`: end-to-end 1-round
  collective-`PK` + 2-round collective-`RKG` + additive threshold BFV BSGS decryption correctness.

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
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM J. Comput. 2(1), pp. 60–66, 1973.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.BSGS
open Cslib.Probability
open scoped NNReal

/-! ### End-to-End Collective-PK + Collective-RKG BSGS Theorems -/

/-- End-to-end deterministic correctness composing 1-round `collectivePK`, 2-round collective `RKG`
(`isKSK_rkg`), `BGV.bgvPolyEvalBSGS`, and 1-round additive `n`-of-`n` `bgvDecrypt`. Each party's
shares take only `s i` (so for `2 ≤ n` no single party holds `∑ i, s i`; `n = 1` is also covered).
`collectivePK` and `RKG` premises are guarded by `2 < k ∨ (0 < k ∧ 0 < r) →`; `t = 0` is the
noiseless `scale = 0` regime over `ZMod 0 = ℤ`. -/
theorem threshold_rkg_bgvPolyEvalBSGS_decrypt_eq
    {d t q n : ℕ} (b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm k r : ℕ)
    (f : Polynomial ℤ) (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s e_pk : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin n,
      pkShares i = PublicKey.keyGenDet t (castPoly (s i)) a (castPoly (e_pk i)))
    (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(e_pk i).coeffs idx| ≤ (B_pk : ℤ))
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
        (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) B_in k r f.coeff + n * t * B_sm) < q) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share t pk h0 (castPoly (s i))
        (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ctOut := BGV.bgvPolyEvalBSGS b ℓ rlk k r f.coeff ct
    bgvDecrypt t Finset.univ ctOut (fun i => bgvPartial t ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro pk h0 rlk ctOut
  have hkey : ∃ err : Fin ℓ → Negacyclic ℤ d,
      (2 < k ∨ (0 < k ∧ 0 < r) →
        IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk fun j => (t : ℤ) • err j) ∧
      (2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(err j).coeffs idx| ≤
        (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2 : ℤ)) := by
    by_cases hg : 2 < k ∨ (0 < k ∧ 0 < r)
    · have hpkEq : pk =
          PublicKey.keyGenDet t (castPoly (∑ i, s i)) a (castPoly (∑ i, e_pk i)) := by
        simpa only [map_sum] using
          collectivePK_eq_keyGenDet t a (fun i => castPoly (s i)) (fun i => castPoly (e_pk i))
            pkShares (hpk hg)
      have hepkSum : ∀ idx, |(∑ i, e_pk i).coeffs idx| ≤ ((n * B_pk : ℕ) : ℤ) := fun idx =>
        (Negacyclic.abs_sum_coeffs_le Finset.univ e_pk idx (fun i _ => hepk hg i idx)).trans_eq
          (by simp)
      obtain ⟨err, hrlk, herr⟩ := isKSK_rkg t b pk a s (∑ i, e_pk i) u e₀ e₁ rr e₂ e₃
        hpkEq (hs hg) hepkSum (hu hg) (he₀ hg) (he₁ hg) (hrr hg) (he₂ hg) (he₃ hg)
      exact ⟨err, fun _ => hrlk, fun _ => herr⟩
    · exact ⟨fun _ => 0, fun h => absurd h hg, fun h => absurd h hg⟩
  obtain ⟨err, hrlk, herr⟩ := hkey
  have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hdec
  obtain ⟨v, hph, hmod, hv⟩ := BGV.bgvPolyEvalBSGS_phase_and_noise_le b ℓ
    (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) B_in k r f.coeff (fun _ => hqpos)
    hq_decomp (castPoly (∑ i, s i)) rlk err hrlk herr ct m hph_in
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp]
  exact bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm ctOut v _ e_sm
    hph hmod hv hsm hdec

/-- End-to-end deterministic correctness composing 1-round `collectivePK`, 2-round collective `RKG`
(`isKSK_rkg`), `BFV.bfvPolyEvalBSGS`, and 1-round additive `n`-of-`n` `bfvDecrypt` under
`[NeZero t]`. Each party's shares take only `s i` (so for `2 ≤ n` no single party holds `∑ i, s i`;
`n = 1` is also covered), and `isKSK_rkg` requires per-share integer bounds `B_s`. -/
theorem threshold_rkg_bfvPolyEvalBSGS_decrypt_eq
    {d t q n : ℕ} [NeZero t] (b ℓ B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm k r : ℕ)
    (f : Polynomial ℤ) (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) (pkShares : Fin n → Ciphertext d q)
    (s e_pk : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ rr e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin n,
      pkShares i = PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e_pk i)))
    (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i idx, |(e_pk i).coeffs idx| ≤ (B_pk : ℤ))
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
        (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_in k r f.coeff +
        n * B_sm) + (q % t) * (t - 1)) < q) :
    let pk := collectivePK a pkShares
    let h0 := sumKeySwitchKeys fun i : Fin n =>
      rkgRound1Share 1 b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i : Fin n =>
      rkgRound2Share 1 pk h0 (castPoly (s i))
        (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    let ctOut := BFV.bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct
    bfvDecrypt t Finset.univ ctOut (fun i => bfvPartial ctOut (castPoly (s i)) (e_sm i)) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  intro pk h0 rlk ctOut
  have hkey : ∃ err : Fin ℓ → Negacyclic ℤ d,
      (2 < k ∨ (0 < k ∧ 0 < r) →
        IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk err) ∧
      (2 < k ∨ (0 < k ∧ 0 < r) → ∀ j idx, |(err j).coeffs idx| ≤
        (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2 : ℤ)) := by
    by_cases hg : 2 < k ∨ (0 < k ∧ 0 < r)
    · have hpkEq : pk =
          PublicKey.keyGenDet 1 (castPoly (∑ i, s i)) a (castPoly (∑ i, e_pk i)) := by
        simpa only [map_sum] using
          collectivePK_eq_keyGenDet 1 a (fun i => castPoly (s i)) (fun i => castPoly (e_pk i))
            pkShares (hpk hg)
      have hepkSum : ∀ idx, |(∑ i, e_pk i).coeffs idx| ≤ ((n * B_pk : ℕ) : ℤ) := fun idx =>
        (Negacyclic.abs_sum_coeffs_le Finset.univ e_pk idx (fun i _ => hepk hg i idx)).trans_eq
          (by simp)
      obtain ⟨err, hrlk, herr⟩ := isKSK_rkg 1 b pk a s (∑ i, e_pk i) u e₀ e₁ rr e₂ e₃
        hpkEq (hs hg) hepkSum (hu hg) (he₀ hg) (he₁ hg) (hrr hg) (he₂ hg) (he₃ hg)
      exact ⟨err, fun _ => by simpa only [Nat.cast_one, one_smul] using hrlk, fun _ => herr⟩
    · exact ⟨fun _ => 0, fun h => absurd h hg, fun h => absurd h hg⟩
  obtain ⟨err, hrlk, herr⟩ := hkey
  have hS : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ idx, |(∑ i, s i).coeffs idx| ≤ ((n * B_s : ℕ) : ℤ) :=
    fun hg idx =>
      (Negacyclic.abs_sum_coeffs_le Finset.univ s idx (fun i _ => hs hg i idx)).trans_eq (by simp)
  have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hdec
  obtain ⟨v, hph, hv⟩ := BFV.bfvPolyEvalBSGS_phase_and_noise_le b ℓ
    (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2) (n * B_s) B_in k r f.coeff
    (fun _ => hqpos) hq_decomp (∑ i, s i) hS rlk err hrlk herr ct m hph_in
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod t) f m hsupp]
  exact bfv_decrypt_correct (castPoly (∑ i, s i)) (fun i => castPoly (s i))
    (map_sum _ _ _).symm ctOut _ v e_sm hph hv hsm hdec

/-! ### Concrete Non-Vacuity, Boundary, and Simulation-Bridge Witnesses -/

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

private theorem witEvalPoly_eval_eq :
    witEvalPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 5) 2)) (Negacyclic.ofCoeffs ![1, 2]) =
      Negacyclic.ofCoeffs ![1, 3] := by
  rw [← sum_range_zsmul_eq_eval₂ (S := ZMod 5) witEvalPoly _ (witEvalPoly_supp (k := 2) (r := 1)
    (by decide))]
  ext i
  simp only [congrFun coeff_witEvalPoly, witEvalCoeffs, pow_zero, pow_succ]
  fin_cases i <;> decide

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

private theorem wit_bfv_bsgs_le :
    BFV.bfvPolyEvalBSGSNoise 2 5 (2 ^ 56) 4 14 90 2 1 2 2 witEvalPoly.coeff ≤ 250000000 := by
  rw [coeff_witEvalPoly]
  let mn := BFV.mulNoise 2 5 (2 ^ 56) 4 14 90 2
  have hb2 : mn 1 1 ≤ 40000 :=
    wit_bfv_mulN_le (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  have hg1 : mn (mn 1 1) (mn 1 1) ≤ 3200000 :=
    wit_bfv_mulN_le (by norm_num) hb2 hb2 (by norm_num) (by norm_num)
  have hc1 : mn (mn 1 1) 5 ≤ 1600000 :=
    wit_bfv_mulN_le (by norm_num) hb2 le_rfl (by norm_num) (by norm_num)
  have hz1 : mn (mn 1 1) 0 ≤ 1600000 :=
    wit_bfv_mulN_le (by norm_num) hb2 le_rfl (by norm_num) (by norm_num)
  have hhi : mn (mn (mn 1 1) (mn 1 1)) (0 + mn (mn 1 1) 0 + 1) ≤ 200000000 :=
    wit_bfv_mulN_le (by norm_num) hg1 (by omega : _ ≤ 1600001) (by norm_num) (by norm_num)
  have hval : ∀ (f : ℕ → ℕ → ℕ),
      polyEvalBSGSWith (fun a b => a + b + 1) f (fun c a => c.natAbs * (a + 1))
        0 0 2 2 witEvalCoeffs 1 =
      (6 + f (f 1 1) 5 + 1) + f (f (f 1 1) (f 1 1)) (0 + f (f 1 1) 0 + 1) + 1 := fun _ => rfl
  rw [BFV.bfvPolyEvalBSGSNoise, show (2 ^ 56) % 5 = 1 by decide, hval mn]
  omega

private theorem wit_w1_bgv_nv :
    BGV.bgvPolyEvalBSGSNoise 2 5 4 14 90 7 2 2 witEvalPoly.coeff = 27033159970027577 := by
  rw [coeff_witEvalPoly]
  decide

private theorem wit_rkg_eq_90 : rkgNoiseBound 2 2 1 (2 * 1) 1 1 1 1 = 90 := by
  norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]

private theorem wit_s_bd (i : Fin 2) (idx : Fin 2) :
    |((![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]] :
      Fin 2 → Negacyclic ℤ 2) i).coeffs idx| ≤ (1 : ℤ) := by
  fin_cases i <;> fin_cases idx <;> decide

-- W1: Additive `n = 2` (`s 0 ≠ s 1`, `d = 2, t = 5, q = 2 ^ 56, b = 4, ℓ = 14, k = 2, r = 2`),
-- real `collectivePK` + 2-round collective `RKG` (`rkgNoiseBound = 90`), jointly instantiating
-- `threshold_rkg_bgvPolyEvalBSGS_decrypt_eq` and `threshold_rkg_bfvPolyEvalBSGS_decrypt_eq`.
private example :
    let q : ℕ := 2 ^ 56
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let m : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let pkBgvShares : Fin 2 → Ciphertext 2 q := fun i =>
      PublicKey.keyGenDet 5 (castPoly (s i)) a (castPoly (1 : Negacyclic ℤ 2))
    let pkBgv := collectivePK a pkBgvShares
    let h0Bgv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 5 4 pkBgv (castPoly (s i)) (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlkBgv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 5 pkBgv h0Bgv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let ctBgv := BGV.encrypt 5 (castPoly (∑ i, s i)) a 1 m
    let outBgv := BGV.bgvPolyEvalBSGS 4 14 rlkBgv 2 2 witEvalPoly.coeff ctBgv
    let pkBfvShares : Fin 2 → Ciphertext 2 q := fun i =>
      PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (1 : Negacyclic ℤ 2))
    let pkBfv := collectivePK a pkBfvShares
    let h0Bfv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound1Share 1 4 pkBfv (castPoly (s i)) (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let rlkBfv := sumKeySwitchKeys fun i : Fin 2 =>
      rkgRound2Share 1 pkBfv h0Bfv (castPoly (s i))
        (fun _ : Fin 14 => castPoly (1 : Negacyclic ℤ 2))
        (fun _ => castPoly (1 : Negacyclic ℤ 2)) (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let ctBfv := BFV.encrypt 5 (castPoly (∑ i, s i)) a 1 m
    let outBfv := BFV.bfvPolyEvalBSGS 5 4 14 rlkBfv 2 2 witEvalPoly.coeff ctBfv
    s 0 ≠ s 1 ∧
      bgvDecrypt 5 Finset.univ outBgv (fun i => bgvPartial 5 outBgv (castPoly (s i)) 1) =
        Negacyclic.ofCoeffs ![1, 3] ∧
      bfvDecrypt 5 Finset.univ outBfv (fun i => bfvPartial outBfv (castPoly (s i)) 1) =
        Negacyclic.ofCoeffs ![1, 3] := by
  intro q s a m pkBgvShares pkBgv h0Bgv rlkBgv ctBgv outBgv
    pkBfvShares pkBfv h0Bfv rlkBfv ctBfv outBfv
  have hne : s 0 ≠ s 1 := fun h =>
    absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h) (by decide)
  have hbgv : bgvDecrypt 5 Finset.univ outBgv
      (fun i => bgvPartial 5 outBgv (castPoly (s i)) 1) = Negacyclic.ofCoeffs ![1, 3] := by
    rw [← witEvalPoly_eval_eq]
    exact threshold_rkg_bgvPolyEvalBSGS_decrypt_eq 4 14 1 1 1 1 1 1 7 1 2 2 witEvalPoly
      (witEvalPoly_supp (by decide)) (fun _ => by decide) a pkBgvShares s (fun _ => 1)
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => rfl) (fun _ => wit_s_bd) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ctBgv m (fun _ => 1)
      (fun _ => ⟨centerLiftPoly m + (5 : ℤ) • 1, BGV.phase_encrypt 5 _ a 1 m,
        by rw [map_add, castPoly_centerLiftPoly,
          show (5 : ℤ) • (1 : Negacyclic ℤ 2) = ((5 : ℕ) : ℤ) • 1 from rfl,
          castPoly_smul_self, add_zero],
        fun idx => (BGV.abs_encrypt_phase_le (B_e := 1) m Negacyclic.abs_one_coeffs_le idx).trans
          (by norm_num)⟩)
      (fun _ => Negacyclic.abs_one_coeffs_le)
      (by
        rw [wit_rkg_eq_90, wit_w1_bgv_nv]
        norm_num [q])
  have hbfv : bfvDecrypt 5 Finset.univ outBfv
      (fun i => bfvPartial outBfv (castPoly (s i)) 1) = Negacyclic.ofCoeffs ![1, 3] := by
    rw [← witEvalPoly_eval_eq]
    exact threshold_rkg_bfvPolyEvalBSGS_decrypt_eq 4 14 1 1 1 1 1 1 1 1 2 2 witEvalPoly
      (witEvalPoly_supp (by decide)) (fun _ => by decide) a pkBfvShares s (fun _ => 1)
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => rfl) (fun _ => wit_s_bd) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ctBfv m (fun _ => 1)
      (fun _ => ⟨1, BFV.phase_encrypt 5 _ a 1 m, Negacyclic.abs_one_coeffs_le⟩)
      (fun _ => Negacyclic.abs_one_coeffs_le)
      (by
        rw [wit_rkg_eq_90]
        change 2 * (5 * (BFV.bfvPolyEvalBSGSNoise 2 5 (2 ^ 56) 4 14 90 2 1 2 2 witEvalPoly.coeff +
          2) + (2 ^ 56 % 5) * 4) < 2 ^ 56
        have hmod : (2 ^ 56) % 5 = 1 := by decide
        have hle := wit_bfv_bsgs_le
        rw [hmod]
        omega)
  exact ⟨hne, hbgv, hbfv⟩

-- W2: Boundary witness exercising `threshold_rkg_{bgv,bfv}PolyEvalBSGS_decrypt_eq` directly at
-- `k = 0, r = 0, b = ℓ = 0` with arbitrary key shares and input ciphertexts (`f = 0`).
private example (pkShares : Fin 2 → Ciphertext 2 17) (s e_pk : Fin 2 → Negacyclic ℤ 2)
    (u e₀ e₁ rr e₂ e₃ : Fin 2 → Fin 0 → Negacyclic ℤ 2)
    (ct : Ciphertext 2 17) (m : Negacyclic (ZMod 5) 2) :
    (let pk := collectivePK 1 pkShares
      let h0 := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound1Share 5 0 pk (castPoly (s i))
          (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
      let rlk := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound2Share 5 pk h0 (castPoly (s i))
          (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
      let ctOut := BGV.bgvPolyEvalBSGS 0 0 rlk 0 0 (0 : Polynomial ℤ).coeff ct
      bgvDecrypt 5 Finset.univ ctOut (fun i => bgvPartial 5 ctOut (castPoly (s i)) 0) = 0) ∧
    (let pk := collectivePK 1 pkShares
      let h0 := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound1Share 1 0 pk (castPoly (s i))
          (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
      let rlk := sumKeySwitchKeys fun i : Fin 2 =>
        rkgRound2Share 1 pk h0 (castPoly (s i))
          (fun j => castPoly (rr i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
      let ctOut := BFV.bfvPolyEvalBSGS 5 0 0 rlk 0 0 (0 : Polynomial ℤ).coeff ct
      bfvDecrypt 5 Finset.univ ctOut (fun i => bfvPartial ctOut (castPoly (s i)) 0) = 0) := by
  have hbgv := threshold_rkg_bgvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 17) (n := 2)
    0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ => rfl) (by simp) 1 pkShares s e_pk u e₀ e₁ rr e₂ e₃
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    ct m (fun _ => 0) (by simp) (fun _ _ => by simp)
    (by simp [BGV.bgvPolyEvalBSGSNoise, polyEvalBSGSWith])
  have hbfv := threshold_rkg_bfvPolyEvalBSGS_decrypt_eq (d := 2) (t := 5) (q := 17) (n := 2)
    0 0 0 0 0 0 0 0 0 0 0 0 0 (fun _ _ => rfl) (by simp) 1 pkShares s e_pk u e₀ e₁ rr e₂ e₃
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    ct m (fun _ => 0) (by simp) (fun _ _ => by simp)
    (by simp [BFV.bfvPolyEvalBSGSNoise, polyEvalBSGSWith])
  exact ⟨by simpa only [Polynomial.eval₂_zero] using hbgv,
    by simpa only [Polynomial.eval₂_zero] using hbfv⟩

-- W3: Compact heterogeneous `Q = 2` (`B_e = ![0, 1]`, `d = 2, q = 17` prime) closed witness for
-- `multiAdditive_closeTo_smudgingError` and `multiShamir_closeTo_smudgingError` in
-- `ThresholdFHE/Concrete/Smudging.lean`.
private example :
    have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let cts : Fin 2 → Ciphertext 2 17 := ![⟨0, 0⟩, ⟨0, castPoly (1 : Negacyclic ℤ 2)⟩]
    let targets : Fin 2 → Negacyclic (ZMod 17) 2 := ![0, 0]
    let B_e : Fin 2 → ℕ := ![0, 1]
    let hkn : 1 < 3 := by decide
    let hnq : 3 < 17 := by decide
    CloseTo (multiAdditiveReal 1 2 (0 : Negacyclic (ZMod 17) 2) cts ({0} : Finset (Fin 2)))
      (multiAdditiveSim 1 2 cts targets ({0} : Finset (Fin 2)) (by decide))
      (∑ k : Fin 2, smudgingError 2 (B_e k) 2 : ℝ≥0) ∧
    (∑ k : Fin 2, smudgingError 2 (B_e k) 2 : ℝ≥0) < 1 ∧
    CloseTo (multiShamirReal hkn hnq 1 144 (0 : Negacyclic (ZMod 17) 2) cts {1, 2} {0})
      (multiShamirSim hkn hnq 1 144 cts targets {1, 2} {0} {0} (by decide))
      (∑ k : Fin 2, smudgingError (({1, 2} \ {0} : Finset (Fin 3)).card * 2 * Nat.factorial 3 ^ 2)
        (B_e k) 144 : ℝ≥0) ∧
    (∑ k : Fin 2, smudgingError (({1, 2} \ {0} : Finset (Fin 3)).card * 2 * Nat.factorial 3 ^ 2)
        (B_e k) 144 : ℝ≥0) < 1 := by
  intro _ cts targets B_e hkn hnq
  let errs : Fin 2 → Negacyclic ℤ 2 := ![0, 1]
  have hph : ∀ k : Fin 2, (cts k).phase 0 = targets k + castPoly ((1 : ℤ) • errs k) := by
    intro k
    fin_cases k <;> simp [cts, targets, errs, Ciphertext.phase]
  have he : ∀ k : Fin 2, ∀ j : Fin 2, |(errs k).coeffs j| ≤ (B_e k : ℤ) := by
    intro k j
    fin_cases k
    · simp [errs, B_e]
    · exact Negacyclic.abs_one_coeffs_le j
  refine ⟨multiAdditive_closeTo_smudgingError 1 0 cts targets errs B_e hph he {0} (by decide), ?_,
    multiShamir_closeTo_smudgingError hkn hnq 1 0 cts targets errs B_e {1, 2} {0} {0}
      (by decide) (by decide) hph he, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [B_e, smudgingError]
    norm_num
  · rw [Fin.sum_univ_two]
    have hcard : (({1, 2} \ {0} : Finset (Fin 3)).card) = 2 := by decide
    simp only [B_e, hcard, Nat.factorial, smudgingError]
    norm_num

end Cslib.Crypto.RLWE.ThresholdFHE
