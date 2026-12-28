/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Honest-Party Statistical Simulation for Shamir Threshold TFHE

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
qualified-coalition threshold-necessity separation for 1-round `(k + 1)`-of-`N` Shamir threshold
arbitrary-depth full-domain TFHE over `LWECiphertext n_lwe q` (prime `q`, `Odd q`, `k < N < q`,
`0 < p`, `Nat.Coprime N! p`), completing the Shamir threshold `IND-CPA^D` family alongside
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBGVIndCPAD.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBFVIndCPAD.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean`. Background:
Shamir secret sharing [Shamir1979], integer Lagrange denominator clearing [Shoup2000Threshold],
threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], TFHE programmable bootstrapping
[ChillottiGamaGeorgievaIzabachene2016], RGSW external products [GentrySahaiWaters2013], and
`IND-CPA^D` security [LiMicciancio2021].

1. **Scalar 1-round Shamir LWE decryption and single-honest-party flooding**
   (`shamirLWEPartial`, `shamirLWECombine`, `shamirTFHEDecrypt`, `tfheShamirDecPMF`,
   `tfheShamirIdealDecPMF`, `tfheShamirDecPMF_exact`, `closeTo_tfheShamirDec_ideal`): shares each
   coordinate of `binarySecret q s_in : Fin n_lwe → ZMod q` via `ThresholdFHE.shamirShare`, reuses
   `ThresholdFHE.closeTo_shamirFlood_of_eq` at `d = 1, scale = 1` for `CloseTo` distance
   `|lagrangeQuot N S h| * B_e / (2 * B_sm + 1)` (independent of `d`, `n_lwe`, and circuit depth,
   with no wrap-around guard), and reuses `ThresholdFHE.shamirBfvDecrypt_correct` at `d = 1` for
   exact `shamirTFHEDecrypt` recovery.
2. **Arbitrary-depth full-domain TFHE `IND-CPA^D` scheme and bounds** (`fullTorusLUT`,
   `ShamirTFHEParams`, `ShamirTFHEPublicKey`, `ShamirTFHESecretKey`, `ShamirTFHEOp`,
   `tfheShamirEvalPlain`, `tfheShamirEvalCt`, `tfheShamirScheme`, `tfheShamirIdealDec`,
   `ValidShamirTFHEKeys`, `ValidShamirTFHEPair`, `validShamirTFHEPair_eval`,
   `tfheShamirScheme_dec_exact_and_closeTo_ideal`, `indCPADAdvantage_tfheShamirScheme_le`,
   `indCPADAdvantage_tfheShamirScheme_le_factorial_sq`): supports `const`, arbitrary `bootUnary g`,
   `bootAdd`, and `bootSub` via `fullDomainPBS`, clamping tracked error by
   `P.maxErrBd = max P.freshErrBd P.pbsNoiseBound` across arbitrary depth and lifting into
   `ThresholdFHE.indCPADAdvantage_option_le`.
3. **Qualified-coalition threshold-necessity bound** (`tfheShamirQualifiedDistinguisher`,
   `decQueryBounded_tfheShamirQualifiedDistinguisher`,
   `indCPADAdvantage_tfheShamir_qualified_eq_one`): when `k + 1 ≤ C.card` and `m₀ ≠ m₁`,
   reconstructs `N! • binarySecret q s_in` from `pk.corruptShares` and achieves exact
   `indCPADAdvantage = 1` in `0` decryption queries for arbitrary `P.smudgeBd : ℕ`.

## Scope

* `indCPADAdvantage_tfheShamirScheme_le` and `indCPADAdvantage_tfheShamirScheme_le_factorial_sq`
  are concrete statistical-simulation steps `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`, not end-to-end
  computational `IND-CPA^D` theorems. The `Option` tag is exposed in the clear; an end-to-end
  computational bound further requires an `IsOraclePPT` witness and RLWE / circular-security
  assumptions on `cbk`, `ksk`, and fresh LWE ciphertexts given corrupt shares.
* Each decryption query returns `(comb, corrupt smudging coins on C ∩ P.S)` rather than individual
  honest partial decryptions.
* Encryption is symmetric-key under `binarySecret q s_in`; `keyGen` samples uniform binary `s_in`,
  `S ← sRLWELaw`, uniform degree-`≤ k` Shamir randomness, `cbk ← circuitBootKeyLaw`, and
  `ksk ← lweKskLaw`. Static semi-honest corruptions only; distributed key generation, active
  security, and adaptive corruptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirLWEPartial`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirLWECombine`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirTFHEDecrypt`: 1-round `(k + 1)`-of-`N` Shamir threshold
  LWE partial decryption, Lagrange combination, and `(N! ^ 2)⁻¹`-unscaled rounding.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirIdealDecPMF`: real and plaintext-only flooded Shamir
  threshold TFHE decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.fullTorusLUT`: full-domain torus lookup table for arbitrary
  `g : ZMod p → ZMod p` with no `IsNegacyclicLUT` restriction.
* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHEParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHEParams.pbsNoiseBound`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHEParams.maxErrBd`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHEPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHESecretKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirTFHEOp`: parameters, error bounds, keys, and operations.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirEvalCt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirTFHEKeys`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidShamirTFHEPair`: evaluation semantics, `ApproxHEScheme`,
  ideal simulator, and tracked invariants.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirQualifiedDistinguisher`: `0`-decryption-query
  distinguisher witnessing threshold necessity when `k + 1 ≤ C.card`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_tfheShamirDec_ideal`: exact `shamirTFHEDecrypt`
  recovery and single-honest-party statistical simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.validShamirTFHEPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheShamirScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_tfheShamirScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_tfheShamirScheme_le_factorial_sq`: arbitrary-
  depth invariant preservation, paired exact decryption and flooding simulation, and adaptive
  `IND-CPA^D` statistical-simulation bounds.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_tfheShamirQualifiedDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_tfheShamir_qualified_eq_one`: exact
  qualified-coalition `IND-CPA^D` advantage `1` in `0` decryption queries for arbitrary
  `P.smudgeBd : ℕ`.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Scalar 1-Round Shamir Threshold LWE Decryption and Flooding -/

/-- Flooded partial decryption of a scalar LWE ciphertext under Shamir share `share` and integer
smudging noise `e_sm`: `N! * (ct.mask ⬝ᵥ share) + e_sm` modulo `q`. -/
@[expose] def shamirLWEPartial (N : ℕ) {n_lwe q : ℕ} (ct : LWECiphertext n_lwe q)
    (share : Fin n_lwe → ZMod q) (e_sm : ℤ) : ZMod q :=
  (Nat.factorial N : ZMod q) * (ct.mask ⬝ᵥ share) + (e_sm : ZMod q)

/-- Denominator-cleared Lagrange combination of scalar LWE partial decryptions over `S`:
`(N!) ^ 2 * ct.body - ∑ i ∈ S, lagrangeInt N S i * partials i` modulo `q`. -/
@[expose] def shamirLWECombine (N : ℕ) {n_lwe q : ℕ} (S : Finset (Fin N))
    (ct : LWECiphertext n_lwe q) (partials : Fin N → ZMod q) : ZMod q :=
  ((Nat.factorial N ^ 2 : ℕ) : ZMod q) * ct.body -
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) * partials i

/-- Final threshold TFHE decryption: applies `ZMod.modulusSwitch p` to `comb` and multiplies by
`((N!) ^ 2)⁻¹` modulo `p`. -/
@[expose] def shamirTFHEDecrypt (p : ℕ) {N q : ℕ} (hcop : Nat.Coprime (Nat.factorial N) p)
    (comb : ZMod q) : ZMod p :=
  (((ZMod.unitOfCoprime (Nat.factorial N ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod p)ˣ) : ZMod p) *
    ZMod.modulusSwitch p comb

private theorem sum_lagrangeInt_mul_share_dot {n_lwe q k N : ℕ} [Fact q.Prime]
    (hkn : k < N) (hnq : N < q)
    (r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Fin n_lwe → ZMod q) (S : Finset (Fin N)) (hS : k + 1 ≤ S.card)
    (mask : Fin n_lwe → ZMod q) :
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) *
        (mask ⬝ᵥ (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs) =
      (Nat.factorial N : ZMod q) * (mask ⬝ᵥ s) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrec := congrArg (fun poly => poly.coeffs j)
    (sum_lagrangeInt_smul_shamirShare hkn hnq r (Negacyclic.ofCoeffs s) S hS)
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul] at hrec
  calc ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) *
          (mask j * (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs j)
      = mask j * ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) *
          (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (Nat.factorial N : ZMod q) * (mask j * s j) := by
        rw [hrec]
        ring

private theorem shamirLWECombine_eq {n_lwe q k N : ℕ} [Fact q.Prime]
    (hkn : k < N) (hnq : N < q)
    (r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Fin n_lwe → ZMod q) (S : Finset (Fin N)) (hS : k + 1 ≤ S.card)
    (ct : LWECiphertext n_lwe q) (e_sm : Fin N → Negacyclic ℤ 1) :
    shamirLWECombine N S ct (fun i => shamirLWEPartial N ct
        (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs ((e_sm i).coeffs 0)) =
      ((Nat.factorial N ^ 2 : ℕ) : ZMod q) * ct.phase s -
        ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) * ((e_sm i).coeffs 0 : ZMod q) := by
  have hrec := sum_lagrangeInt_mul_share_dot hkn hnq r s S hS ct.mask
  unfold shamirLWECombine shamirLWEPartial LWECiphertext.phase
  simp only [mul_add, Finset.sum_add_distrib]
  have hmul : ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) *
      ((Nat.factorial N : ZMod q) *
        (ct.mask ⬝ᵥ (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs)) =
      ((Nat.factorial N ^ 2 : ℕ) : ZMod q) * (ct.mask ⬝ᵥ s) := by
    calc _ = (Nat.factorial N : ZMod q) * ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) *
            (ct.mask ⬝ᵥ (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ((Nat.factorial N ^ 2 : ℕ) : ZMod q) * (ct.mask ⬝ᵥ s) := by
          rw [hrec]
          push_cast
          ring
  rw [hmul]
  ring

/-- Real flooded `(k + 1)`-of-`N` Shamir threshold TFHE decryption: draws independent uniform
smudging noises from `polyUniformPMF 1 B_sm`, combines `S` via `shamirLWECombine` of
`shamirLWEPartial`, and pairs the combined residue modulo `q` with corrupt coins on `C ∩ S`. -/
@[expose] noncomputable def tfheShamirDecPMF {n_lwe q N : ℕ} (S C : Finset (Fin N)) (B_sm : ℕ)
    (shares : Fin N → Fin n_lwe → ZMod q) (ct : LWECiphertext n_lwe q) :
    PMF (ZMod q × ((i : ↥(C ∩ S)) → ℤ)) :=
  (piFintype fun _ : Fin N => polyUniformPMF 1 B_sm).map fun e_sm =>
    (shamirLWECombine N S ct fun i => shamirLWEPartial N ct (shares i) ((e_sm i).coeffs 0),
      fun i => (e_sm i.val).coeffs 0)

/-- Ideal plaintext-only flooded Shamir threshold TFHE decryption independent of shares and
ciphertext error. -/
@[expose] noncomputable def tfheShamirIdealDecPMF (p q : ℕ) {N : ℕ} (S C : Finset (Fin N))
    (B_sm : ℕ) (m : ZMod p) : PMF (ZMod q × ((i : ↥(C ∩ S)) → ℤ)) :=
  (piFintype fun _ : Fin N => polyUniformPMF 1 B_sm).map fun e_sm =>
    (((Nat.factorial N ^ 2 : ℕ) : ZMod q) * ((m.val * (q / p) : ℕ) : ZMod q) -
        ∑ i ∈ S, (ThresholdRSA.lagrangeInt N S i : ZMod q) * ((e_sm i).coeffs 0 : ZMod q),
      fun i => (e_sm i.val).coeffs 0)

private theorem intCast_mul_coeffs_one {R : Type*} [CommRing R] (z : ℤ) (p : Negacyclic R 1) :
    ((z : Negacyclic R 1) * p).coeffs 0 = (z : R) * p.coeffs 0 := by
  have hnat (n : ℕ) : (n : Negacyclic R 1).coeffs 0 = (n : R) := by
    induction n with
    | zero => simp [Negacyclic.coeffs_zero]
    | succ n ih => simp [Nat.cast_succ, Negacyclic.coeffs_add, Negacyclic.coeffs_one, ih]
  have hz : (z : Negacyclic R 1).coeffs 0 = (z : R) := by
    cases z with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
      simpa only [Int.cast_natCast] using hnat n
    | negSucc n =>
      simpa only [Int.cast_negSucc, Negacyclic.coeffs_neg, Pi.neg_apply, Nat.cast_add,
        Nat.cast_one] using congrArg Neg.neg (hnat (n + 1))
  simp [Negacyclic.coeffs_mul, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, hz]

/-- Exact threshold TFHE plaintext recovery for every output supported by `tfheShamirDecPMF`,
reusing `shamirBfvDecrypt_correct` at `d = 1`. -/
theorem tfheShamirDecPMF_exact {n_lwe p q k N B_e B_sm : ℕ} [Fact q.Prime] [NeZero p]
    (hkn : k < N) (hnq : N < q) (hcop : Nat.Coprime (Nat.factorial N) p)
    (r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Fin n_lwe → ZMod q) (S C : Finset (Fin N)) (hS : k + 1 ≤ S.card)
    (ct : LWECiphertext n_lwe q) (m : ZMod p) (e : ℤ)
    (hphase : ct.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (B_e : ℤ))
    (hq : 2 * (p * (Nat.factorial N ^ 2 * B_e + S.card * Nat.factorial N ^ 2 * B_sm) +
      (q % p) * (Nat.factorial N ^ 2 * (p - 1))) < q)
    {comb : ZMod q} {coins : (i : ↥(C ∩ S)) → ℤ}
    (hy : (comb, coins) ∈ (tfheShamirDecPMF S C B_sm
      (fun i => (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs) ct).support) :
    shamirTFHEDecrypt p hcop comb = m := by
  supp_cases hy [tfheShamirDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  let r0 : Fin 1 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 0
  let ct1 : Ciphertext 1 q := ⟨0, Negacyclic.ofCoeffs fun _ => ct.phase s⟩
  let m1 : Negacyclic (ZMod p) 1 := Negacyclic.ofCoeffs fun _ => m
  let e1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => e
  have hph1 : ct1.phase 0 = castPoly ((BFV.delta q p : ℤ) • BFV.plainLift m1 + e1) := by
    ext j
    fin_cases j
    simp only [ct1, m1, e1, Ciphertext.phase, mul_zero, sub_zero, Negacyclic.coeffs_ofCoeffs,
      hphase, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift,
      BFV.delta, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_comm m.val]
  have hbfv := shamirBfvDecrypt_correct hkn hnq hcop r0 0 S hS ct1 m1 e1 e_sm hph1
    (fun j => by
      fin_cases j
      simpa [e1] using he)
    (fun i _ l => (mem_support_polyUniformPMF 1 B_sm (e_sm i)).mp
      ((mem_support_piFintype_iff _ _).mp hsm i) l) hq
  have hval := congrArg (fun poly => poly.coeffs 0) hbfv
  have hcomb1 : (shamirCombine S ct1 fun i =>
      shamirPartial N 1 ct1 (shamirShare hkn hnq r0 0 i) (e_sm i)).coeffs 0 = comb := by
    rw [shamirCombine_scaled_eq 1 hkn hnq r0 0 S hS ct1 e_sm, ← hcomb,
      shamirLWECombine_eq hkn hnq r s S hS ct e_sm]
    simp only [ct1, Ciphertext.phase, mul_zero, sub_zero, one_smul, Negacyclic.coeffs_sub,
      Negacyclic.coeffs_sum, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      zsmul_eq_mul, intCast_mul_coeffs_one, Int.cast_sum, Int.cast_mul, Int.cast_id,
      smul_eq_mul]
  simpa only [shamirBfvDecrypt, shamirTFHEDecrypt, BFV.decrypt, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_ofCoeffs, Ciphertext.phase, mul_zero, sub_zero,
    hcomb1, m1] using hval

/-- Single-honest-party Shamir TFHE flooding: for any honest participant `h ∈ S \ C`, shifting only
`e_sm h` absorbs `(N!) ^ 2 * e` exactly with `CloseTo` distance
`|lagrangeQuot N S h| * B_e / (2 * B_sm + 1)` (independent of `d`, `n_lwe`, and depth, with no
wrap-around guard). -/
theorem closeTo_tfheShamirDec_ideal {n_lwe p q k N B_e B_sm : ℕ} [Fact q.Prime]
    (hkn : k < N) (hnq : N < q)
    (r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Fin n_lwe → ZMod q) (S C : Finset (Fin N)) (hS : k + 1 ≤ S.card)
    (h : Fin N) (hhS : h ∈ S) (hhC : h ∉ C)
    (ct : LWECiphertext n_lwe q) (m : ZMod p) (e : ℤ)
    (hphase : ct.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (B_e : ℤ)) :
    CloseTo (tfheShamirDecPMF S C B_sm
        (fun i => (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs) ct)
      (tfheShamirIdealDecPMF p q S C B_sm m)
      ((((lagrangeQuot N S h).natAbs * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) := by
  have hbase := closeTo_shamirFlood_of_eq (B_sm := B_sm) S C h hhS hhC 1
    (Negacyclic.ofCoeffs fun _ : Fin 1 => ((m.val * (q / p) : ℕ) : ℤ))
    (Negacyclic.ofCoeffs fun _ : Fin 1 => e)
    (fun l => by
      fin_cases l
      simpa using he)
    (fun e_sm => shamirLWECombine N S ct fun i => shamirLWEPartial N ct
      (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs ((e_sm i).coeffs 0))
    (fun poly => (castPoly (q := q) poly).coeffs 0)
    fun e_sm _ => by
      rw [shamirLWECombine_eq hkn hnq r s S hS ct e_sm, hphase]
      simp only [one_smul, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
        Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply, zsmul_eq_mul, intCast_mul_coeffs_one, Int.cast_sub, Int.cast_sum,
        Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_pow]
      push_cast
      ring
  have hmapped := hbase.map fun x : ZMod q × ((i : ↥(C ∩ S)) → Negacyclic ℤ 1) =>
    (x.1, fun i => (x.2 i).coeffs 0)
  have hm_cast : (((↑(N.factorial ^ 2) : Negacyclic ℤ 1) *
      Negacyclic.ofCoeffs fun _ : Fin 1 => ((m.val * (q / p) : ℕ) : ℤ)).coeffs 0 : ZMod q) =
      ((N.factorial ^ 2 : ℕ) : ZMod q) * ((m.val * (q / p) : ℕ) : ZMod q) := by
    rw [show (↑(N.factorial ^ 2) : Negacyclic ℤ 1) = ((N.factorial ^ 2 : ℕ) : ℤ) by simp,
      intCast_mul_coeffs_one]
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [show ((((lagrangeQuot N S h).natAbs * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0∞) =
      (((((lagrangeQuot N S h).natAbs * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.coe_div (by positivity)]]
  simpa only [tfheShamirDecPMF, tfheShamirIdealDecPMF, PMF.map_comp, Function.comp_def, one_mul,
    one_smul, Negacyclic.coeffs_sub, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
    Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Negacyclic.coeffs_mapPoly,
    Int.coe_castRingHom, Negacyclic.coeffs_ofCoeffs, zsmul_eq_mul, intCast_mul_coeffs_one,
    Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_id,
    smul_eq_mul, hm_cast] using hmapped

/-! ### 2. Arbitrary-Depth Full-Domain Shamir TFHE `IND-CPA^D` Scheme -/

/-- Computable full-domain torus lookup table lifting arbitrary `g : ZMod p → ZMod p` without
any `IsNegacyclicLUT` restriction or `p ∣ 2 * d` divisibility assumption. -/
@[expose] def fullTorusLUT (d q p : ℕ) (g : ZMod p → ZMod p) (x : ZMod (2 * d)) : ZMod q :=
  (((g (ZMod.modulusSwitch p x)).val * (q / p) : ℕ) : ZMod q)

private theorem modulusSwitch_lweModSwitch_eq_of_budget {n_lwe d q p B_in : ℕ}
    [NeZero d] [NeZero p] (hq : 0 < q) (s_in : Fin n_lwe → Bool) (ct : LWECiphertext n_lwe q)
    (m : ZMod p) (e_in : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m.val * (q / p) : ℕ) : ZMod q) + (e_in : ZMod q))
    (he : |e_in| ≤ (B_in : ℤ))
    (hflat : p * (1 + n_lwe) * q + 4 * d * (p * B_in + (p - 1) * (q % p)) < 2 * d * q) :
    ZMod.modulusSwitch p ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)) = m := by
  let μ_q : ℤ := ((m.val * (q / p) : ℕ) : ℤ) + e_in
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (q' := 2 * d) hq s_in ct μ_q
    (by simpa only [μ_q, Int.cast_add, Int.cast_natCast] using hph)
  have h1 : |2 * (q : ℤ) * μ_ms - 4 * d * μ_q| ≤ q * (1 + n_lwe) := by
    have ⟨hq0, hw⟩ : (0 : ℚ) < q ∧ (BitString.weight s_in : ℚ) ≤ n_lwe :=
      ⟨Nat.cast_pos.mpr hq, Nat.cast_le.mpr (BitString.weight_le_length _)⟩
    have hmul : (q : ℚ) * ((2 * d : ℚ) / q * μ_q) = 2 * d * μ_q :=
      (mul_assoc (q : ℚ) _ _).symm.trans (by rw [mul_div_cancel₀ _ hq0.ne'])
    rw [Nat.cast_mul, Nat.cast_ofNat] at hms_bd
    have ⟨hl, hr⟩ := abs_le.mp hms_bd
    exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ :
      |2 * (q : ℚ) * μ_ms - 4 * d * μ_q| ≤ q * (1 + n_lwe))
  have hid : (q : ℤ) * (2 * p * μ_ms - 4 * d * m.val) =
      (p : ℤ) * (2 * q * μ_ms - 4 * d * μ_q) + 4 * d * ((p : ℤ) * e_in - m.val * (q % p : ℕ)) := by
    have hrem : (p : ℤ) * (q / p : ℕ) = q - (q % p : ℕ) :=
      eq_sub_of_add_eq (by exact_mod_cast Nat.div_add_mod q p)
    simp only [μ_q, Nat.cast_mul]
    linear_combination 4 * (d : ℤ) * m.val * hrem
  have hmv : (m.val : ℤ) ≤ (p - 1 : ℕ) := Int.ofNat_le.mpr (Nat.le_pred_of_lt m.val_lt)
  have h2 : |(p : ℤ) * e_in - m.val * (q % p : ℕ)| ≤ (p : ℤ) * B_in + (p - 1 : ℕ) * (q % p : ℕ) :=
    (abs_sub _ _).trans (by simp only [abs_mul, Int.abs_natCast]
                            gcongr)
  have ⟨hbl, hbr⟩ := abs_lt.mp (show |2 * (p : ℤ) * μ_ms - 4 * d * m.val| < 2 * d by
    have hfl : (p : ℤ) * (1 + n_lwe) * q + 4 * d * ((p : ℤ) * B_in + (p - 1 : ℕ) * (q % p : ℕ)) <
        2 * d * q := by exact_mod_cast hflat
    have ha := abs_add_le ((p : ℤ) * (2 * q * μ_ms - 4 * d * μ_q))
      (4 * d * ((p : ℤ) * e_in - m.val * (q % p : ℕ)))
    rw [← hid, abs_mul, abs_mul, abs_mul, abs_of_pos (Int.natCast_pos.mpr hq), Int.abs_natCast,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * d)] at ha
    nlinarith [Int.natCast_pos.mpr hq])
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (NeZero.pos d)
  rw [hms_ph, ZMod.modulusSwitch_intCast (Nat.mul_ne_zero two_ne_zero (NeZero.ne d)),
    ZMod.round_scale_eq_div (Nat.mul_pos two_pos (NeZero.pos d)), Nat.cast_mul, Nat.cast_ofNat,
    show 2 * (p : ℤ) * μ_ms + 2 * d =
      (2 * p * μ_ms - 4 * d * m.val + 2 * d) + (2 * (2 * d)) * m.val by ring,
    Int.add_mul_ediv_left _ _ (by linarith), Int.ediv_eq_zero_of_lt (by linarith) (by linarith),
    zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Public parameters of the arbitrary-depth `(k + 1)`-of-`N` Shamir threshold full-domain TFHE
scheme over `LWECiphertext n_lwe q` with plaintext modulus `p` and bootstrapping ring dimension
`d`. No upper bound on `smudgeBd` is baked into the parameter record, so threshold-necessity
bounds quantify over arbitrary `smudgeBd : ℕ`. -/
structure ShamirTFHEParams (d p q k N n_lwe : ℕ) where
  /-- Positivity of the bootstrapping ring dimension `d`. -/
  hd : 0 < d
  /-- Positivity of the plaintext modulus `p`. -/
  hp : 0 < p
  /-- Odd ciphertext modulus required by `fullDomainPBS`. -/
  hq_odd : Odd q
  /-- Threshold below the number of parties. -/
  hkn : k < N
  /-- Evaluation points `1, …, N` are nonzero modulo `q`. -/
  hnq : N < q
  /-- Coprimality `Nat.Coprime N! p` for inverting `(N!) ^ 2` (and `N!`) modulo `p`. -/
  hcop : Nat.Coprime (Nat.factorial N) p
  /-- Gadget base exponent for bootstrapping keys. -/
  bBr : ℕ
  /-- Gadget digit count for bootstrapping keys. -/
  ℓBr : ℕ
  /-- Gadget base exponent for LWE key-switching keys. -/
  bKs : ℕ
  /-- Gadget digit count for LWE key-switching keys. -/
  ℓKs : ℕ
  /-- Gadget base exponent for PFKS keys. -/
  bPf : ℕ
  /-- Gadget digit count for PFKS keys. -/
  ℓPf : ℕ
  /-- Gadget base exponent for circuit-bootstrapped RGSW outputs. -/
  bOut : ℕ
  /-- Gadget digit count for circuit-bootstrapped RGSW outputs. -/
  ℓOut : ℕ
  /-- Bootstrapping gadget completeness. -/
  q_le_br : q ≤ 2 ^ (ℓBr * bBr)
  /-- LWE key-switching gadget completeness. -/
  q_le_ks : q ≤ 2 ^ (ℓKs * bKs)
  /-- PFKS gadget completeness. -/
  q_le_pf : q ≤ 2 ^ (ℓPf * bPf)
  /-- Output RGSW gadget completeness. -/
  q_le_out : q ≤ 2 ^ (ℓOut * bOut)
  /-- Qualified participating decryption set. -/
  S : Finset (Fin N)
  /-- The participating set is qualified. -/
  hS : k + 1 ≤ S.card
  /-- Coefficientwise `ℓ_∞` bound on the RLWE secret `S`. -/
  secretSBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on bootstrapping-key errors. -/
  brBd : ℕ
  /-- `ℓ_∞` bound on LWE key-switching-key errors. -/
  ksBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on PFKS errors. -/
  pfBd : ℕ
  /-- `ℓ_∞` bound on fresh encryption errors. -/
  freshErrBd : ℕ
  /-- Per-party uniform box smudging radius. -/
  smudgeBd : ℕ
  /-- Quarter-modulus sign-bit margin required by `fullDomainPBS`. -/
  signMargin :
    d * (4 * TFHE.pbsNoiseBound n_lwe d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
      q * (1 + n_lwe) < d * q
  /-- Full-domain flatness budget covering `bootUnary`, `bootAdd`, and `bootSub` inputs. -/
  pbsFlatBudget :
    p * (1 + n_lwe) * q +
      4 * d * (p * (2 * max freshErrBd
        (fullDomainPBSNoiseBound n_lwe d bBr ℓBr brBd secretSBd bKs ℓKs ksBd
          bPf ℓPf pfBd bOut ℓOut) + q % p) + (p - 1) * (q % p)) < 2 * d * q

/-- Input-independent worst-case output noise bound of `fullDomainPBS` under `P`. -/
@[expose] def ShamirTFHEParams.pbsNoiseBound {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) : ℕ :=
  fullDomainPBSNoiseBound n_lwe d P.bBr P.ℓBr P.brBd P.secretSBd P.bKs P.ℓKs P.ksBd
    P.bPf P.ℓPf P.pfBd P.bOut P.ℓOut

/-- Depth-independent ciphertext error clamp `max P.freshErrBd P.pbsNoiseBound`. -/
@[expose] def ShamirTFHEParams.maxErrBd {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) : ℕ :=
  max P.freshErrBd P.pbsNoiseBound

/-- Public key view exposed to corrupt coalition `C`: corrupt Shamir shares of
`binarySecret q s_in`, the circuit-bootstrapping key `cbk`, and the LWE key-switching key `ksk`. -/
structure ShamirTFHEPublicKey {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) where
  /-- Coordinatewise Shamir shares held by the corrupt coalition `C`. -/
  corruptShares : (i : C) → Fin n_lwe → ZMod q
  /-- Circuit-bootstrapping evaluation key. -/
  cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf
  /-- LWE key-switching key mapping `S.coeffs` back to `binarySecret q s_in`. -/
  ksk : LWEKeySwitchKey d n_lwe q P.ℓKs

/-- Dealer secret key for `tfheShamirScheme`: binary LWE secret `sIn` and Shamir randomness `r`. -/
structure ShamirTFHESecretKey {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) where
  /-- Binary LWE secret key. -/
  sIn : Fin n_lwe → Bool
  /-- Coordinatewise degree-`≤ k` Shamir polynomial randomness. -/
  r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq)

/-- Homomorphic operations supported at arbitrary depth by `tfheShamirScheme` (functionally
complete over any odd `p` via `const`, `bootUnary`, `bootAdd`, and `bootSub`). -/
inductive ShamirTFHEOp (p : ℕ) : Type
  /-- Public constant ciphertext with zero error. -/
  | const (c : ZMod p)
  /-- Full-domain bootstrapped unary gate `g : ZMod p → ZMod p`. -/
  | bootUnary (g : ZMod p → ZMod p)
  /-- Full-domain bootstrapped modular addition. -/
  | bootAdd
  /-- Full-domain bootstrapped modular subtraction. -/
  | bootSub

/-- Plaintext semantics of `ShamirTFHEOp` on `Option`-wrapped `ZMod p` messages. -/
@[expose] def tfheShamirEvalPlain (p : ℕ) (op : ShamirTFHEOp p)
    (inputs : List (Option (ZMod p))) : Option (ZMod p) :=
  match op, inputs with
  | .const c, [] => some c
  | .bootUnary g, [some m] => some (g m)
  | .bootAdd, [some m₁, some m₂] => some (m₁ + m₂)
  | .bootSub, [some m₁, some m₂] => some (m₁ - m₂)
  | _, _ => none

/-- Homomorphic ciphertext evaluation for `ShamirTFHEOp`, materializing every bootstrapped output
via `materializeLWECt` to prevent closure stacking across arbitrary depth. -/
@[expose] def tfheShamirEvalCt {d p q k N n_lwe : ℕ} {C : Finset (Fin N)}
    (P : ShamirTFHEParams d p q k N n_lwe) (pk : ShamirTFHEPublicKey P C)
    (op : ShamirTFHEOp p) (inputs : List (Option (LWECiphertext n_lwe q))) :
    Option (LWECiphertext n_lwe q) :=
  haveI : NeZero d := ⟨P.hd.ne'⟩
  match op, inputs with
  | .const c, [] => some ⟨0, ((c.val * (q / p) : ℕ) : ZMod q)⟩
  | .bootUnary g, [some ct] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut pk.cbk pk.ksk
        (fullTorusLUT d q p g) ct))
  | .bootAdd, [some ct₁, some ct₂] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut pk.cbk pk.ksk
        (fullTorusLUT d q p id) (ct₁ + ct₂)))
  | .bootSub, [some ct₁, some ct₂] =>
      some (materializeLWECt (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut pk.cbk pk.ksk
        (fullTorusLUT d q p id) (ct₁ - ct₂)))
  | _, _ => none

/-- Arbitrary-depth `(k + 1)`-of-`N` Shamir threshold full-domain TFHE `ApproxHEScheme` for
corrupt coalition `C`. -/
@[expose] noncomputable def tfheShamirScheme {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ)) :
    ApproxHEScheme (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (ShamirTFHEPublicKey P C) (ShamirTFHESecretKey P) (ShamirTFHEOp p)
      (Option (ZMod q × ((i : ↥(C ∩ P.S)) → ℤ))) :=
  haveI : NeZero q := ⟨P.hq_odd.pos.ne'⟩
  { keyGen := (PMF.uniformOfFintype (Fin n_lwe → Bool)).bind fun s_in =>
      sRLWELaw.bind fun S =>
      (PMF.uniformOfFintype
        (Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams P.hkn P.hnq))).bind fun r =>
      (circuitBootKeyLaw P.bBr P.bPf (castPoly S) s_in bkErrLaw
        pfksMaskErrLaw pfksBodyErrLaw).bind fun cbk =>
      (lweKskLaw P.bKs (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
        ⟨⟨fun i => (shamirShare P.hkn P.hnq r
            (Negacyclic.ofCoeffs (binarySecret q s_in)) i.val).coeffs, cbk, ksk⟩, ⟨s_in, r⟩⟩
    enc _ sk msg :=
      match msg with
      | none => PMF.pure none
      | some m => (PMF.uniformOfFintype (Fin n_lwe → ZMod q)).bind fun a =>
          encErrLaw.map fun (e : ℤ) =>
            some (lweEncrypt (binarySecret q sk.sIn) a
              (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q)))
    evalPlain := tfheShamirEvalPlain p
    evalCt := tfheShamirEvalCt P
    dec sk ct :=
      match ct with
      | none => PMF.pure none
      | some lct =>
          (tfheShamirDecPMF P.S C P.smudgeBd
            (fun i => (shamirShare P.hkn P.hnq sk.r
              (Negacyclic.ofCoeffs (binarySecret q sk.sIn)) i).coeffs) lct).map some }

/-- Plaintext-only ideal decryption simulator for `tfheShamirScheme`. -/
@[expose] noncomputable def tfheShamirIdealDec {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N))
    (_pk : ShamirTFHEPublicKey P C) (msg : Option (ZMod p)) :
    PMF (Option (ZMod q × ((i : ↥(C ∩ P.S)) → ℤ))) :=
  match msg with
  | none => PMF.pure none
  | some m => (tfheShamirIdealDecPMF p q P.S C P.smudgeBd m).map some

/-- Well-formedness and `ℓ_∞` error-bound invariant for `cbk` and `ksk` under `sIn`. -/
@[expose] def ValidShamirTFHEKeys {d p q k N n_lwe : ℕ} {C : Finset (Fin N)}
    (P : ShamirTFHEParams d p q k N n_lwe) (pk : ShamirTFHEPublicKey P C)
    (sIn : Fin n_lwe → Bool) : Prop :=
  ∃ (S : Negacyclic ℤ d)
    (e_br0 e_br1 : Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin P.ℓPf → Negacyclic ℤ d)
    (eb0 eb1 : Fin P.ℓPf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin P.ℓKs → ℤ),
    (∀ r : Fin d, |S.coeffs r| ≤ P.secretSBd) ∧
    IsCircuitBootKey P.bBr P.bPf sIn (castPoly S) pk.cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
    (∀ i j r, |(e_br0 i j).coeffs r| ≤ P.brBd) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ P.brBd) ∧
    (∀ i j r, |(em0 i j).coeffs r| ≤ P.pfBd) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ P.pfBd) ∧
    (∀ i j r, |(em1 i j).coeffs r| ≤ P.pfBd) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ P.pfBd) ∧
    IsLWEKeySwitchKey P.bKs (binarySecret q sIn) (castPoly S).coeffs pk.ksk e_ksk ∧
    (∀ j r, |e_ksk j r| ≤ P.ksBd)

/-- Depth-independent phase-error invariant pairing an optional `ZMod p` plaintext with an optional
LWE ciphertext whose error magnitude is at most `P.maxErrBd`. -/
@[expose] def ValidShamirTFHEPair {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) (sIn : Fin n_lwe → Bool)
    (msg : Option (ZMod p)) (ct : Option (LWECiphertext n_lwe q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some m, some lct =>
      ∃ e : ℤ, lct.phase (binarySecret q sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
        |e| ≤ (P.maxErrBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem phase_fullDomainPBS_step {d p q k N n_lwe : ℕ} {C : Finset (Fin N)}
    [NeZero d] (P : ShamirTFHEParams d p q k N n_lwe) {pk : ShamirTFHEPublicKey P C}
    {sIn : Fin n_lwe → Bool} (hpk : ValidShamirTFHEKeys P pk sIn)
    (g : ZMod p → ZMod p) (ct : LWECiphertext n_lwe q) (m : ZMod p) (e_in : ℤ)
    (hph : ct.phase (binarySecret q sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e_in : ZMod q))
    (he : |e_in| ≤ (2 * P.maxErrBd + q % p : ℕ)) :
    ValidShamirTFHEPair P sIn (some (g m)) (some (materializeLWECt
      (fullDomainPBS P.bBr P.bKs P.bPf P.bOut P.ℓOut pk.cbk pk.ksk
        (fullTorusLUT d q p g) ct))) := by
  have : NeZero p := ⟨P.hp.ne'⟩
  obtain ⟨S, eb0', eb1', em0, em1, eb0, eb1, ek, hS, hcbk, h0, h1, hm0, hb0, hm1, hb1, hk, hks⟩ :=
    hpk
  have hmgn := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left (BitString.weight_le_length sIn) 1)) _) P.signMargin
  obtain ⟨e_out, hph_out, hbd_out⟩ := fullDomainPBS_phase P.bBr P.bKs P.bPf P.bOut P.ℓOut
    P.brBd P.secretSBd P.ksBd P.pfBd P.hq_odd P.q_le_br P.q_le_ks P.q_le_pf P.q_le_out sIn S hS
    pk.cbk eb0' eb1' em0 em1 eb0 eb1 hcbk h0 h1 hm0 hb0 hm1 hb1 pk.ksk ek hk hks
    (fullTorusLUT d q p g) ct hmgn
  exact ⟨e_out, by simpa only [materializeLWECt_eq, fullTorusLUT,
      modulusSwitch_lweModSwitch_eq_of_budget P.hq_odd.pos sIn ct m e_in hph he P.pbsFlatBudget]
      using hph_out, hbd_out.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

private theorem add_sub_phase_wrap {n_lwe p q B : ℕ} [NeZero p]
    (s : Fin n_lwe → ZMod q) (c₁ c₂ : LWECiphertext n_lwe q) (m₁ m₂ : ZMod p) (e₁ e₂ : ℤ)
    (h1 : c₁.phase s = ((m₁.val * (q / p) : ℕ) : ZMod q) + (e₁ : ZMod q))
    (h2 : c₂.phase s = ((m₂.val * (q / p) : ℕ) : ZMod q) + (e₂ : ZMod q))
    (he₁ : |e₁| ≤ B) (he₂ : |e₂| ≤ B) :
    (∃ e : ℤ, (c₁ + c₂).phase s = (((m₁ + m₂).val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
      |e| ≤ (2 * B + q % p : ℕ)) ∧
    (∃ e : ℤ, (c₁ - c₂).phase s = (((m₁ - m₂).val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
      |e| ≤ (2 * B + q % p : ℕ)) := by
  have hdiv : (p : ZMod q) * (q / p : ℕ) = -((q % p : ℕ) : ZMod q) := eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using
      congrArg (fun n : ℕ => (n : ZMod q)) (Nat.div_add_mod q p))
  have hmod (a b : ZMod p) : ∃ k : ℤ, |k| ≤ 1 ∧ (a.val : ℤ) + b.val = (a + b).val + k * p :=
    ⟨((a.val + b.val) / p : ℕ),
      by exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith [a.val_lt, b.val_lt])),
      by rw [ZMod.val_add]
         exact_mod_cast (Nat.div_add_mod' (a.val + b.val) p).symm.trans (add_comm _ _)⟩
  have hz (m : ZMod p) (c : LWECiphertext n_lwe q) (k e₀ : ℤ) (hk : |k| ≤ 1) (he₀ : |e₀| ≤ 2 * B)
      (h : c.phase s = ((((m.val : ℤ) + k * p) * (q / p : ℕ) : ℤ) : ZMod q) + (e₀ : ZMod q)) :
      ∃ e : ℤ, c.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) ∧
        |e| ≤ (2 * B + q % p : ℕ) := ⟨e₀ - k * (q % p : ℕ),
      by rw [h]
         simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
         linear_combination (k : ZMod q) * hdiv,
      by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
         nlinarith [abs_sub e₀ (k * (q % p : ℕ)), abs_mul k (q % p : ℕ), Int.abs_natCast (q % p)]⟩
  obtain ⟨k₁, hk₁, hm₁⟩ := hmod m₁ m₂
  obtain ⟨k₂, hk₂, hm₂⟩ := hmod (m₁ - m₂) m₂
  rw [sub_add_cancel] at hm₂
  exact ⟨hz (m₁ + m₂) (c₁ + c₂) k₁ (e₁ + e₂) hk₁ ((abs_add_le e₁ e₂).trans (by linarith)) (by
      rw [LWECiphertext.phase_add, h1, h2]
      simp only [← hm₁, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring),
    hz (m₁ - m₂) (c₁ - c₂) (-k₂) (e₁ - e₂) (by simpa only [abs_neg] using hk₂)
      ((abs_sub e₁ e₂).trans (by linarith)) (by
        rw [LWECiphertext.phase_sub, h1, h2, ← show (m₁.val : ℤ) - m₂.val =
          (m₁ - m₂).val + -k₂ * p by linarith]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        ring)⟩

/-- Depth-independent preservation of `ValidShamirTFHEPair` across every `ShamirTFHEOp p`
(`const`, `bootUnary g`, `bootAdd`, and `bootSub`). -/
theorem validShamirTFHEPair_eval {d p q k N n_lwe : ℕ} {C : Finset (Fin N)}
    (P : ShamirTFHEParams d p q k N n_lwe) {pk : ShamirTFHEPublicKey P C}
    {sIn : Fin n_lwe → Bool} (hpk : ValidShamirTFHEKeys P pk sIn)
    (op : ShamirTFHEOp p) (ms : List (Option (ZMod p)))
    (cts : List (Option (LWECiphertext n_lwe q)))
    (h : List.Forall₂ (ValidShamirTFHEPair P sIn) ms cts) :
    ValidShamirTFHEPair P sIn (tfheShamirEvalPlain p op ms) (tfheShamirEvalCt P pk op cts) := by
  have : NeZero d := ⟨P.hd.ne'⟩
  have : NeZero p := ⟨P.hp.ne'⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> try trivial
    exact ⟨0, by simp [LWECiphertext.phase], Int.natCast_nonneg _⟩
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    cases op <;> try trivial
    exact h1.elim fun e ⟨hp, hb⟩ => phase_fullDomainPBS_step P hpk _ _ _ e hp (hb.trans (by omega))
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    obtain ⟨e₁, hph₁, he₁⟩ := h1
    obtain ⟨e₂, hph₂, he₂⟩ := h2
    have hwrap := add_sub_phase_wrap (binarySecret q sIn) _ _ _ _ e₁ e₂ hph₁ hph₂ he₁ he₂
    cases op <;> try trivial
    · exact hwrap.1.elim fun e ⟨hph, hb⟩ => phase_fullDomainPBS_step P hpk id _ _ e hph hb
    · exact hwrap.2.elim fun e ⟨hph, hb⟩ => phase_fullDomainPBS_step P hpk id _ _ e hph hb
  · cases op <;> simp only [tfheShamirEvalPlain, tfheShamirEvalCt, ValidShamirTFHEPair]

/-- Paired exact decryption and single-honest-party statistical simulation for
`tfheShamirScheme.dec`. -/
theorem tfheShamirScheme_dec_exact_and_closeTo_ideal {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (pk : ShamirTFHEPublicKey P C) (sk : ShamirTFHESecretKey P)
    (m : ZMod p) (lct : LWECiphertext n_lwe q) (e : ℤ)
    (hph : lct.phase (binarySecret q sk.sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (P.maxErrBd : ℤ))
    (hdec : 2 * (p * (Nat.factorial N ^ 2 * P.maxErrBd +
      P.S.card * Nat.factorial N ^ 2 * P.smudgeBd) +
      (q % p) * (Nat.factorial N ^ 2 * (p - 1))) < q) :
    (∀ out ∈ ((tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
        kskErrLaw).dec sk (some lct)).support,
      ∃ comb coins, out = some (comb, coins) ∧ shamirTFHEDecrypt p P.hcop comb = m) ∧
    (∀ h ∈ P.S, h ∉ C →
      CloseTo ((tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
          kskErrLaw).dec sk (some lct))
        (tfheShamirIdealDec P C pk (some m))
        ((((lagrangeQuot N P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
          (2 * P.smudgeBd + 1 : ℝ≥0))) := by
  have : NeZero p := ⟨P.hp.ne'⟩
  refine ⟨fun out hout => ?_, fun h hhS hhC => ?_⟩
  · dsimp only [tfheShamirScheme] at hout
    supp_cases hout with ⟨⟨comb, coins⟩, hy, rfl⟩
    exact ⟨comb, coins, rfl, tfheShamirDecPMF_exact P.hkn P.hnq P.hcop sk.r
      (binarySecret q sk.sIn) P.S C P.hS lct m e hph he hdec hy⟩
  · exact (closeTo_tfheShamirDec_ideal P.hkn P.hnq sk.r (binarySecret q sk.sIn) P.S C P.hS h
      hhS hhC lct m e hph he).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `tfheShamirScheme` with honest
participant `h ∈ P.S \ C`, independent of circuit depth, `d`, and `n_lwe`. -/
theorem indCPADAdvantage_tfheShamirScheme_le {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) (h : Fin N)
    (hhS : h ∈ P.S) (hhC : h ∉ C)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hS : ∀ S ∈ sRLWELaw.support, ∀ r : Fin d, |S.coeffs r| ≤ P.secretSBd)
    (hfresh : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpm : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hpb : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (ShamirTFHEPublicKey P C) (ShamirTFHEOp p) (Option (ZMod q × ((i : ↥(C ∩ P.S)) → ℤ))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw) A ≤
      indCPADSimAdvantage (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw) (tfheShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          ((((lagrangeQuot N P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
            (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  indCPADAdvantage_option_le
    (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw)
    (tfheShamirIdealDec P C) (fun pk sk => ValidShamirTFHEKeys P pk sk.sIn)
    (fun sk => ValidShamirTFHEPair P sk.sIn) (fun _ => P.maxErrBd)
    (lagrangeQuot N P.S h).natAbs P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun kp hkp => by
      dsimp only [tfheShamirScheme] at hkp
      supp_cases hkp with ⟨s_in, S, hSm, r, cbk, hcbkm, ksk, hkskm, rfl⟩
      simp only [circuitBootKeyLaw, bkLaw, rgswVecLaw, pfksKeyLaw, Bind.bind, Pure.pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype,
        true_and] at hcbkm
      obtain ⟨_, ⟨a_br0, a_br1, err_br, hbr, rfl⟩,
        _, ⟨a_m0, a_b0, err_m, hpmm, rfl⟩,
        _, ⟨a_m1, a_b1, err_b, hpbm, rfl⟩, rfl⟩ := hcbkm
      dsimp only [lweKskLaw] at hkskm
      supp_cases hkskm with ⟨a_ks, err_ks, hksm, rfl⟩
      have hbr_s := hbk err_br hbr
      have hpm_s := hpm err_m hpmm
      have hpb_s := hpb err_b hpbm
      exact ⟨S, err_br.1, err_br.2, err_m.1, err_b.1, err_m.2, err_b.2, err_ks, hS S hSm,
        ⟨fun i => isRGSW_rgswEncrypt P.bBr (castPoly S) (if s_in i then 1 else 0)
            (a_br0 i) (a_br1 i) (err_br.1 i) (err_br.2 i),
          ⟨fun i => isKSK_kskEncrypt _ _ _ (a_m0 i) (err_m.1 i),
            isKSK_kskEncrypt _ _ _ a_b0 err_m.2⟩,
          ⟨fun i => isKSK_kskEncrypt _ _ _ (a_m1 i) (err_b.1 i),
            isKSK_kskEncrypt _ _ _ a_b1 err_b.2⟩⟩,
        fun i j r => (hbr_s i j r).1, fun i j r => (hbr_s i j r).2,
        hpm_s.1, hpm_s.2, hpb_s.1, hpb_s.2,
        fun j r => by
          simpa only [lweEncrypt, LWECiphertext.phase] using
            (phase_lweEncrypt (binarySecret q s_in) (a_ks j r)
              (2 ^ (r.val * P.bKs) * (castPoly S).coeffs j + (err_ks j r : ZMod q))),
        hks err_ks hksm⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ m _ _ hct => by
      simp only [tfheShamirScheme, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hct
      obtain ⟨a, -, e, he, rfl⟩ := hct
      exact ⟨e, phase_lweEncrypt _ _ _, (hfresh e he).trans (Int.ofNat_le.mpr (le_max_left _ _))⟩)
    (fun _ _ op ms cts hpk h => validShamirTFHEPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk m ct _ hvp => by
      obtain ⟨e, hph, he⟩ := hvp
      have hclose := (closeTo_tfheShamirDec_ideal (B_sm := P.smudgeBd) P.hkn P.hnq sk.r
        (binarySecret q sk.sIn) P.S C P.hS h hhS hhC ct m e hph he).map some
      dsimp only [tfheShamirScheme, tfheShamirIdealDec]
      change CloseTo _ _ ((((lagrangeQuot N P.S h).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
        (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)
      rw [ENNReal.coe_div (by positivity)]
      simpa only [ENNReal.coe_natCast, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat,
        ENNReal.coe_one] using hclose)
    (fun _ => le_rfl) A hq

/-- Pivot-free `(N!) ^ 2` corollary of `indCPADAdvantage_tfheShamirScheme_le` whenever
`¬ P.S ⊆ C`. -/
theorem indCPADAdvantage_tfheShamirScheme_le_factorial_sq {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) (hSC : ¬ P.S ⊆ C)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hS : ∀ S ∈ sRLWELaw.support, ∀ r : Fin d, |S.coeffs r| ≤ P.secretSBd)
    (hfresh : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpm : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hpb : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (ShamirTFHEPublicKey P C) (ShamirTFHEOp p) (Option (ZMod q × ((i : ↥(C ∩ P.S)) → ℤ))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw) A ≤
      indCPADSimAdvantage (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw) (tfheShamirIdealDec P C) A +
        2 * (q_D : ℝ≥0) *
          (((Nat.factorial N ^ 2 * P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  obtain ⟨h, hh⟩ := Finset.sdiff_nonempty.mpr hSC
  obtain ⟨hhS, hhC⟩ := Finset.mem_sdiff.mp hh
  have hle : (lagrangeQuot N P.S h).natAbs * P.maxErrBd ≤ Nat.factorial N ^ 2 * P.maxErrBd := by
    simpa only [one_mul] using lagrangeQuot_coeff_bound_le (d := 1) P.S h
  exact (indCPADAdvantage_tfheShamirScheme_le P C h hhS hhC sRLWELaw encErrLaw bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw kskErrLaw hS hfresh hbk hpm hpb hks A hq).trans
    (add_le_add_right (mul_le_mul_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hle) zero_le) _) _)

/-! ### 3. Qualified-Coalition Threshold-Necessity Bound -/

/-- `0`-decryption-query distinguisher for a qualified corrupt coalition `C`: reconstructs
`N! • binarySecret q s_in` from `pk.corruptShares`, queries `Enc(some m₀, some m₁)`, applies
`(N!)⁻¹ * ZMod.modulusSwitch p` to the `N!`-scaled phase, and checks equality with `m₁`. -/
@[expose] def tfheShamirQualifiedDistinguisher {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) (m₀ m₁ : ZMod p) :
    INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (ShamirTFHEPublicKey P C) (ShamirTFHEOp p) (Option (ZMod q × ((i : ↥(C ∩ P.S)) → ℤ))) :=
  fun pk => do
    let ct ← ProbOracleComp.query (INDCPADQuery.enc (some m₀) (some m₁))
    return match ct with
      | some c =>
          let s_rec : Fin n_lwe → ZMod q := fun j =>
            ∑ i : C, (ThresholdRSA.lagrangeInt N C i.val : ZMod q) * pk.corruptShares i j
          let ph := (Nat.factorial N : ZMod q) * c.body - c.mask ⬝ᵥ s_rec
          let dec := (((ZMod.unitOfCoprime (Nat.factorial N) P.hcop)⁻¹ : (ZMod p)ˣ) : ZMod p) *
            ZMod.modulusSwitch p ph
          decide (dec = m₁)
      | none => false

/-- `tfheShamirQualifiedDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_tfheShamirQualifiedDistinguisher {d p q k N n_lwe : ℕ}
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) (m₀ m₁ : ZMod p) :
    DecQueryBounded (tfheShamirQualifiedDistinguisher P C m₀ m₁) 0 := fun _ => by
  unfold tfheShamirQualifiedDistinguisher
  simpa only [decQueryCost_enc, add_zero] using
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem dot_lagrangeInt_share_eq {n_lwe q k N : ℕ} [Fact q.Prime]
    (hkn : k < N) (hnq : N < q)
    (r : Fin n_lwe → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Fin n_lwe → ZMod q) (C : Finset (Fin N)) (hC : k + 1 ≤ C.card)
    (a : Fin n_lwe → ZMod q) :
    a ⬝ᵥ (fun j => ∑ i : C, (ThresholdRSA.lagrangeInt N C i.val : ZMod q) *
        (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i.val).coeffs j) =
      (Nat.factorial N : ZMod q) * (a ⬝ᵥ s) := by
  rw [← sum_lagrangeInt_mul_share_dot hkn hnq r s C hC a]
  trans ∑ j, ∑ i ∈ C, (ThresholdRSA.lagrangeInt N C i : ZMod q) * (a j *
      (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs j)
  · exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum, Finset.sum_coe_sort C (fun i => a j *
        ((ThresholdRSA.lagrangeInt N C i : ZMod q) *
          (shamirShare hkn hnq r (Negacyclic.ofCoeffs s) i).coeffs j))]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp only [dotProduct, Finset.mul_sum]

/-- Qualified-coalition threshold-necessity bound: when `k + 1 ≤ C.card` and `m₀ ≠ m₁`,
`tfheShamirQualifiedDistinguisher` wins `IND-CPA^D` against `tfheShamirScheme` with exact
advantage `1` in `0` decryption queries for arbitrary `P.smudgeBd : ℕ`. -/
theorem indCPADAdvantage_tfheShamir_qualified_eq_one {d p q k N n_lwe : ℕ} [Fact q.Prime]
    (P : ShamirTFHEParams d p q k N n_lwe) (C : Finset (Fin N)) (hC : k + 1 ≤ C.card)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hfresh : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ))
    (hfresh_dec : 2 * Nat.factorial N * (p * P.freshErrBd + (p - 1) * (q % p)) < q)
    (m₀ m₁ : ZMod p) (hne : m₀ ≠ m₁) :
    indCPADAdvantage (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw) (tfheShamirQualifiedDistinguisher P C m₀ m₁) = 1 := by
  have : NeZero p := ⟨P.hp.ne'⟩
  have hreal (b : Bool) :
      indCPADRealGame (tfheShamirScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw) b (tfheShamirQualifiedDistinguisher P C m₀ m₁) = PMF.pure b := by
    let m := if b then m₁ else m₀
    unfold indCPADRealGame tfheShamirQualifiedDistinguisher
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle,
      show (if b then some m₁ else some m₀) = some m by cases b <;> rfl,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_).trans
      (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [tfheShamirScheme] at hkp hct
    supp_cases hkp with ⟨s_in, S, _, r, cbk, _, ksk, _, rfl⟩
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
      exists_prop] at hct
    obtain ⟨a, -, e, he, rfl⟩ := hct
    have hph : (Nat.factorial N : ZMod q) * (lweEncrypt (binarySecret q s_in) a
        (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))).body - a ⬝ᵥ (fun j => ∑ i : C,
          (ThresholdRSA.lagrangeInt N C i.val : ZMod q) * (shamirShare P.hkn P.hnq r
            (Negacyclic.ofCoeffs (binarySecret q s_in)) i.val).coeffs j) =
        ((((q / p : ℕ) : ℤ) * (Nat.factorial N * m.val : ℕ) +
          (Nat.factorial N : ℤ) * e : ℤ) : ZMod q) := by
      rw [dot_lagrangeInt_share_eq P.hkn P.hnq r (binarySecret q s_in) C hC a, ← mul_sub,
        show (lweEncrypt (binarySecret q s_in) a
          (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))).body - a ⬝ᵥ binarySecret q s_in =
          (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q)) from phase_lweEncrypt _ a _]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring
    have hms := ZMod.modulusSwitch_scale_add_eq (Q := q) (q := p)
      (B_M := Nat.factorial N * (p - 1)) (B_e := Nat.factorial N * P.freshErrBd)
      (M := (Nat.factorial N * m.val : ℕ)) (e := (Nat.factorial N : ℤ) * e)
      (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (ZMod.val_lt m)))
      (by simpa only [abs_mul, Int.abs_natCast, Nat.cast_mul] using
        mul_le_mul_of_nonneg_left (hfresh e he) (Int.natCast_nonneg _))
      (by linarith [show 2 * (p * (Nat.factorial N * P.freshErrBd) +
          (q % p) * (Nat.factorial N * (p - 1))) =
          2 * Nat.factorial N * (p * P.freshErrBd + (p - 1) * (q % p)) by ring])
    refine congrArg PMF.pure ?_
    change decide (_ * ZMod.modulusSwitch p ((Nat.factorial N : ZMod q) * _ - a ⬝ᵥ _) = m₁) = b
    rw [hph, hms, show (((Nat.factorial N * m.val : ℕ) : ℤ) : ZMod p) =
        (Nat.factorial N : ZMod p) * m by simp [Nat.cast_mul], ← mul_assoc,
      show (((ZMod.unitOfCoprime (Nat.factorial N) P.hcop)⁻¹ : (ZMod p)ˣ) : ZMod p) *
        (Nat.factorial N : ZMod p) = 1 from by
          exact_mod_cast (ZMod.unitOfCoprime (Nat.factorial N) P.hcop).inv_val, one_mul]
    cases b <;> simp [m, hne]
  rw [indCPADAdvantage, hreal false, hreal true]
  simp [Game.advantage, Game.succProbability]

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem witTFHEPrime : Nat.Prime 2147483647 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨7, 3, [2, 3]⟩, ⟨11, 2, [2, 5]⟩,
      ⟨31, 3, [2, 3, 5]⟩, ⟨151, 6, [2, 3, 5, 5]⟩, ⟨331, 3, [2, 3, 5, 11]⟩,
      ⟨2147483647, 7, [2, 3, 3, 7, 11, 31, 151, 331]⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

private def shamirTFHEWitParams (B_sm : ℕ) : ShamirTFHEParams 6 3 2147483647 1 2 1 where
  hd := by norm_num
  hp := by norm_num
  hq_odd := ⟨1073741823, by norm_num⟩
  hkn := by norm_num
  hnq := by norm_num
  hcop := by norm_num [Nat.factorial]
  bBr := 1
  ℓBr := 31
  bKs := 1
  ℓKs := 31
  bPf := 1
  ℓPf := 31
  bOut := 1
  ℓOut := 31
  q_le_br := by norm_num
  q_le_ks := by norm_num
  q_le_pf := by norm_num
  q_le_out := by norm_num
  S := {0, 1}
  hS := by decide
  secretSBd := 1
  brBd := 1
  ksBd := 1
  pfBd := 1
  freshErrBd := 1
  smudgeBd := B_sm
  signMargin := by
    norm_num [TFHE.pbsNoiseBound]
  pbsFlatBudget := by
    norm_num [fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound]

private noncomputable def witTFHECoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map fun b => if b then 1 else -1

private theorem witTFHECoin_supp {e : ℤ} (he : e ∈ witTFHECoin.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases b <;> decide

private noncomputable def witTFHEBkLaw :=
  bkErrLawOfCoeff (n := 1) (d := 6) (ℓ := 31) (fun b : Bool => if b then 1 else -1)
    fun _ _ => PMF.uniformOfFintype Bool

private noncomputable def witTFHEPfksLaw :=
  pfksErrLawOfCoeff (n := 6) (d := 6) (ℓ := 31) (fun b : Bool => if b then 1 else -1)
    fun _ => PMF.uniformOfFintype Bool

private noncomputable def witTFHEKskLaw : PMF (Fin 6 → Fin 31 → ℤ) :=
  (PMF.pi fun _ : Fin 6 × Fin 31 => PMF.uniformOfFintype Bool).map
    fun ω j r => if ω (j, r) then 1 else -1

private theorem witTFHEBk_supp {err} (herr : err ∈ witTFHEBkLaw.support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  intro i j r
  exact ⟨by cases h : ω i ⟨false, j, r⟩ <;> simp [rgswErrPoly₀, h],
    by cases h : ω i ⟨true, j, r⟩ <;> simp [rgswErrPoly₁, h]⟩

private theorem witTFHEPfks_supp {err} (herr : err ∈ witTFHEPfksLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact ⟨fun i j r => by cases h : ω (i.castSucc, j, r) <;> simp [h],
    fun j r => by
      change |if ω (Fin.last 6, j, r) then (1 : ℤ) else -1| ≤ 1
      cases h : ω (Fin.last 6, j, r) <;> simp⟩

private theorem witTFHEKsk_supp {err} (herr : err ∈ witTFHEKskLaw.support) :
    ∀ j r, |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact fun j r => by cases h : ω (j, r) <;> simp [h]

-- Witness W1a: 2-party (`N = 2, k = 1, C = {0}, S = {0, 1}, p = 3, d = 6, n_lwe = 1`, Mersenne
-- prime `q = 2 ^ 31 - 1`, `b = 1, ℓ = 31`, `B = 1`, `B_sm = 10 ^ 7`) with fair `±1` coin noise,
-- verifying the exact decoding budget, `1`-query slack `< 1 / 20`, and `indCPADAdvantage` bound.
private example
    (A : INDCPADAdversary (Option (ZMod 3)) (Option (LWECiphertext 1 2147483647))
      (ShamirTFHEPublicKey (shamirTFHEWitParams 10000000) {0}) (ShamirTFHEOp 3)
      (Option (ZMod 2147483647 ×
        ((i : ↥(({0} : Finset (Fin 2)) ∩ (shamirTFHEWitParams 10000000).S)) → ℤ))))
    (hA : DecQueryBounded A 1) :
    letI : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
    let P := shamirTFHEWitParams 10000000
    let sLaw := polyUniformPMF 6 1
    let sch := tfheShamirScheme P {0} sLaw witTFHECoin witTFHEBkLaw witTFHEPfksLaw witTFHEPfksLaw
      witTFHEKskLaw
    2 * (3 * (Nat.factorial 2 ^ 2 * P.maxErrBd +
        P.S.card * Nat.factorial 2 ^ 2 * P.smudgeBd) +
        (2147483647 % 3) * (Nat.factorial 2 ^ 2 * (3 - 1))) < 2147483647 ∧
    indCPADAdvantage sch A ≤
      indCPADSimAdvantage sch (tfheShamirIdealDec P {0}) A +
        2 * ((1 : ℕ) : ℝ≥0) * ((((lagrangeQuot 2 P.S 1).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
          (2 * P.smudgeBd + 1 : ℝ≥0)) ∧
    2 * ((1 : ℕ) : ℝ≥0) * ((((lagrangeQuot 2 P.S 1).natAbs * P.maxErrBd : ℕ) : ℝ≥0) /
      (2 * P.smudgeBd + 1 : ℝ≥0)) < 1 / 20 := by
  have : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
  intro P sLaw sch
  have hq_val : (lagrangeQuot 2 ({0, 1} : Finset (Fin 2)) 1).natAbs = 2 := by decide
  refine ⟨by norm_num [P, shamirTFHEWitParams, ShamirTFHEParams.maxErrBd,
        ShamirTFHEParams.pbsNoiseBound, fullDomainPBSNoiseBound, circuitBootNoiseBound,
        TFHE.pbsNoiseBound, Nat.factorial],
    indCPADAdvantage_tfheShamirScheme_le P {0} 1 (by decide) (by decide) sLaw witTFHECoin
      witTFHEBkLaw witTFHEPfksLaw witTFHEPfksLaw witTFHEKskLaw
      (fun S hS => (mem_support_polyUniformPMF 6 1 S).mp hS)
      (fun _ => witTFHECoin_supp) (fun _ => witTFHEBk_supp)
      (fun _ => witTFHEPfks_supp) (fun _ => witTFHEPfks_supp) (fun _ => witTFHEKsk_supp) A hA,
    by norm_num [P, shamirTFHEWitParams, hq_val, ShamirTFHEParams.maxErrBd,
        ShamirTFHEParams.pbsNoiseBound, fullDomainPBSNoiseBound, circuitBootNoiseBound,
        TFHE.pbsNoiseBound]⟩

-- Witness W1b: Closed qualified-coalition witness (`C = {0, 1}, m₀ = 0, m₁ = 1`) proving exact
-- `indCPADAdvantage = 1` in `0` decryption queries for arbitrary `B_sm : ℕ`.
private example :
    letI : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
    ∀ B_sm : ℕ,
      let P := shamirTFHEWitParams B_sm
      let sLaw := polyUniformPMF 6 1
      let sch := tfheShamirScheme P {0, 1} sLaw witTFHECoin witTFHEBkLaw witTFHEPfksLaw
        witTFHEPfksLaw witTFHEKskLaw
      indCPADAdvantage sch (tfheShamirQualifiedDistinguisher P {0, 1} 0 1) = 1 := by
  have : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
  intro B_sm
  exact indCPADAdvantage_tfheShamir_qualified_eq_one (shamirTFHEWitParams B_sm) {0, 1} (by decide)
    (polyUniformPMF 6 1) witTFHECoin witTFHEBkLaw witTFHEPfksLaw witTFHEPfksLaw witTFHEKskLaw
    (fun _ => witTFHECoin_supp) (by norm_num [shamirTFHEWitParams, Nat.factorial]) 0 1 (by decide)

-- Witness W2: Closed boundary witness (`C = ∅`, `C ∩ S = ∅`, `q_D = 0`).
private example :
    letI : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
    let P := shamirTFHEWitParams 10000000
    let sLaw := polyUniformPMF 6 1
    let sch := tfheShamirScheme P ∅ sLaw witTFHECoin witTFHEBkLaw witTFHEPfksLaw witTFHEPfksLaw
      witTFHEKskLaw
    let A : INDCPADAdversary (Option (ZMod 3)) (Option (LWECiphertext 1 2147483647))
        (ShamirTFHEPublicKey P ∅) (ShamirTFHEOp 3)
        (Option (ZMod 2147483647 × ((i : ↥((∅ : Finset (Fin 2)) ∩ P.S)) → ℤ))) :=
      fun _ => pure true
    indCPADAdvantage sch A ≤ indCPADSimAdvantage sch (tfheShamirIdealDec P ∅) A + 0 := by
  have : Fact (Nat.Prime 2147483647) := ⟨witTFHEPrime⟩
  intro P sLaw sch A
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    indCPADAdvantage_tfheShamirScheme_le_factorial_sq P ∅ (by decide) sLaw witTFHECoin
      witTFHEBkLaw witTFHEPfksLaw witTFHEPfksLaw witTFHEKskLaw
      (fun S hS => (mem_support_polyUniformPMF 6 1 S).mp hS)
      (fun _ => witTFHECoin_supp) (fun _ => witTFHEBk_supp)
      (fun _ => witTFHEPfks_supp) (fun _ => witTFHEPfks_supp) (fun _ => witTFHEKsk_supp) A hq

end Cslib.Crypto.RLWE.ThresholdFHE
