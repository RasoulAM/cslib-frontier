/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMul
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedRadix
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Nat.OfDigits
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for TFHE Radix Multiplication and Signed Radix

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise`,
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMul`, and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedRadix`, defining probabilistic decoding-error
games, tail union bounds, independent sub-Gaussian specializations, and exact `= 1` limb-`0`
noise-shift failure sharpness for `k`-limb radix-`B` TFHE unsigned multiplication
(`tfheRadixMul`), unsigned maximum (`tfheRadixMax`), two's-complement signed addition with exact
overflow (`tfheSignedAdd`), and two's-complement signed strict comparison (`tfheSignedLt`)
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Decoding-error games (`tfheRadixMulDecodeErrorGame`, `tfheRadixMaxDecodeErrorGame`,
   `tfheSignedAddDecodeErrorGame`, `tfheSignedLtDecodeErrorGame`)**: sample binary LWE secret
   `s_in`, integer RLWE secret `S`, independent per-limb masks and error vectors `(a_A, e_A)` and
   `(a_B, e_B)`, circuit-bootstrapping key `cbk`, and key-switching key `ksk` when `k ≠ 0`. At
   `k = 0`, all four games return `pure false` with zero sampling.
2. **Union bounds and independent sub-Gaussian specializations**: reuse
   `toOuterMeasure_radixPairNoCin_le`, `radixSubgaussian_tails`, `validFDPBSKeys_of_parts`, and
   `encryptsLimb_of_lweEncrypt` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArithNoise.lean`, keeping every key,
   secret, operand, divisibility, parity, and margin hypothesis guarded by `k ≠ 0 →` and deriving
   the standard PBS
   margin from `hflat_margin` via `margin_of_flat_margin` whenever `2 ≤ B` (so `tfheRadixMul`
   and `tfheRadixMax` guard `hmargin` by `k ≠ 0 → B = 1 →`, and `tfheSignedAdd` and
   `tfheSignedLt` drop `hmargin` altogether).
3. **Exact `= 1` limb-`0` shift failure sharpness**: shifting limb `0` of `aErrLaw` by
   `((q / (2 * B) : ℕ) : ℤ)` increments the encoded operand by `1` with zero extra rounding noise,
   forcing decoding failure probability `1` (under sharp minimal flip conditions: `b ≠ 0` for
   `tfheRadixMul`, `b ≤ a` for `tfheRadixMax`, no extra condition for `tfheSignedAdd`, and sign
   comparison crossing for `tfheSignedLt`).

## Scope

* All upper bounds feed the deterministic guarantees of `tfheRadixMul_decode_correct`,
  `tfheRadixMax_decode_correct`, `tfheSignedAdd_decode_correct`, and `tfheSignedLt_decode_correct`
  with independent randomness conditional on `(s_in, S)`.
* `[NeZero d]` is required because these operations use `fullDomainPBS`; `[NeZero q]` stays on the
  games for uniform mask sampling, while `Odd q` and `B ∣ d` are guarded by `k ≠ 0 →`.
* At `k = 0`, every hypothesis drops and all four failure probabilities are `≤ 0`.
* **Zero-proxy convention.** Sub-Gaussian theorems impose no positivity hypothesis on variance
  proxies `σ_* : ℝ≥0`.
* All game definitions are `noncomputable`. Runtime certificates, variance-based noise bounds, and
  computational or circular security assumptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulDecodeErrorGame`: decoding-error game for `tfheRadixMul`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixMaxDecodeErrorGame`: decoding-error game for `tfheRadixMax`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedAddDecodeErrorGame`: decoding-error game for `tfheSignedAdd`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedLtDecodeErrorGame`: decoding-error game for `tfheSignedLt`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMulDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMulDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMulDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheRadixMul`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMaxDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMaxDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixMaxDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheRadixMax`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedAddDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedAddDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedAddDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheSignedAdd`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedLtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedLtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedLtDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheSignedLt`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Games -/

/-- Probabilistic decoding-error game for `tfheRadixMul`: returns `true` iff any of the `2 * k`
output limbs fails to match the canonical base-`B` digits of
`Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)` under `ZMod.modulusSwitch (2 * B)`.
At `k = 0`, returns `pure false` with no sampling. -/
@[expose] noncomputable def tfheRadixMulDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)
    let res := tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ∀ i : Fin (2 * k),
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Probabilistic decoding-error game for `tfheRadixMax`: returns `true` iff any output limb fails
to match the canonical base-`B` digits of
`max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b))` under
`ZMod.modulusSwitch (2 * B)`. At `k = 0`, returns `pure false` with no sampling. -/
@[expose] noncomputable def tfheRadixMaxDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b))
    let res := tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Probabilistic decoding-error game for `tfheSignedAdd`: returns `true` iff any output limb fails
to match `(Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)) % B ^ k` or the overflow
ciphertext fails to match the two's-complement overflow bit under `ZMod.modulusSwitch (2 * B)`.
At `k = 0`, returns `pure false` with no sampling. -/
@[expose] noncomputable def tfheSignedAddDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := (Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)) % B ^ k
    let sumZ := signedOfDigits B a + signedOfDigits B b
    let ovf : ℕ := if -((B ^ k : ℤ) / 2) ≤ sumZ ∧ sumZ < (B ^ k : ℤ) / 2 then 0 else 1
    let res := tfheSignedAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ((∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
          (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (ovf : ZMod (2 * B)))))

/-- Probabilistic decoding-error game for `tfheSignedLt`: returns `true` iff
`ZMod.modulusSwitch (2 * B)` fails to recover
`if signedOfDigits B a < signedOfDigits B b then 1 else 0`.
At `k = 0`, returns `pure false` with no sampling. -/
@[expose] noncomputable def tfheSignedLtDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
        Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let bit := if signedOfDigits B a < signedOfDigits B b then 1 else 0
    let ct := tfheSignedLt B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) ≠
      (bit : ZMod (2 * B))))

/-! ### 2. Shared Private Helpers -/

private theorem margin_of_flat_ge {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    {B M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ}
    (hB2 : 2 ≤ B) (hq_odd : Odd q) (hBd : B ∣ d)
    (hM : fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out ≤ M)
    (hflat : 2 * (2 * d * M + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * (1 + W) <
      q * (d / B)) :
    d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q :=
  margin_of_flat_margin (B_in := 0) hB2 hq_odd hBd
    (flatMargin_mono (by simpa only [mul_zero, zero_add] using hM) hflat)

private theorem margin_of_guard {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    {B M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ}
    (hB1 : 1 ≤ B) (hq_odd : Odd q) (hBd : B ∣ d)
    (hM : fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out ≤ M)
    (hmargin : B = 1 → d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hflat : 2 * (2 * d * M + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * (1 + W) <
      q * (d / B)) :
    d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q := by
  by_cases h1 : B = 1
  · exact hmargin h1
  · exact margin_of_flat_ge (by omega) hq_odd hBd hM hflat

private theorem flat_of_weight {n d q W M : ℕ} {B : ℕ} {s_in : Fin n → Bool}
    (hW : BitString.weight s_in ≤ W)
    (hflat : 2 * (2 * d * M + (2 * B - 1) * (d / B) * (q % (2 * B))) + q * (1 + W) <
      q * (d / B)) :
    2 * (2 * d * M + (2 * B - 1) * (d / B) * (q % (2 * B))) +
      q * (1 + BitString.weight s_in) < q * (d / B) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat

private theorem not_vecDecode_of_ofDigits_ne {B m N N' : ℕ} {out' : Fin m → ℕ}
    (hout' : ∀ i, out' i < B) (hval' : Nat.ofDigits B (List.ofFn out') = N')
    (hN_lt : N < B ^ m) (hne : N' ≠ N) :
    ¬ ∀ i : Fin m, (out' i : ZMod (2 * B)) = (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B)) :=
  fun hall => by
    cases m with
    | zero =>
      have h0 : N = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hN_lt
      exact hne (by simpa only [h0, List.ofFn_zero, Nat.ofDigits_nil] using hval'.symm)
    | succ m =>
      have hBpos : 0 < B := Nat.zero_lt_of_lt (hout' ⟨0, Nat.succ_pos m⟩)
      obtain ⟨t, ht, ht_val⟩ := Nat.exists_ofDigits_ofFn hN_lt
      have heq : out' = t := funext fun i => by
        by_contra hdiff
        have hti : t i = (N / B ^ i.val) % B := by
          rw [← ht_val]
          exact (Nat.ofDigits_ofFn_div_mod t ht i).symm
        exact (ZMod.natCast_eq_natCast_iff' (out' i) ((N / B ^ i.val) % B) (2 * B)).not.mpr (by
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (hout' i) (Nat.le_mul_of_pos_left _ two_pos)),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt (N / B ^ i.val) hBpos)
              (Nat.le_mul_of_pos_left _ two_pos))]
          omega) (hall i)
      exact hne (by rw [← hval', heq, ht_val])

private abbrev vecDecodeBad {n q m : ℕ} (B N : ℕ) (s_in : Fin n → Bool)
    (res : Vector (LWECiphertext n q) m) : Bool :=
  decide (¬ ∀ i : Fin m,
    ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
      (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B)))

private abbrev signedAddFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let N := (Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)) % B ^ k
  let sumZ := signedOfDigits B a + signedOfDigits B b
  let ovf : ℕ := if -((B ^ k : ℤ) / 2) ≤ sumZ ∧ sumZ < (B ^ k : ℤ) / 2 then 0 else 1
  let res := tfheSignedAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
  decide (¬ ((∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
    ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (ovf : ZMod (2 * B))))

private abbrev signedLtFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let bit := if signedOfDigits B a < signedOfDigits B b then 1 else 0
  let ct := tfheSignedLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
  decide (ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) ≠ (bit : ZMod (2 * B)))

private theorem ofDigits_signedAdd_eq_mod {B k : ℕ} {out a b : Fin k → ℕ}
    (hout_lt : ∀ i, out i < B)
    (hmod : signedOfDigits B out ≡ signedOfDigits B a + signedOfDigits B b [ZMOD (B ^ k : ℤ)]) :
    Nat.ofDigits B (List.ofFn out) =
      (Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)) % B ^ k := by
  have hmod_u := ((signedOfDigits_modEq_ofDigits B out).symm.trans hmod).trans
    ((signedOfDigits_modEq_ofDigits B a).add (signedOfDigits_modEq_ofDigits B b))
  have hmod_nat : Nat.ofDigits B (List.ofFn out) ≡
      Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) [MOD B ^ k] :=
    Int.natCast_modEq_iff.mp (by simpa only [Int.natCast_add, Int.natCast_pow] using hmod_u)
  rw [← Nat.mod_eq_of_lt (Nat.ofDigits_ofFn_lt out hout_lt)]
  exact hmod_nat

private theorem succProbability_radixPairGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : k ≠ 0 → ∀ s_in S a_A e_A a_B e_B cbk ksk,
      BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      (∀ i, |e_A i| ≤ (B_in : ℤ)) → (∀ i, |e_B i| ≤ (B_in : ℤ)) →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
        fun i => lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      fail s_in (mk a_A e_A a) (mk a_B e_B b) cbk ksk = false) :
    Game.succProbability (if k = 0 then pure false else do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_B ← bErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :
          Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (av i)
          (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
      pure (fail s_in (mk a_A e_A a) (mk a_B e_B b) cbk ksk)) ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    exact (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true} fail
      (hsIn hk) (hS hk) (hA hk) (hB_err hk) (hbk hk) (hpm hk) (hpb hk) (hks hk)
      fun s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk => by
        simpa only [Set.mem_singleton_iff, Bool.not_eq_true] using
          hgood hk s_in S a_A e_A a_B e_B cbk ksk hW hS'
            (not_not.mp he_A) (not_not.mp he_B) hcbk hksk).trans_eq
      (by simp only [ENNReal.coe_add])

private theorem radixSubgaussian_pair_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B_in B_br B_pf B_ks : ℕ)
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (g : Game) (δ_sIn δ_S : ℝ≥0)
    (hle : ∀ δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0,
      (k ≠ 0 → ((PMF.pi μ_A).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A) →
      (k ≠ 0 → ((PMF.pi μ_B).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B) →
      (k ≠ 0 → (bkErrLawOfCoeff val_bk μ_bk).toOuterMeasure
        {err | ¬ ∀ i j r,
          |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk) →
      (k ≠ 0 → (pfksErrLawOfCoeff val_pm μ_pm).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm) →
      (k ≠ 0 → (pfksErrLawOfCoeff val_pb μ_pb).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) →
      (k ≠ 0 → ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))).toOuterMeasure
        {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) →
      g.succProbability ≤
        if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk) :
    g.succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  have _ := (inferInstance : NeZero q)
  obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks
  refine (hle _ _ _ _ _ _ hA' hB' hbk' hpm' hpb' hks').trans_eq ?_
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  ring

/-! ### 3. Multiplication: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixMulDecodeErrorGame`: every key, secret, operand, divisibility,
and margin hypothesis is guarded by `k ≠ 0 →`, and `hmargin` is additionally guarded by
`B = 1 →` (derived from `hflat_margin` whenever `2 ≤ B`). -/
theorem succProbability_tfheRadixMulDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → B = 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (max B_in (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixMulDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine succProbability_radixPairGame_le B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks
    sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b
    δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk
    (fun s_in A B_ct cbk ksk =>
      vecDecodeBad B (Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) s_in
        (tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct))
    hsIn hS hA hB_err hbk hpm hpb hks fun hk s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B
      hcbk hksk => by
    have hB1 : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hm := margin_of_guard hB1 (hq_odd hk) (hBd hk) (Nat.le_add_left _ _)
      (hmargin hk) (hflat_margin hk)
    obtain ⟨out, hout_lt, hout_dec, hout_val⟩ :=
      tfheRadixMul_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk hm)
        (fun _ => flat_of_weight hW (hflat_margin hk)) _ _ a b ha_lt hb_lt
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
    simp only [vecDecodeBad, decide_eq_false_iff_not, not_not]
    exact fun i => (hout_dec i).trans (by rw [← hout_val, Nat.ofDigits_ofFn_div_mod out hout_lt i])

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixMulDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheRadixMulDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → B = 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (max B_in (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixMulDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  radixSubgaussian_pair_le (q := q) B_in B_br B_pf B_ks val_in μ_A μ_B σ_in val_bk μ_bk σ_bk
    val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks _ δ_sIn δ_S
      fun _ _ _ _ _ _ hA hB hbk hpm hpb hks =>
      succProbability_tfheRadixMulDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W B_S
        B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf
        hq_out hmargin hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS hA hB hbk hpm hpb hks

/-- Exact `= 1` failure of `tfheRadixMulDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < B`, and nonzero multiplier `b`). -/
theorem succProbability_tfheRadixMulDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hb_pos : ∃ j, 0 < b j)
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (max B_in (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixMulDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hmargin := margin_of_flat_ge
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)) hq_odd hBd
    (Nat.le_add_left _ _) hflat_margin
  unfold tfheRadixMulDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b
    (fun s_in A B_ct cbk ksk =>
      vecDecodeBad B (Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b)) s_in
        (tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct))
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  obtain ⟨out', hout'_lt, hout'_dec, hout'_val⟩ :=
    tfheRadixMul_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ => flat_of_weight hW hflat_margin)
      (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) a)
      (mk a_B e_B b) a' b ha'_lt hb_lt hA_enc
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  have ha'_val := Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := B) hk a
  obtain ⟨j, hj⟩ := hb_pos
  have hbj : 0 < Nat.ofDigits B (List.ofFn b) := by
    rw [Nat.ofDigits_ofFn_eq_sum]
    have hpos_term : 0 < b j * B ^ j.val :=
      Nat.mul_pos hj (pow_pos (Nat.zero_lt_of_lt (hb_lt j)) j.val)
    have hsum_ge := Finset.single_le_sum (f := fun i : Fin k => b i * B ^ i.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact lt_of_lt_of_le hpos_term hsum_ge
  have hN_lt : Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b) < B ^ (2 * k) := by
    have h := Nat.mul_lt_mul'' (Nat.ofDigits_ofFn_lt a ha_lt) (Nat.ofDigits_ofFn_lt b hb_lt)
    rwa [← pow_add, ← two_mul] at h
  have hne : Nat.ofDigits B (List.ofFn a') * Nat.ofDigits B (List.ofFn b) ≠
      Nat.ofDigits B (List.ofFn a) * Nat.ofDigits B (List.ofFn b) := by
    rw [ha'_val, Nat.add_mul, one_mul]
    omega
  simp only [vecDecodeBad, decide_eq_true_eq]
  exact fun hall => not_vecDecode_of_ofDigits_ne hout'_lt hout'_val hN_lt hne
    fun i => (hout'_dec i).symm.trans (hall i)

/-! ### 4. Maximum: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixMaxDecodeErrorGame`: every key, secret, operand, divisibility,
and margin hypothesis is guarded by `k ≠ 0 →`, and `hmargin` is additionally guarded by
`B = 1 →`. -/
theorem succProbability_tfheRadixMaxDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → B = 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * max (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixMaxDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine succProbability_radixPairGame_le B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks
    sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b
    δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk
    (fun s_in A B_ct cbk ksk =>
      vecDecodeBad B (max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b))) s_in
        (tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct))
    hsIn hS hA hB_err hbk hpm hpb hks fun hk s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B
      hcbk hksk => by
    have hB1 : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hm := margin_of_guard hB1 (hq_odd hk) (hBd hk)
      ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right _ _))
      (hmargin hk) (hflat_margin hk)
    obtain ⟨out, hout_lt, hout_dec, hout_val⟩ :=
      tfheRadixMax_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk hm)
        (fun _ => flat_of_weight hW (hflat_margin hk)) _ _ a b ha_lt hb_lt
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
    simp only [vecDecodeBad, decide_eq_false_iff_not, not_not]
    exact fun i => (hout_dec i).trans (by rw [← hout_val, Nat.ofDigits_ofFn_div_mod out hout_lt i])

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixMaxDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheRadixMaxDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : k ≠ 0 → B = 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * max (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixMaxDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  radixSubgaussian_pair_le (q := q) B_in B_br B_pf B_ks val_in μ_A μ_B σ_in val_bk μ_bk σ_bk
    val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks _ δ_sIn δ_S
      fun _ _ _ _ _ _ hA hB hbk hpm hpb hks =>
      succProbability_tfheRadixMaxDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W B_S
        B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf
        hq_out hmargin hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS hA hB hbk hpm hpb hks

/-- Exact `= 1` failure of `tfheRadixMaxDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < B`, and `ofDigits b ≤ ofDigits a`). -/
theorem succProbability_tfheRadixMaxDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hba : Nat.ofDigits B (List.ofFn b) ≤ Nat.ofDigits B (List.ofFn a))
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * max (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixMaxDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hmargin := margin_of_flat_ge
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)) hq_odd hBd
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right _ _)) hflat_margin
  unfold tfheRadixMaxDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  let fail s_in (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
      (ksk : LWEKeySwitchKey d n q ℓ_ks) :=
    vecDecodeBad B (max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b))) s_in
      (tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct)
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b fail ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp
    hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk _ hA_enc
  obtain ⟨out', hout'_lt, hout'_dec, hout'_val⟩ :=
    tfheRadixMax_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ => flat_of_weight hW hflat_margin) _ _ a' b ha'_lt hb_lt hA_enc
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  have ha'_val := Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := B) hk a
  have hN_lt : max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b)) < B ^ k := by
    rw [Nat.max_eq_left hba]
    exact Nat.ofDigits_ofFn_lt a ha_lt
  have hne : max (Nat.ofDigits B (List.ofFn a')) (Nat.ofDigits B (List.ofFn b)) ≠
      max (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b)) := by
    rw [ha'_val]
    omega
  simp only [fail, vecDecodeBad, decide_eq_true_eq]
  exact fun hall => not_vecDecode_of_ofDigits_ne hout'_lt hout'_val hN_lt hne
    fun i => (hout'_dec i).symm.trans (hall i)

/-! ### 5. Signed Addition: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheSignedAddDecodeErrorGame`: every key, secret, operand, parity,
divisibility, and flat-margin hypothesis is guarded by `k ≠ 0 →`, and the standard PBS margin is
derived automatically from `hEven` and `hflat_margin`. -/
theorem succProbability_tfheSignedAddDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
          b_out ℓ_out + max (2 * B_in)
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheSignedAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine succProbability_radixPairGame_le B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks
    sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b
    δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk (signedAddFail B b_br b_ks b_pf b_out ℓ_out a b)
    hsIn hS hA hB_err hbk hpm hpb hks fun hk s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B
      hcbk hksk => by
    have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩))
      (hEven hk)
    have hmargin := margin_of_flat_ge hB2 (hq_odd hk) (hBd hk) (Nat.le_add_right _ _)
      (hflat_margin hk)
    obtain ⟨out, ovf, hout_lt, hovf_lt, hout_dec, hovf_dec, hmod, hiff, _, _⟩ :=
      tfheSignedAdd_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hEven hk) (fun _ => hBd hk) s_in cbk ksk
        (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
          hW hS' hcbk hksk hmargin)
        (fun _ => flat_of_weight hW (hflat_margin hk)) _ _ a b ha_lt hb_lt
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
        (fun i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
    have hout_eq := ofDigits_signedAdd_eq_mod hout_lt hmod
    have hovf_eq : ovf =
        if -((B ^ k : ℤ) / 2) ≤ signedOfDigits B a + signedOfDigits B b ∧
          signedOfDigits B a + signedOfDigits B b < (B ^ k : ℤ) / 2 then 0 else 1 := by
      by_cases hr : -((B ^ k : ℤ) / 2) ≤ signedOfDigits B a + signedOfDigits B b ∧
          signedOfDigits B a + signedOfDigits B b < (B ^ k : ℤ) / 2
      · rw [ite_eq_left hr]
        have hne1 : ovf ≠ 1 := fun h1 => (hiff hk).mp h1 hr
        omega
      · rw [ite_eq_right hr]
        exact (hiff hk).mpr hr
    simp only [signedAddFail, decide_eq_false_iff_not, not_not]
    exact ⟨fun i => (hout_dec i).trans (by rw [← hout_eq, Nat.ofDigits_ofFn_div_mod out hout_lt i]),
      hovf_dec.trans (by rw [hovf_eq])⟩

/-- Independent sub-Gaussian specialization of `succProbability_tfheSignedAddDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheSignedAddDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
          b_out ℓ_out + max (2 * B_in)
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheSignedAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  radixSubgaussian_pair_le (q := q) B_in B_br B_pf B_ks val_in μ_A μ_B σ_in val_bk μ_bk σ_bk
    val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks _ δ_sIn δ_S
      fun _ _ _ _ _ _ hA hB hbk hpm hpb hks =>
      succProbability_tfheSignedAddDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W B_S
        B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hEven hBd hq_odd hq_br hq_ks
        hq_pf hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS hA hB hbk hpm hpb hks

/-- Exact `= 1` failure of `tfheSignedAddDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < B`, and `2 ∣ B`; no extra condition on `a, b`). -/
theorem succProbability_tfheSignedAddDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hEven : 2 ∣ B) (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
          b_out ℓ_out + max (2 * B_in)
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheSignedAddDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hB2 : 2 ≤ B := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)
  have hmargin := margin_of_flat_ge hB2 hq_odd hBd (Nat.le_add_right _ _) hflat_margin
  unfold tfheSignedAddDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b (signedAddFail B b_br b_ks b_pf b_out ℓ_out a b)
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk _ hA_enc
  obtain ⟨out', _, hout'_lt, _, hout'_dec, _, hmod', _, _, _⟩ :=
    tfheSignedAdd_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ => hEven) (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ => flat_of_weight hW hflat_margin) _ _ a' b ha'_lt hb_lt hA_enc
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  have hout'_eq := ofDigits_signedAdd_eq_mod hout'_lt hmod'
  have hpow_gt : 1 < B ^ k := one_lt_pow₀ (by omega : 1 < B) hk
  have ha'_val := Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := B) hk a
  have hne : (Nat.ofDigits B (List.ofFn a') + Nat.ofDigits B (List.ofFn b)) % B ^ k ≠
      (Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)) % B ^ k := fun heq => by
    set u := Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b)
    rw [ha'_val, show Nat.ofDigits B (List.ofFn a) + 1 + Nat.ofDigits B (List.ofFn b) = u + 1 by
      omega, Nat.add_mod, Nat.mod_eq_of_lt hpow_gt] at heq
    have hlt_u : u % B ^ k < B ^ k := Nat.mod_lt u (pow_pos (by omega) k)
    rcases Nat.lt_or_eq_of_le hlt_u with hlt | heq_b
    · rw [Nat.mod_eq_of_lt hlt] at heq
      omega
    · rw [Nat.succ_eq_add_one] at heq_b
      rw [heq_b, Nat.mod_self] at heq
      omega
  simp only [signedAddFail, decide_eq_true_eq]
  exact fun ⟨hs, _⟩ => not_vecDecode_of_ofDigits_ne hout'_lt hout'_eq
    (Nat.mod_lt _ (pow_pos (by omega) k)) hne fun i => (hout'_dec i).symm.trans (hs i)

/-! ### 6. Signed Comparison: Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheSignedLtDecodeErrorGame`: every key, secret, operand, parity,
divisibility, and flat-margin hypothesis is guarded by `k ≠ 0 →`, and the standard PBS margin is
derived automatically from `hEven` and `hflat_margin`. -/
theorem succProbability_tfheSignedLtDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheSignedLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine succProbability_radixPairGame_le B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks
    sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b
    δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk (signedLtFail B b_br b_ks b_pf b_out ℓ_out a b)
    hsIn hS hA hB_err hbk hpm hpb hks fun hk s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B
      hcbk hksk => by
    have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩))
      (hEven hk)
    have hmargin := margin_of_flat_ge hB2 (hq_odd hk) (hBd hk) (Nat.le_add_left _ _)
      (hflat_margin hk)
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
      fun i => lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    have hdec := tfheSignedLt_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ => hEven hk) (fun _ => hBd hk) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
        hW hS' hcbk hksk hmargin)
      (fun _ => flat_of_weight hW (hflat_margin hk)) (mk a_A e_A a) (mk a_B e_B b) a b ha_lt hb_lt
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
    simp only [signedLtFail, decide_eq_false_iff_not, not_not]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hdec

/-- Independent sub-Gaussian specialization of `succProbability_tfheSignedLtDecodeErrorGame_le`
with zero-proxy `σ_* : ℝ≥0`. -/
theorem succProbability_tfheSignedLtDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheSignedLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  radixSubgaussian_pair_le (q := q) B_in B_br B_pf B_ks val_in μ_A μ_B σ_in val_bk μ_bk σ_bk
    val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks _ δ_sIn δ_S
      fun _ _ _ _ _ _ hA hB hbk hpm hpb hks =>
      succProbability_tfheSignedLtDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W B_S
        B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hEven hBd hq_odd hq_br hq_ks
        hq_pf hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS hA hB hbk hpm hpb hks

/-- Exact `= 1` failure of `tfheSignedLtDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` when `a 0 + 1 < B`, `2 ∣ B`, and incrementing limb `0` crosses the signed
strict comparison boundary. -/
theorem succProbability_tfheSignedLtDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hflip : decide (signedOfDigits B a < signedOfDigits B b) ≠
      decide (signedOfDigits B (Function.update a ⟨0, Nat.pos_of_ne_zero hk⟩
          (a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1)) < signedOfDigits B b))
    (hEven : 2 ∣ B) (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (2 * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheSignedLtDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hB2 : 2 ≤ B := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 _) ha0)
  have hmargin := margin_of_flat_ge hB2 hq_odd hBd (Nat.le_add_left _ _) hflat_margin
  unfold tfheSignedLtDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b (signedLtFail B b_br b_ks b_pf b_out ℓ_out a b)
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  have hdec := tfheSignedLt_decode_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (fun _ => hEven) (fun _ => hBd) s_in cbk ksk
    (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
    (fun _ => flat_of_weight hW hflat_margin)
    (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) a)
    (mk a_B e_B b) a' b ha'_lt hb_lt hA_enc
    (fun i => encryptsLimb_of_lweEncrypt
      (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  simp only [signedLtFail, decide_eq_true_eq]
  rw [hdec]
  by_cases h1 : signedOfDigits B a < signedOfDigits B b
  · have h2 : ¬ signedOfDigits B a' < signedOfDigits B b := fun h2 => hflip <| by
      change decide (signedOfDigits B a < signedOfDigits B b) =
        decide (signedOfDigits B a' < signedOfDigits B b)
      simp only [h1, h2, decide_true]
    rw [ite_eq_left h1, ite_eq_right h2]
    simpa only [Nat.cast_zero, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' 0 1 (2 * B)).not.mpr (by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        decide)
  · have h2 : signedOfDigits B a' < signedOfDigits B b := by_contra fun h2 => hflip <| by
      change decide (signedOfDigits B a < signedOfDigits B b) =
        decide (signedOfDigits B a' < signedOfDigits B b)
      simp only [h1, h2, decide_false]
    rw [ite_eq_right h1, ite_eq_left h2]
    simpa only [Nat.cast_zero, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' 1 0 (2 * B)).not.mpr (by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        decide)

/-! ### 7. Boundary Witness (`k = 0`) -/

-- W2: Boundary `k = 0` witness at even modulus `q = 4`, non-divisible `d = 3`, `B = 0`, and
-- arbitrary unbounded secret/error/key laws: all four games have failure probability `≤ 0`.
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 3))
    (aErrLaw bErrLaw : PMF (Fin 0 → ℤ))
    (bkErrLaw : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 3) × (Fin 2 → Fin 1 → Negacyclic ℤ 3)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin 3 → Fin 1 → Negacyclic ℤ 3) × (Fin 1 → Negacyclic ℤ 3)))
    (kskErrLaw : PMF (Fin 3 → Fin 1 → ℤ)) :
    (tfheRadixMulDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤ 0 ∧
    (tfheRadixMaxDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤ 0 ∧
    (tfheSignedAddDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤ 0 ∧
    (tfheSignedLtDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤ 0 :=
  ⟨by simpa only [↓reduceIte] using
      succProbability_tfheRadixMulDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        0 0 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h),
   by simpa only [↓reduceIte] using
      succProbability_tfheRadixMaxDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        0 0 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h),
   by simpa only [↓reduceIte] using
      succProbability_tfheSignedAddDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        0 0 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h),
   by simpa only [↓reduceIte] using
      succProbability_tfheSignedLtDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw bErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        0 0 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h)⟩

end Cslib.Crypto.RLWE.TFHE
