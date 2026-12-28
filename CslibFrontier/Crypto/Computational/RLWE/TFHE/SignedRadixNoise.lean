/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedRadix
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.OfDigits
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Signed TFHE Radix Operations

Companion to `CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedRadix.lean`, defining
probabilistic decoding-error games, tail union bounds, independent sub-Gaussian specializations,
and exact `= 1` unit-limb shift failure sharpness for the four signed radix-`B` operations not
covered by `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixMulNoise.lean` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Sign-bit extraction (`tfheSignedSignBitDecodeErrorGame`)**: short-circuits strictly at
   `k = 0`; tests `ZMod.modulusSwitch (2 * B)` against `if signedOfDigits B a < 0 then 1 else 0`,
   with exact `= 1` failure when incrementing the MSB limb crosses `B / 2`. Because
   `tfheSignedSignBit` reads only the MSB limb `A ⟨k - 1, _⟩`, all three sign-bit theorems constrain
   only the MSB coordinate of `aErrLaw` / `μ_A` (yielding a `k`-independent sub-Gaussian `A`-tail).
2. **Two's-complement negation (`tfheSignedNegDecodeErrorGame`)**: short-circuits strictly at
   `k = 0`; tests limb-wise decoding against
   `(B ^ k - Nat.ofDigits B (List.ofFn a) % B ^ k) % B ^ k`
   (including self-negation at `-(B ^ k / 2)`), with exact `= 1` failure under a limb-`0` shift
   (requiring only `2 ≤ B` on `_le`/`_le_of_subgaussian`, and no `2 ≤ B`/`2 ∣ B` premise on
   `_shift_eq_one`).
3. **Two's-complement subtraction with exact overflow (`tfheSignedSubDecodeErrorGame`)**:
   short-circuits strictly at `k = 0`; tests both limb-wise decoding of
   `(B ^ k + ofDigits B a % B ^ k - ofDigits B b % B ^ k) % B ^ k` and the overflow indicator
   `ovf ∈ {0, 1}` against `-(B ^ k / 2) ≤ diffZ < B ^ k / 2` (for `k ≠ 0`, `ovf = 0` at `k = 0`),
   with exact `= 1` failure under a limb-`0` shift on `aErrLaw` (via `tfheRadixSub_correct` on the
   output limbs alone, dropping `2 ∣ B` and using the tighter `2 * B_in + B_fd` flat margin).
4. **Sign extension (`tfheSignedExtendDecodeErrorGame`)**: rejects invalid narrowing widths
   `k' < k` unconditionally (`pure true`, `succProbability = 1`) so sign-destroying truncation
   cannot pass with zero error; for `k ≤ k'`, short-circuits strictly at `k' = 0` (`k = 0`) and
   executes `tfheSignedExtend` honestly for `0 < k'` (including `0 < k = k'`, where input noise
   `e_A` can still break decoding). Tests limb-wise decoding against the canonical sign-extended
   digits; PBS key/margin/tail hypotheses (with `2 ∣ B`) are guarded on `k ≠ 0 → k < k' →`, while
   `e_A` noise tail is guarded on `k ≠ 0 → q ≠ 1 →` (since `k ≤ k'`, and `q = 1` is only reachable
   at `k' = k, B = 1` where `ZMod 1` is trivial), and `k' = k` uses only the input decoding budget
   `2 * (2 * B * B_in + (B - 1) * (q % (2 * B))) < q`.

## Scope

* All upper bounds feed the deterministic guarantees of `tfheSignedSub_correct`,
  `tfheRadixSub_correct`, `tfheRadixSub_correct_asym`, and `encryptsLimb_fullDomainPBS` with
  independent randomness conditional on `(s_in, S)`, reusing `toOuterMeasure_radixPairNoCin_le`,
  `radixSubgaussian_tails`, `succProbability_radixPairErrorGame_shift_eq_one`,
  `ofDigits_eq_of_decode_eq`, `margin_of_flat_margin`, `validFDPBSKeys_of_parts`, and
  `encryptsLimb_of_lweEncrypt` from
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArithNoise.lean`.
* `[NeZero d]` is required because these operations use `fullDomainPBS`; `[NeZero q]` stays on the
  games for uniform mask sampling, while `Odd q`, `B ∣ d`, decomposition bounds, and flat-bucket
  margins are guarded sharply on `k ≠ 0 →` (and `k < k' →` for `tfheSignedExtend`). Parity `2 ∣ B`
  is needed only where `signedOfDigits` sign interpretation enters (`tfheSignedSignBit`,
  `tfheSignedSub`, and `tfheSignedExtend` `_le`/`_le_of_subgaussian`, guarded on `k < k' →` for
  `tfheSignedExtend`); `tfheSignedNeg` `_le`/`_le_of_subgaussian` weakens this to `2 ≤ B`, while
  `tfheSignedNeg` and `tfheSignedSub` `_shift_eq_one` derive `2 ≤ B` from `a 0 + 1 < B`.
* At `k = 0`, `signedOfDigits` is `0` and the half-open range `[-(B ^ 0 / 2), B ^ 0 / 2) = [0, 0)`
  is empty; `tfheSignedSub` sets `ovf = 0` at `k = 0`, and `tfheSignedSubDecodeErrorGame` returns
  `pure false` at `k = 0`. For `tfheSignedExtend`, `k = 0 < k'` outputs noiseless `0` limbs
  (requiring no PBS keys), whereas `0 < k = k'` executes honestly on `A` with input noise `e_A`.
* Sub-Gaussian theorems impose no positivity hypothesis on `σ_* : ℝ≥0` (allowing `σ_* = 0`, where
  Lean's division yields `exp 0 = 1`, giving per-coordinate tail `2`).
* All game definitions are `noncomputable`. Runtime certificates, variance-based noise bounds, and
  computational or circular security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBitDecodeErrorGame`: decoding-error game for
  `tfheSignedSignBit`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedNegDecodeErrorGame`: decoding-error game for `tfheSignedNeg`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedSubDecodeErrorGame`: decoding-error game for `tfheSignedSub`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedExtendDecodeErrorGame`: decoding-error game for
  `tfheSignedExtend`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSignBitDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSignBitDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSignBitDecodeErrorGame_shift_eq_one`: union
  bound, sub-Gaussian specialization, and exact `= 1` MSB shift failure for `tfheSignedSignBit`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedNegDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedNegDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedNegDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheSignedNeg`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSubDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSubDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedSubDecodeErrorGame_shift_eq_one`: union bound,
  sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheSignedSub`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedExtendDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedExtendDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedExtendDecodeErrorGame_of_lt`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheSignedExtendDecodeErrorGame_shift_eq_one`: union
  bound, sub-Gaussian specialization, narrowing rejection (`k' < k`), and exact `= 1` limb-`0`
  shift failure for `tfheSignedExtend`.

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

/-- Probabilistic decoding-error game for `tfheSignedSignBit`: returns `true` iff
`ZMod.modulusSwitch (2 * B)` fails to recover `if signedOfDigits B a < 0 then 1 else 0`.
Short-circuits strictly at `k = 0`. -/
@[expose] noncomputable def tfheSignedSignBitDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let A : Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let bit := if signedOfDigits B a < 0 then 1 else 0
    let ct := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    pure (decide (ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) ≠
      (bit : ZMod (2 * B))))

/-- Probabilistic decoding-error game for `tfheSignedNeg`: returns `true` iff any output limb
fails to match the canonical base-`B` digits of
`(B ^ k - Nat.ofDigits B (List.ofFn a) % B ^ k) % B ^ k` under `ZMod.modulusSwitch (2 * B)`.
Short-circuits strictly at `k = 0`. -/
@[expose] noncomputable def tfheSignedNegDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let A : Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let N := (B ^ k - Nat.ofDigits B (List.ofFn a) % B ^ k) % B ^ k
    let res := tfheSignedNeg B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Probabilistic decoding-error game for `tfheSignedSub`: returns `true` iff any output limb
fails to match `(B ^ k + ofDigits B a % B ^ k - ofDigits B b % B ^ k) % B ^ k` or the overflow
ciphertext fails to match the two's-complement overflow bit under `ZMod.modulusSwitch (2 * B)`.
Short-circuits strictly at `k = 0` (where `tfheSignedSub` sets `ovf = 0`). -/
@[expose] noncomputable def tfheSignedSubDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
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
    let N := (B ^ k + Nat.ofDigits B (List.ofFn a) % B ^ k -
      Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k
    let diffZ := signedOfDigits B a - signedOfDigits B b
    let ovf : ℕ := if -((B ^ k : ℤ) / 2) ≤ diffZ ∧ diffZ < (B ^ k : ℤ) / 2 then 0 else 1
    let res := tfheSignedSub B b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ((∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
          (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (ovf : ZMod (2 * B)))))

/-- Probabilistic decoding-error game for `tfheSignedExtend`: returns `pure true`
(`succProbability = 1`) on invalid narrowing widths `k' < k`, short-circuits strictly at
`k = k' = 0`, and for `k ≤ k'` with `0 < k'` returns `true` iff any output limb fails to match the
canonical sign-extended digit of `a` under `ZMod.modulusSwitch (2 * B)` (executing honestly when
`0 < k = k'` with input noise `e_A`). -/
@[expose] noncomputable def tfheSignedExtendDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k k' : ℕ}
    [NeZero d] (q : ℕ) [NeZero q] (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) : Game :=
  if hk : k ≤ k' then
    if k' = 0 then pure false
    else do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let A : Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (a_A i)
          (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
      let extVal (i : Fin k') : ℕ :=
        if k = 0 then 0
        else if hi : i.val < k then a ⟨i.val, hi⟩
        else if signedOfDigits B a < 0 then B - 1 else 0
      let res := tfheSignedExtend B b_br b_ks b_pf b_out ℓ_out cbk ksk hk A
      pure (decide (¬ ∀ i : Fin k',
        ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
          (extVal i : ZMod (2 * B))))
  else pure true

/-! ### 2. Shared Private Peelers and Helpers -/

private theorem succProbability_single_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero q]
    (B b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (goodA : (Fin k → ℤ) → Prop) (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : aErrLaw.toOuterMeasure {e | ¬ goodA e} ≤ δ_A)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (a_A : Fin k → Fin n → ZMod q)
      (e_A : Fin k → ℤ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks),
      BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) → goodA e_A →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      fail s_in (fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))) cbk ksk = false) :
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let A : Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (a_A i)
          (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
      pure (fail s_in A cbk ksk)) ≤
      δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have h := toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S B_br B_pf
    B_ks sInLaw sRLWELaw aErrLaw (PMF.pure 0) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
    (fun _ => 0) {e | ¬ goodA e} ∅ δ_sIn δ_S δ_A 0 δ_bk δ_pm δ_pb δ_ksk {true}
    (fun s_in A _ cbk ksk => fail s_in A cbk ksk) hsIn hS hA (by simp) hbk hpm hpb hks
    fun s_in S a_A e_A _ _ cbk ksk hW hS' he_A _ hcbk hksk => by
      simpa only [Set.mem_singleton_iff, Bool.not_eq_true] using
        hgood s_in S a_A e_A cbk ksk hW hS' (not_not.mp he_A) hcbk hksk
  have hsum : δ_sIn + δ_S + δ_A + 0 + δ_bk + δ_pm + δ_pb + δ_ksk =
      δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by ring
  rw [hsum] at h
  have hdrop : ∀ {α β : Type} (p : PMF α) (r : PMF β),
      p.bind (fun _ => r) = r := fun _ _ => by simp
  exact (by simpa only [bind, PMF.instMonad, PMF.bind_const, PMF.pure_bind, hdrop] using h)

private theorem succProbability_single_shift_eq_one {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero q]
    (B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ) (i_sh : Fin k)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hash : a i_sh + 1 < B)
    (goodA : (Fin k → ℤ) → Prop)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, goodA e ∧ |e i_sh| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hgood :
      let a' : Fin k → ℕ := Function.update a i_sh (a i_sh + 1)
      ∀ (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (a_A : Fin k → Fin n → ZMod q)
        (e₀ : Fin k → ℤ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks),
        (∀ i, a' i < B) → BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
        goodA e₀ →
        (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
          (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
          IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
          (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
          (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
          (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
        (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
          IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
          ∀ j r, |e_ksk j r| ≤ B_ks) →
        let A : Fin k → LWECiphertext n q := fun i =>
          lweEncrypt (binarySecret q s_in) (a_A i)
            (((a i * (q / (2 * B)) : ℕ) : ZMod q) +
              (Function.update e₀ i_sh (e₀ i_sh + ((q / (2 * B) : ℕ) : ℤ)) i : ZMod q))
        EncryptsLimb (2 * B) s_in B_in (A i_sh) (a i_sh + 1) →
        fail s_in A cbk ksk = true) :
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw.map fun e => Function.update e i_sh (e i_sh + ((q / (2 * B) : ℕ) : ℤ))
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let A : Fin k → LWECiphertext n q := fun i =>
        lweEncrypt (binarySecret q s_in) (a_A i)
          (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
      pure (fail s_in A cbk ksk)) = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  set a' : Fin k → ℕ := Function.update a i_sh (a i_sh + 1)
  have hbound := toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw
    (aErrLaw.map fun e => Function.update e i_sh (e i_sh + ((q / (2 * B) : ℕ) : ℤ)))
    (PMF.pure 0) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a (fun _ => 0)
    {e | ¬ ∃ e₀, goodA e₀ ∧ |e₀ i_sh| ≤ (B_in : ℤ) ∧
      e = Function.update e₀ i_sh (e₀ i_sh + ((q / (2 * B) : ℕ) : ℤ))} ∅
    0 0 0 0 0 0 0 0 {false} (fun s_in A _ cbk ksk => fail s_in A cbk ksk)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsIn_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact ⟨e₀, (hA_supp e₀ he₀).1, (hA_supp e₀ he₀).2, rfl⟩)
    (by simp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbk_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpm_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpb_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hks_supp) fun s_in S a_A e_A _ _ cbk ksk
      hW hS' he_A _ hcbk hksk => by
    obtain ⟨e₀, hgood₀, he₀_sh, rfl⟩ := not_not.mp he_A
    have ha'_lt : ∀ i, a' i < B := fun i => by
      by_cases hi : i = i_sh
      · subst hi
        simpa only [a', Function.update_self] using hash
      · simpa only [a', Function.update_of_ne hi] using ha_lt i
    have hA_sh : EncryptsLimb (2 * B) s_in B_in
        (lweEncrypt (binarySecret q s_in) (a_A i_sh)
          (((a i_sh * (q / (2 * B)) : ℕ) : ZMod q) +
            (Function.update e₀ i_sh (e₀ i_sh + ((q / (2 * B) : ℕ) : ℤ)) i_sh : ZMod q)))
        (a i_sh + 1) := by
      refine ⟨by omega, e₀ i_sh, ?_, he₀_sh⟩
      rw [Function.update_self, phase_lweEncrypt]
      simp only [Nat.add_mul, Nat.one_mul, Nat.cast_add, Int.cast_add, Int.cast_natCast]
      ring
    have htrue := hgood s_in S a_A e₀ cbk ksk ha'_lt hW hS' hgood₀ hcbk hksk hA_sh
    simp only [Set.mem_singleton_iff, htrue, Bool.true_eq_false, not_false_eq_true]
  have hdrop : ∀ {α β : Type} (p : PMF α) (r : PMF β),
      p.bind (fun _ => r) = r := fun _ _ => by simp
  simpa only [bind, PMF.instMonad, PMF.bind_const, PMF.pure_bind, hdrop, add_zero,
    ENNReal.coe_zero] using hbound

private theorem encryptsLimb_decode_tight {n q B B_err v : ℕ} {s_in : Fin n → Bool}
    {ct : LWECiphertext n q} (h : EncryptsLimb (2 * B) s_in B_err ct v)
    (hbudget : 2 * (2 * B * B_err + v * (q % (2 * B))) < q) :
    ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) = (v : ZMod (2 * B)) := by
  obtain ⟨_, e, hph, he⟩ := h
  have hM : |(v : ℤ)| ≤ (v : ℕ) := by simp
  have hnoise : 2 * ((2 * B) * B_err + (q % (2 * B)) * v) < q := by
    rwa [Nat.mul_comm (q % (2 * B)) v]
  have hcast : (((v * (q / (2 * B)) : ℕ) : ℤ) + e : ZMod q) =
      ((((q / (2 * B) : ℕ) : ℤ) * (v : ℤ) + e : ℤ) : ZMod q) := by
    push_cast
    ring
  rw [hph, hcast, ZMod.modulusSwitch_scale_add_eq hM he hnoise, Int.cast_natCast]

private abbrev signedSignBitFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a : Fin k → ℕ) (s_in : Fin n → Bool)
    (A : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let bit := if signedOfDigits B a < 0 then 1 else 0
  let ct := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A
  decide (ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) ≠ (bit : ZMod (2 * B)))

private abbrev signedNegFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a : Fin k → ℕ) (s_in : Fin n → Bool)
    (A : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let N := (B ^ k - Nat.ofDigits B (List.ofFn a) % B ^ k) % B ^ k
  let res := tfheSignedNeg B b_br b_ks b_pf b_out ℓ_out cbk ksk A
  decide (¬ ∀ i : Fin k,
    ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
      (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B)))

private def signedExtendFail {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d] (hk : k ≤ k')
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a : Fin k → ℕ) (s_in : Fin n → Bool)
    (A : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let extVal (i : Fin k') : ℕ :=
    if k = 0 then 0
    else if hi : i.val < k then a ⟨i.val, hi⟩
    else if signedOfDigits B a < 0 then B - 1 else 0
  let res := tfheSignedExtend B b_br b_ks b_pf b_out ℓ_out cbk ksk hk A
  decide (¬ ∀ i : Fin k',
    ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
      (extVal i : ZMod (2 * B)))

private theorem ofDigits_signed_mod_eq {B k : ℕ} {out : Fin k → ℕ} {z : ℤ} {N : ℕ}
    (hout_lt : ∀ i, out i < B) (hN : N < B ^ k)
    (hmod1 : signedOfDigits B out ≡ z [ZMOD (B ^ k : ℤ)])
    (hmod2 : (N : ℤ) ≡ z [ZMOD (B ^ k : ℤ)]) :
    Nat.ofDigits B (List.ofFn out) = N := by
  have hm := ((signedOfDigits_modEq_ofDigits B out).symm.trans hmod1).trans hmod2.symm
  have hnat : Nat.ofDigits B (List.ofFn out) ≡ N [MOD B ^ k] := Int.natCast_modEq_iff.mp hm
  rw [← Nat.mod_eq_of_lt (Nat.ofDigits_ofFn_lt out hout_lt), ← Nat.mod_eq_of_lt hN]
  exact hnat

private theorem ofDigits_neg_eq_mod {B k : ℕ} {a neg : Fin k → ℕ} {cout : ℕ}
    (ha_lt : ∀ i, a i < B) (hneg_lt : ∀ i, neg i < B) (hB : 1 ≤ B)
    (hrel : Nat.ofDigits B (List.ofFn neg) + cout * B ^ k + Nat.ofDigits B (List.ofFn a) =
      Nat.ofDigits B (List.ofFn fun _ : Fin k => 0) + B ^ k) :
    Nat.ofDigits B (List.ofFn neg) =
      (B ^ k - Nat.ofDigits B (List.ofFn a) % B ^ k) % B ^ k := by
  have hz : Nat.ofDigits B (List.ofFn fun _ : Fin k => 0) = 0 := by
    rw [List.ofFn_const]
    clear * -
    induction k <;> simp [*]
  rw [hz, zero_add] at hrel
  have hpow : 0 < B ^ k := pow_pos (by omega) k
  have hneg_pow : Nat.ofDigits B (List.ofFn neg) < B ^ k := Nat.ofDigits_ofFn_lt neg hneg_lt
  rw [Nat.mod_eq_of_lt (Nat.ofDigits_ofFn_lt a ha_lt)]
  by_cases ha0 : Nat.ofDigits B (List.ofFn a) = 0
  · rw [ha0, add_zero] at hrel
    rw [ha0]
    have hc1 : cout = 1 := by
      rcases cout with _ | _ | c
      · simp only [zero_mul, add_zero] at hrel
        omega
      · rfl
      · have := Nat.mul_le_mul_right (B ^ k) (by omega : 2 ≤ c + 1 + 1)
        omega
    rw [hc1] at hrel
    simp only [Nat.sub_zero, Nat.mod_self]
    omega
  · have hc0 : cout = 0 := by
      rcases cout with _ | c
      · rfl
      · have := Nat.le_mul_of_pos_left (B ^ k) (by omega : 0 < c + 1)
        omega
    rw [hc0, zero_mul, add_zero] at hrel
    rw [Nat.mod_eq_of_lt (by omega : B ^ k - Nat.ofDigits B (List.ofFn a) < B ^ k)]
    omega

/-! ### 3. Sign-Bit Extraction Theorems -/

/-- Tail union bound on `tfheSignedSignBitDecodeErrorGame`: every key, secret, parity,
divisibility, and margin hypothesis is guarded sharply on `k ≠ 0 →`, and `hA` constrains only the
MSB coordinate `⟨k - 1, _⟩`. -/
theorem succProbability_tfheSignedSignBitDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : ∀ hk : k ≠ 0,
      aErrLaw.toOuterMeasure {e | ¬ |e ⟨k - 1, by omega⟩| ≤ (B_in : ℤ)} ≤ δ_A)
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
    (tfheSignedSignBitDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  by_cases hk : k = 0
  · simp [tfheSignedSignBitDecodeErrorGame, hk, Game.succProbability_pure_false]
  simp only [tfheSignedSignBitDecodeErrorGame, hk, ↓reduceIte]
  refine succProbability_single_le B b_br b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw
    aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
    (fun e => |e ⟨k - 1, by omega⟩| ≤ (B_in : ℤ)) δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk
    (signedSignBitFail B b_br b_ks b_pf b_out ℓ_out a)
    (hsIn hk) (hS hk) (hA hk) (hbk hk) (hpm hk) (hpb hk) (hks hk)
    fun s_in S a_A e_A cbk ksk hW hS' he_A hcbk hksk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt (Fin.last m))) (hEven hk)
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) (hflat_margin hk)
  have hkeys := validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
    hW hS' hcbk hksk (margin_of_flat_margin hB2 (le_max_right _ _) (hflat_margin hk))
  have hlast_lt := ha_lt (Fin.last m)
  have hlast : (Fin.last m : Fin (m + 1)) = ⟨m.succ - 1, by omega⟩ := Fin.ext (by simp)
  have he_last : |e_A (Fin.last m)| ≤ (B_in : ℤ) := by simpa only [hlast] using he_A
  have hfd := encryptsLimb_fullDomainPBS B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (hBd hk) s_in cbk ksk hkeys (flatMargin_mono (le_max_left _ _) hfm)
    (fun u => if B / 2 ≤ u then 1 else 0) _ _
    (encryptsLimb_of_lweEncrypt (a := a_A (Fin.last m))
      (lt_of_lt_of_le hlast_lt (Nat.le_mul_of_pos_left _ two_pos)) he_last)
    (by split_ifs <;> omega)
  have hdec := encryptsLimb_decode hfd (budget_of_flat_margin (le_max_right _ _) hfm)
  have hiff := signedOfDigits_lt_zero_iff (hEven hk) a ha_lt
  simp only [signedSignBitFail, tfheSignedSignBit, materializeLWECt_eq, decide_eq_false_iff_not,
    not_not, Nat.cast_mul, hiff] at hdec ⊢
  rw [hdec]
  split_ifs <;> simp

/-- Independent sub-Gaussian specialization of
`succProbability_tfheSignedSignBitDecodeErrorGame_le`, constraining only the MSB coordinate
`μ_A ⟨k - 1, _⟩` (yielding a `k`-independent `A`-tail) and allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheSignedSignBitDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : ∀ hk : k ≠ 0,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A ⟨k - 1, by omega⟩).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheSignedSignBitDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) (bkErrLawOfCoeff val_bk μ_bk)
      (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  by_cases hk : k = 0
  · simp [tfheSignedSignBitDecodeErrorGame, hk, Game.succProbability_pure_false]
  have hA' : ∀ _ : k ≠ 0,
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ |e ⟨k - 1, by omega⟩| ≤ (B_in : ℤ)} ≤
        Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
    intro _
    let im : Fin k := ⟨k - 1, by omega⟩
    have h1 := PMF.toOuterMeasure_abs_ge_toReal_le (μ_A im) (fun x => (val_in x : ℝ))
      (σ_in ^ 2) (Nat.cast_nonneg (B_in + 1)) (hsub_A hk)
    have hpre : (fun ω : Fin k → Ω_in => fun i => val_in (ω i)) ⁻¹' {e | ¬ |e im| ≤ (B_in : ℤ)} =
        (fun ω : Fin k → Ω_in => ω im) ⁻¹' {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le]
      rw [show ((B_in + 1 : ℕ) : ℝ) = ((B_in + 1 : ℤ) : ℝ) by norm_cast, ← Int.cast_abs,
        Int.cast_le]
      omega
    rw [PMF.toOuterMeasure_map_apply, hpre, ← PMF.toOuterMeasure_map_apply,
      Probability.PMF.pi_map_eval]
    have hne : (μ_A im).toOuterMeasure {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} ≠ ⊤ := by
      simpa only [PMF.toOuterMeasure_apply] using (μ_A im).tsum_coe_indicator_ne_top _
    rw [← ENNReal.toReal_le_toReal hne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (by positivity)]
    simpa only [NNReal.coe_pow] using h1
  obtain ⟨_, _, hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in (fun _ : Fin k => μ_A ⟨k - 1, by omega⟩) (fun _ : Fin k => μ_A ⟨k - 1, by omega⟩) σ_in
    val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    (fun hk' _ => hsub_A hk') (fun hk' _ => hsub_A hk') hsub_bk hsub_pm hsub_pb hsub_ks
  exact succProbability_tfheSignedSignBitDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W
    B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a ha_lt hEven hBd hq_odd hq_br hq_ks hq_pf
    hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ hsIn hS hA' hbk' hpm' hpb' hks'

/-- Exact `= 1` failure of `tfheSignedSignBitDecodeErrorGame` when shifting the MSB limb
`⟨k - 1, _⟩` of `aErrLaw` by `q / (2 * B)` increments the MSB from `B / 2 - 1` to `B / 2`;
`hA_supp` constrains only the MSB coordinate. -/
theorem succProbability_tfheSignedSignBitDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hmsb : a ⟨k - 1, by omega⟩ + 1 = B / 2)
    (hEven : 2 ∣ B) (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, |e ⟨k - 1, by omega⟩| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let im : Fin k := ⟨k - 1, by omega⟩
    (tfheSignedSignBitDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e im (e im + ((q / (2 * B) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  intro im
  have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt im)) hEven
  have hmsb_lt : a im + 1 < B := by
    have : a im + 1 = B / 2 := hmsb
    omega
  unfold tfheSignedSignBitDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_single_shift_eq_one B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks im
    sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a ha_lt hmsb_lt
    (fun _ => True) (signedSignBitFail B b_br b_ks b_pf b_out ℓ_out a)
    hsIn_supp hS_supp (fun e he => ⟨trivial, hA_supp e he⟩) hbk_supp hpm_supp hpb_supp hks_supp
    fun s_in S a_A e₀ cbk ksk ha'_lt hW hS' _ hcbk hksk hA_sh => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  have hkeys := validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk
    (margin_of_flat_margin hB2 (le_max_right _ _) hflat_margin)
  have hlast : (Fin.last m : Fin (m + 1)) = im := Fin.ext (by simp [im])
  have hA_last : EncryptsLimb (2 * B) s_in B_in
      (lweEncrypt (binarySecret q s_in) (a_A (Fin.last m))
        (((a (Fin.last m) * (q / (2 * B)) : ℕ) : ZMod q) +
          (Function.update e₀ im (e₀ im + ((q / (2 * B) : ℕ) : ℤ)) (Fin.last m) : ZMod q)))
      (a (Fin.last m) + 1) := by simpa only [hlast] using hA_sh
  have hfd := encryptsLimb_fullDomainPBS B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hBd s_in cbk ksk hkeys (flatMargin_mono (le_max_left _ _) hfm)
    (fun u => if B / 2 ≤ u then 1 else 0) _ (a (Fin.last m) + 1) hA_last (by split_ifs <;> omega)
  have hdec := encryptsLimb_decode hfd (budget_of_flat_margin (le_max_right _ _) hfm)
  have hneg_a : ¬ signedOfDigits B a < 0 := by
    rw [signedOfDigits_lt_zero_iff hEven a ha_lt, hlast]
    have : a im + 1 = B / 2 := hmsb
    omega
  have hge : B / 2 ≤ a (Fin.last m) + 1 := by
    rw [hlast]
    have : a im + 1 = B / 2 := hmsb
    omega
  simp only [signedSignBitFail, tfheSignedSignBit, materializeLWECt_eq, decide_eq_true_eq]
  rw [hdec, ite_eq_left hge, ite_eq_right hneg_a, Nat.cast_one]
  intro heq
  have : Fact (1 < 2 * B) := ⟨by omega⟩
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

/-! ### 4. Two's-Complement Negation Theorems -/

/-- Tail union bound on `tfheSignedNegDecodeErrorGame`: every key, secret, size (`2 ≤ B`),
divisibility, and flat-margin hypothesis is guarded sharply on `k ≠ 0 →` (no `2 ∣ B` required). -/
theorem succProbability_tfheSignedNegDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hB2 : k ≠ 0 → 2 ≤ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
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
    (tfheSignedNegDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  by_cases hk : k = 0
  · simp [tfheSignedNegDecodeErrorGame, hk, Game.succProbability_pure_false]
  simp only [tfheSignedNegDecodeErrorGame, hk, ↓reduceIte]
  refine succProbability_single_le B b_br b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw
    aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a (fun e => ∀ i, |e i| ≤ (B_in : ℤ))
    δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk (signedNegFail B b_br b_ks b_pf b_out ℓ_out a)
    (hsIn hk) (hS hk) (hA hk) (hbk hk) (hpm hk) (hpb hk) (hks hk)
    fun s_in S a_A e_A cbk ksk hW hS' he_A hcbk hksk => ?_
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) (hflat_margin hk)
  obtain ⟨neg, cout, hneg_lt, _, hneg_enc, _, hrel, _, _⟩ :=
    tfheRadixSub_correct_asym B 0 B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (Nat.le_trans one_le_two (hB2 hk)) (fun _ => hBd hk) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
        hW hS' hcbk hksk (margin_of_flat_margin (hB2 hk) (Nat.le_add_left _ _) (hflat_margin hk)))
      (fun _ => by simpa only [Nat.zero_add] using hfm)
      (fun _ => lweConst (2 * B) q 0) _ (fun _ => 0) a
      (fun _ => Nat.lt_of_lt_of_le two_pos (hB2 hk)) ha_lt
      (fun _ => encryptsLimb_lweConst s_in (mul_pos two_pos (lt_of_lt_of_le two_pos (hB2 hk))))
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
  have hneg_eq := ofDigits_neg_eq_mod ha_lt hneg_lt (Nat.le_trans one_le_two (hB2 hk)) hrel
  have hbud := budget_of_flat_margin (Nat.le_add_left _ _) hfm
  simp only [signedNegFail, tfheSignedNeg, decide_eq_false_iff_not, not_not,
    Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  exact fun i => (encryptsLimb_decode (hneg_enc ⟨i.val, i.isLt⟩) hbud).trans
    (by rw [← hneg_eq, Nat.ofDigits_ofFn_div_mod neg hneg_lt i])

/-- Independent sub-Gaussian specialization of `succProbability_tfheSignedNegDecodeErrorGame_le`,
allowing `σ_* = 0` without positivity hypotheses. -/
theorem succProbability_tfheSignedNegDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hB2 : k ≠ 0 → 2 ≤ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheSignedNegDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) (bkErrLawOfCoeff val_bk μ_bk)
      (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S +
        Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  obtain ⟨hA', _, hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_A σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_A hsub_bk hsub_pm hsub_pb hsub_ks
  exact succProbability_tfheSignedNegDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W
    B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a ha_lt hB2 hBd hq_odd hq_br hq_ks hq_pf
    hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ hsIn hS hA' hbk' hpm' hpb' hks'

/-- Exact `= 1` failure of `tfheSignedNegDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0` and `a 0 + 1 < B`; no `2 ∣ B` or extra condition on `a`). -/
theorem succProbability_tfheSignedNegDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheSignedNegDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  intro i0
  have hB2 : 2 ≤ B := by omega
  unfold tfheSignedNegDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_single_shift_eq_one B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks i0
    sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a ha_lt ha0
    (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) (signedNegFail B b_br b_ks b_pf b_out ℓ_out a)
    hsIn_supp hS_supp (fun e he => ⟨hA_supp e he, hA_supp e he i0⟩)
    hbk_supp hpm_supp hpb_supp hks_supp
    fun s_in S a_A e₀ cbk ksk ha'_lt hW hS' he₀_bd hcbk hksk hA_sh => ?_
  have hA_enc : ∀ i, EncryptsLimb (2 * B) s_in B_in
      (lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) +
          (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ)) i : ZMod q)))
      (Function.update a i0 (a i0 + 1) i) := fun i => by
    by_cases hi : i = i0
    · subst hi
      simpa only [Function.update_self] using hA_sh
    · simpa only [Function.update_of_ne hi] using
        encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he₀_bd i)
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  obtain ⟨neg', cout', hneg'_lt, _, hneg'_enc, _, hrel', _, _⟩ :=
    tfheRadixSub_correct_asym B 0 B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (by omega) (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk
        (margin_of_flat_margin hB2 (Nat.le_add_left _ _) hflat_margin))
      (fun _ => by simpa only [Nat.zero_add] using hfm)
      (fun _ => lweConst (2 * B) q 0) _ (fun _ => 0) _ (fun _ => by omega) ha'_lt
      (fun _ => encryptsLimb_lweConst s_in (by omega)) hA_enc
  have hneg'_eq := ofDigits_neg_eq_mod ha'_lt hneg'_lt (by omega) hrel'
  have hbud := budget_of_flat_margin (Nat.le_add_left _ _) hfm
  have hpow : 1 < B ^ k := one_lt_pow₀ (by omega : 1 < B) hk
  set u := Nat.ofDigits B (List.ofFn a)
  have hu_lt : u < B ^ k := Nat.ofDigits_ofFn_lt a ha_lt
  have ha'_val : Nat.ofDigits B (List.ofFn (Function.update a i0 (a i0 + 1))) = u + 1 :=
    Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := B) hk a
  have hu'_lt : u + 1 < B ^ k := ha'_val ▸ Nat.ofDigits_ofFn_lt _ ha'_lt
  rw [ha'_val] at hneg'_eq
  have hne : (B ^ k - (u + 1) % B ^ k) % B ^ k ≠ (B ^ k - u % B ^ k) % B ^ k := by
    rw [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hu'_lt,
      Nat.mod_eq_of_lt (by omega : B ^ k - (u + 1) < B ^ k)]
    by_cases hu0 : u = 0
    · rw [hu0]
      simp only [Nat.sub_zero, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : B ^ k - u < B ^ k)]
      omega
  simp only [signedNegFail, tfheSignedNeg, decide_eq_true_eq,
    Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  exact fun hall => hne (by
    rw [← hneg'_eq]
    exact ofDigits_eq_of_decode_eq hneg'_lt (Nat.mod_lt _ (by omega))
      fun i => (encryptsLimb_decode (hneg'_enc ⟨i.val, i.isLt⟩) hbud).symm.trans (hall i))

/-! ### 5. Two's-Complement Subtraction Theorems -/

private theorem signedSub_target_modEq {B k : ℕ} {a b : Fin k → ℕ}
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) :
    let N := (B ^ k + Nat.ofDigits B (List.ofFn a) % B ^ k -
      Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k
    (N : ℤ) ≡ signedOfDigits B a - signedOfDigits B b [ZMOD (B ^ k : ℤ)] := by
  set ua := Nat.ofDigits B (List.ofFn a)
  set ub := Nat.ofDigits B (List.ofFn b)
  have hua : ua < B ^ k := Nat.ofDigits_ofFn_lt a ha_lt
  have hub : ub < B ^ k := Nat.ofDigits_ofFn_lt b hb_lt
  have hle : ub ≤ B ^ k + ua := by omega
  have hN : (((B ^ k + ua % B ^ k - ub % B ^ k) % B ^ k : ℕ) : ℤ) ≡
      (ua : ℤ) - (ub : ℤ) [ZMOD (B ^ k : ℤ)] := by
    rw [Nat.mod_eq_of_lt hua, Nat.mod_eq_of_lt hub]
    have hstep1 : (((B ^ k + ua - ub) % B ^ k : ℕ) : ℤ) ≡
        ((B ^ k + ua - ub : ℕ) : ℤ) [ZMOD (B ^ k : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨((B ^ k + ua - ub) / B ^ k : ℕ), ?_⟩
      have hdm : ((B ^ k + ua - ub) % B ^ k) + (B ^ k) * ((B ^ k + ua - ub) / B ^ k) =
          B ^ k + ua - ub := Nat.mod_add_div _ _
      have hdmZ : (((B ^ k + ua - ub) % B ^ k : ℕ) : ℤ) +
          (B ^ k : ℤ) * (((B ^ k + ua - ub) / B ^ k : ℕ) : ℤ) =
          ((B ^ k + ua - ub : ℕ) : ℤ) := by exact_mod_cast hdm
      linarith
    have hstep2 : ((B ^ k + ua - ub : ℕ) : ℤ) ≡ (ua : ℤ) - (ub : ℤ) [ZMOD (B ^ k : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow]
      ring
    exact hstep1.trans hstep2
  exact hN.trans ((signedOfDigits_modEq_ofDigits B a).symm.sub
    (signedOfDigits_modEq_ofDigits B b).symm)

private abbrev signedSubFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let N := (B ^ k + Nat.ofDigits B (List.ofFn a) % B ^ k -
    Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k
  let diffZ := signedOfDigits B a - signedOfDigits B b
  let ovf : ℕ := if -((B ^ k : ℤ) / 2) ≤ diffZ ∧ diffZ < (B ^ k : ℤ) / 2 then 0 else 1
  let res := tfheSignedSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
  decide (¬ ((∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
    ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (ovf : ZMod (2 * B))))

/-- Tail union bound on `tfheSignedSubDecodeErrorGame`: every key, secret, parity, divisibility,
and flat-margin hypothesis is guarded sharply on `k ≠ 0 →`. -/
theorem succProbability_tfheSignedSubDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (B_fd + max (2 * B_in) B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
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
    (tfheSignedSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · simp [tfheSignedSubDecodeErrorGame, hk]
  simp only [tfheSignedSubDecodeErrorGame, hk, ↓reduceIte]
  refine (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
    δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true}
    (signedSubFail B b_br b_ks b_pf b_out ℓ_out a b)
    (hsIn hk) (hS hk) (hA hk) (hB_err hk) (hbk hk) (hpm hk) (hpb hk) (hks hk) ?_).trans_eq
    (by simp only [ENNReal.coe_add])
  intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
  have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩))
    (hEven hk)
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) (hflat_margin hk)
  obtain ⟨out, ovf, hout_lt, hovf_lt, hout_enc, hovf_enc, hmod, hiff, _, _⟩ :=
    tfheSignedSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun h => absurd h hk) (fun _ => hEven hk) (fun _ => hBd hk) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts (hq_odd hk) (hq_br hk) (hq_ks hk) (hq_pf hk) (hq_out hk)
        hW hS' hcbk hksk (margin_of_flat_margin hB2 (Nat.le_add_right _ _) (hflat_margin hk)))
      (fun _ => hfm) _ _ a b ha_lt hb_lt
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_A i))
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_B i))
  have hbud := budget_of_flat_margin (Nat.le_add_right _ _) hfm
  have hpow : 0 < B ^ k := pow_pos (by omega) k
  have hout_eq := ofDigits_signed_mod_eq hout_lt (Nat.mod_lt _ hpow) hmod
    (signedSub_target_modEq ha_lt hb_lt)
  have hovf_eq : ovf =
      if -((B ^ k : ℤ) / 2) ≤ signedOfDigits B a - signedOfDigits B b ∧
        signedOfDigits B a - signedOfDigits B b < (B ^ k : ℤ) / 2 then 0 else 1 := by
    by_cases hr : -((B ^ k : ℤ) / 2) ≤ signedOfDigits B a - signedOfDigits B b ∧
        signedOfDigits B a - signedOfDigits B b < (B ^ k : ℤ) / 2
    · rw [ite_eq_left hr]
      have hne1 : ovf ≠ 1 := fun h1 => (hiff hk).mp h1 hr
      omega
    · rw [ite_eq_right hr]
      exact (hiff hk).mpr hr
  simp only [signedSubFail, Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  exact ⟨fun i => (encryptsLimb_decode (hout_enc i) hbud).trans
      (by rw [← hout_eq, Nat.ofDigits_ofFn_div_mod out hout_lt i]),
    (encryptsLimb_decode (by simpa only [hk, ↓reduceIte] using hovf_enc) hbud).trans
      (by rw [hovf_eq])⟩

/-- Independent sub-Gaussian specialization of `succProbability_tfheSignedSubDecodeErrorGame_le`,
allowing `σ_* = 0` without positivity hypotheses. -/
theorem succProbability_tfheSignedSubDecodeErrorGame_le_of_subgaussian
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
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (hq_odd : k ≠ 0 → Odd q)
    (hq_br : k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (B_fd + max (2 * B_in) B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheSignedSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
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
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks
  refine (succProbability_tfheSignedSubDecodeErrorGame_le B B_in b_br b_ks b_pf b_out ℓ_out W
    B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hEven hBd hq_odd hq_br hq_ks
    hq_pf hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS hA' hB' hbk' hpm' hpb' hks').trans_eq ?_
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  ring

/-- Exact `= 1` failure of `tfheSignedSubDecodeErrorGame` under a unit-limb shift `q / (2 * B)` on
limb `0` of `aErrLaw` (`k ≠ 0` and `a 0 + 1 < B`; uses `tfheRadixSub_correct` on the output limbs
alone, dropping `2 ∣ B` and using the tighter `2 * B_in + B_fd` flat margin). -/
theorem succProbability_tfheSignedSubDecodeErrorGame_shift_eq_one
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
    (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * (2 * B_in +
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
    (tfheSignedSubDecodeErrorGame q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hB2 : 2 ≤ B := by omega
  have hmargin := margin_of_flat_margin hB2 (Nat.le_add_left _ _) hflat_margin
  unfold tfheSignedSubDecodeErrorGame
  dsimp only
  rw [ite_eq_right hk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b (signedSubFail B b_br b_ks b_pf b_out ℓ_out a b)
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  have hB_enc : ∀ i, EncryptsLimb (2 * B) s_in B_in (mk a_B e_B b i) (b i) := fun i =>
    encryptsLimb_of_lweEncrypt
      (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i)
  obtain ⟨out', cout', hout'_lt, hcout'_lt, hout'_enc, _, hrel', _, _⟩ :=
    tfheRadixSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (by omega) (fun _ => hBd) s_in cbk ksk
      (fun _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ => hfm) _ _ a' b ha'_lt hb_lt hA_enc hB_enc
  have hbud := budget_of_flat_margin (Nat.le_add_left _ _) hfm
  have hpow : 1 < B ^ k := one_lt_pow₀ (by omega : 1 < B) hk
  have hua : Nat.ofDigits B (List.ofFn a) < B ^ k := Nat.ofDigits_ofFn_lt a ha_lt
  have hub : Nat.ofDigits B (List.ofFn b) < B ^ k := Nat.ofDigits_ofFn_lt b hb_lt
  have hua' : Nat.ofDigits B (List.ofFn a') < B ^ k := Nat.ofDigits_ofFn_lt a' ha'_lt
  have hout'_eq : Nat.ofDigits B (List.ofFn out') =
      (B ^ k + Nat.ofDigits B (List.ofFn a') % B ^ k -
        Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k := by
    rw [Nat.mod_eq_of_lt hua', Nat.mod_eq_of_lt hub]
    have hsum : B ^ k + Nat.ofDigits B (List.ofFn a') - Nat.ofDigits B (List.ofFn b) =
        Nat.ofDigits B (List.ofFn out') + cout' * B ^ k := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.ofDigits_ofFn_lt out' hout'_lt)]
  have ha'_val := Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := B) hk a
  have hne : (B ^ k + Nat.ofDigits B (List.ofFn a') % B ^ k -
        Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k ≠
      (B ^ k + Nat.ofDigits B (List.ofFn a) % B ^ k -
        Nat.ofDigits B (List.ofFn b) % B ^ k) % B ^ k := fun heq => by
    rw [Nat.mod_eq_of_lt hua, Nat.mod_eq_of_lt hub, Nat.mod_eq_of_lt hua', ha'_val] at heq
    set u := B ^ k + Nat.ofDigits B (List.ofFn a) - Nat.ofDigits B (List.ofFn b)
    rw [show B ^ k + (Nat.ofDigits B (List.ofFn a) + 1) - Nat.ofDigits B (List.ofFn b) = u + 1
      by omega, Nat.add_mod, Nat.mod_eq_of_lt hpow] at heq
    have hlt_u : u % B ^ k < B ^ k := Nat.mod_lt u (by omega)
    rcases Nat.lt_or_eq_of_le hlt_u with hlt | heq_b
    · rw [Nat.mod_eq_of_lt hlt] at heq
      omega
    · rw [Nat.succ_eq_add_one] at heq_b
      rw [heq_b, Nat.mod_self] at heq
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [signedSubFail, tfheSignedSub]
  exact decide_eq_true fun ⟨hs, _⟩ => hne (by
    rw [← hout'_eq]
    refine ofDigits_eq_of_decode_eq hout'_lt (Nat.mod_lt _ (by omega)) fun i => ?_
    have hi := hs i
    rw [show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt] at hi
    have hdec_i := encryptsLimb_decode (hout'_enc i) hbud
    dsimp only [mk] at hdec_i hi
    exact hdec_i.symm.trans hi)

/-! ### 6. Sign-Extension Theorems -/

private theorem signedExtend_lt_good {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ}
    [NeZero d] (hk : k ≠ 0) (hlt : k < k')
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hEven : 2 ∣ B) (hBd : B ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (a_A : Fin k → Fin n → ZMod q) (e_A : Fin k → ℤ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hW : BitString.weight s_in ≤ W) (hS' : ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (he_A : ∀ i, |e_A i| ≤ (B_in : ℤ))
    (hcbk : ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
      (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf))
    (hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      ∀ j r, |e_ksk j r| ≤ B_ks) :
    let A : Fin k → LWECiphertext n q := fun i =>
      lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let extVal (i : Fin k') : ℕ :=
      if hi : i.val < k then a ⟨i.val, hi⟩
      else if signedOfDigits B a < 0 then B - 1 else 0
    let res := tfheSignedExtend B b_br b_ks b_pf b_out ℓ_out cbk ksk (le_of_lt hlt) A
    decide (¬ ∀ i : Fin k',
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (extVal i : ZMod (2 * B))) = false := by
  have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)) hEven
  have hfm := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  have hkeys := validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk
    (margin_of_flat_margin hB2 (le_max_right _ _) hflat_margin)
  simp only [decide_eq_false_iff_not, not_not]
  intro i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [tfheSignedExtend, dite_eq_left hlt,
    show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
  by_cases hi : i.val < m + 1
  · simpa only [hi, ↓reduceDIte] using encryptsLimb_decode (encryptsLimb_of_lweEncrypt (a := a_A _)
      (lt_of_lt_of_le (ha_lt ⟨i.val, hi⟩) (Nat.le_mul_of_pos_left _ two_pos)) (he_A ⟨i.val, hi⟩))
      (budget_of_flat_margin (le_max_left _ _) hfm)
  · have hlast_lt := ha_lt (Fin.last m)
    have hfd := encryptsLimb_fullDomainPBS B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hBd s_in cbk ksk hkeys (flatMargin_mono (le_max_left _ _) hfm)
      (fun u => if B / 2 ≤ u then B - 1 else 0) _ _
      (encryptsLimb_of_lweEncrypt (a := a_A (Fin.last m))
        (lt_of_lt_of_le hlast_lt (Nat.le_mul_of_pos_left _ two_pos))
        (he_A (Fin.last m))) (by split_ifs <;> omega)
    have hcond : (if B / 2 ≤ a (Fin.last m) then B - 1 else 0) =
        if signedOfDigits B a < 0 then B - 1 else 0 := by
      simp only [signedOfDigits_lt_zero_iff hEven a ha_lt]
    simpa only [hi, ↓reduceDIte, hcond, materializeLWECt_eq] using
      encryptsLimb_decode hfd (budget_of_flat_margin (le_max_right _ _) hfm)

private theorem signedExtend_q_ne_one_of_lt {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    [NeZero d] {B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ}
    (hB2 : 2 ≤ B) (hBd : B ∣ d)
    (hflat_margin :
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B)) : q ≠ 1 := by
  intro hq1
  subst hq1
  have hBd' : 1 ≤ d / B := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hBd) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * B)] at hflat_margin
  have hmul : 3 * (d / B) ≤ (2 * B - 1) * (d / B) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem signedExtend_zero_of_trivial {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ}
    [NeZero d] [NeZero q] (hk' : k' ≠ 0) (hk_le : k ≤ k')
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (htriv : k = 0 ∨ q = 1) (hEven : k ≠ 0 → k < k' → 2 ∣ B) (hBd : k ≠ 0 → k < k' → B ∣ d)
    (hfm : k ≠ 0 → k < k' →
      2 * (2 * d * max B_in (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbud : k ≠ 0 → k' = k → 2 * (2 * B * B_in + (B - 1) * (q % (2 * B))) < q) :
    (tfheSignedExtendDecodeErrorGame (k' := k') q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤ 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [tfheSignedExtendDecodeErrorGame, hk_le, ↓reduceDIte, hk', ↓reduceIte, ENNReal.coe_zero]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_A => PMF.toOuterMeasure_bind_le _ _ _ fun e_A =>
    PMF.toOuterMeasure_bind_le _ _ _ fun cbk => PMF.toOuterMeasure_bind_le _ _ _ fun ksk => ?_
  have h0 : ∀ ct : LWECiphertext n q,
      (k = 0 ∧ ct = lweConst (2 * B) q 0) ∨ q = 1 →
      ZMod.modulusSwitch (2 * B) (ct.phase (binarySecret q s_in)) = 0 := fun ct h => by
    rcases h with ⟨_, rfl⟩ | rfl
    · simp [lweConst, LWECiphertext.phase, ZMod.modulusSwitch, ZMod.valMinAbs_zero, round_zero]
    · simp [Subsingleton.elim (ct.phase (binarySecret 1 s_in)) 0,
        ZMod.modulusSwitch, ZMod.valMinAbs_zero, round_zero]
  by_cases hk : k = 0
  · subst hk
    simp [tfheSignedExtend, Vector.get, h0 _ (Or.inl ⟨rfl, rfl⟩)]
  have hq1 : q = 1 := htriv.resolve_left hk
  subst hq1
  have hkeq : k' = k := by_contra fun hne =>
    signedExtend_q_ne_one_of_lt
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)) (hEven hk (by omega)))
      (hBd hk (by omega)) (hfm hk (by omega)) rfl
  subst hkeq
  have hB1 : B = 1 := by_contra fun hne => by
    have h0' := Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hb := hbud hk rfl
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * B)] at hb
    omega
  simp [tfheSignedExtend, Vector.get, h0 _ (Or.inr rfl),
    fun i => Nat.lt_one_iff.mp (hB1 ▸ ha_lt i)]

/-- Tail union bound on `tfheSignedExtendDecodeErrorGame` for `k ≤ k'`: short-circuits strictly at
`k' = 0`; executes honestly at `0 < k = k'` charging only `δ_A` under `hbudget_in` (all PBS
hypotheses with `2 ∣ B` guarded on `k ≠ 0 → k < k' →`, and `hA` guarded on `k ≠ 0 → q ≠ 1 →`). -/
theorem succProbability_tfheSignedExtendDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ}
    [NeZero d] [NeZero q] (hk_le : k ≤ k')
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hEven : k ≠ 0 → k < k' → 2 ∣ B) (hBd : k ≠ 0 → k < k' → B ∣ d)
    (hq_odd : k ≠ 0 → k < k' → Odd q)
    (hq_br : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 → k < k' →
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget_in : k ≠ 0 → k' = k → 2 * (2 * B * B_in + (B - 1) * (q % (2 * B))) < q)
    (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : k ≠ 0 → k < k' → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → k < k' → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : k ≠ 0 → q ≠ 1 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hbk : k ≠ 0 → k < k' → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : k ≠ 0 → k < k' → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : k ≠ 0 → k < k' → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : k ≠ 0 → k < k' →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheSignedExtendDecodeErrorGame (k' := k') q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤
      if k = 0 ∨ q = 1 then 0
      else if k < k' then δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk else δ_A := by
  by_cases hk' : k' = 0
  · obtain rfl : k = 0 := by omega
    simp [tfheSignedExtendDecodeErrorGame, hk', Game.succProbability_pure_false]
  by_cases htriv : k = 0 ∨ q = 1
  · simpa only [htriv, ↓reduceIte] using signedExtend_zero_of_trivial hk' hk_le B B_in b_br b_ks
      b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw a ha_lt htriv hEven hBd hflat_margin hbudget_in
  obtain ⟨hk, hq1⟩ := not_or.mp htriv
  simp only [tfheSignedExtendDecodeErrorGame, hk_le, ↓reduceDIte, hk', hk, hq1, or_self, ↓reduceIte]
  by_cases hlt : k < k'
  · simp only [hlt, ↓reduceIte]
    simpa only [signedExtendFail, hk, ↓reduceIte] using succProbability_single_le B b_br
      b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk
      (signedExtendFail hk_le B b_br b_ks b_pf b_out ℓ_out a)
      (hsIn hk hlt) (hS hk hlt) (hA hk hq1) (hbk hk hlt) (hpm hk hlt) (hpb hk hlt) (hks hk hlt)
      fun s_in S a_A e_A cbk ksk hW hS' he_A hcbk hksk => by
        simpa only [signedExtendFail, hk, ↓reduceIte] using
          signedExtend_lt_good hk hlt B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks a
            ha_lt (hEven hk hlt) (hBd hk hlt) (hq_odd hk hlt) (hq_br hk hlt) (hq_ks hk hlt)
            (hq_pf hk hlt) (hq_out hk hlt) (hflat_margin hk hlt) s_in S a_A e_A cbk ksk hW hS'
            he_A hcbk hksk
  · obtain rfl : k' = k := by omega
    simp only [lt_irrefl, ↓reduceIte]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_A => (ThresholdFHE.toOuterMeasure_bind_tail_le
        (err := 0) aErrLaw _ (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) {true} (hA hk hq1) fun e_A he_A =>
        PMF.toOuterMeasure_bind_le _ _ _ fun cbk => PMF.toOuterMeasure_bind_le _ _ _ fun ksk =>
          ?_).trans_eq (by simp)
    rw [show (pure : Bool → PMF Bool) = PMF.pure from rfl]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq]
    rw [ite_eq_right (not_not.mpr fun i => ?_)]
    · exact le_rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [tfheSignedExtend, dite_eq_right (lt_irrefl _),
      show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
    exact encryptsLimb_decode_tight (encryptsLimb_of_lweEncrypt
      (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (ha_lt i))) _)) (hbudget_in hk rfl))

/-- Independent sub-Gaussian specialization of
`succProbability_tfheSignedExtendDecodeErrorGame_le`, allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheSignedExtendDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d] [NeZero q] (hk_le : k ≤ k')
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → q ≠ 1 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_bk : k ≠ 0 → k < k' → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → k < k' → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → k < k' → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → k < k' → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < B)
    (hEven : k ≠ 0 → k < k' → 2 ∣ B) (hBd : k ≠ 0 → k < k' → B ∣ d)
    (hq_odd : k ≠ 0 → k < k' → Odd q)
    (hq_br : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : k ≠ 0 → k < k' → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : k ≠ 0 → k < k' →
      2 * (2 * d * max B_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + W) < q * (d / B))
    (hbudget_in : k ≠ 0 → k' = k → 2 * (2 * B * B_in + (B - 1) * (q % (2 * B))) < q)
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : k ≠ 0 → k < k' → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → k < k' → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    let δ_A := Real.toNNReal ((k : ℝ) *
      (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
    (tfheSignedExtendDecodeErrorGame (k' := k') q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) (bkErrLawOfCoeff val_bk μ_bk)
      (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a).succProbability ≤
      if k = 0 ∨ q = 1 then 0
      else if k < k' then δ_sIn + δ_S + δ_A +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
      else δ_A := by
  intro δ_A
  have hsub_lt : ∀ hk hlt, ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure := fun hk hlt =>
    hsub_A hk (signedExtend_q_ne_one_of_lt
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt ⟨0, Nat.pos_of_ne_zero hk⟩)) (hEven hk hlt))
      (hBd hk hlt) (hflat_margin hk hlt))
  have ht := fun hk hlt => radixSubgaussian_tails B_in B_br B_pf B_ks val_in μ_A μ_A σ_in val_bk
    μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    (fun _ => hsub_lt hk hlt) (fun _ => hsub_lt hk hlt)
    (fun _ => hsub_bk hk hlt) (fun _ => hsub_pm hk hlt) (fun _ => hsub_pb hk hlt)
    (fun _ => hsub_ks hk hlt)
  exact succProbability_tfheSignedExtendDecodeErrorGame_le hk_le B B_in b_br b_ks b_pf b_out
    ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a ha_lt hEven hBd hq_odd hq_br hq_ks
    hq_pf hq_out hflat_margin hbudget_in δ_sIn δ_S δ_A _ _ _ _ hsIn hS
    (fun hk hq1 => (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_A val_in σ_in B_in
      (hsub_A hk hq1) (fun ω i => val_in (ω i)) {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      fun _ hω hall => hω hall).trans_eq (by simp only [δ_A, Fintype.card_fin]))
    (fun hk hlt => (ht hk hlt).2.2.1 hk) (fun hk hlt => (ht hk hlt).2.2.2.1 hk)
    (fun hk hlt => (ht hk hlt).2.2.2.2.1 hk) (fun hk hlt => (ht hk hlt).2.2.2.2.2 hk)

private theorem signedExtend_zero_ct_eq {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d]
    (hk : k ≠ 0) (hk_le : k ≤ k') (h0_lt : 0 < k') (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) :
    (tfheSignedExtend B b_br b_ks b_pf b_out ℓ_out cbk ksk hk_le A).get ⟨0, h0_lt⟩ =
      A ⟨0, Nat.pos_of_ne_zero hk⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  by_cases hlt : m + 1 < k'
  · rw [tfheSignedExtend, dite_eq_left hlt,
      show (Vector.ofFn _).get ⟨0, h0_lt⟩ = _ from Vector.getElem_ofFn h0_lt]; simp
  · rw [tfheSignedExtend, dite_eq_right hlt,
      show (Vector.ofFn _).get ⟨0, h0_lt⟩ = _ from Vector.getElem_ofFn h0_lt]

/-- Narrowing (`k' < k`) is rejected unconditionally by `tfheSignedExtendDecodeErrorGame` with
`succProbability = 1`, preventing sign-destroying truncation from passing with zero error. -/
theorem succProbability_tfheSignedExtendDecodeErrorGame_of_lt
    {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d] [NeZero q] (hlt : k' < k)
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (sInLaw : PMF (Fin n → Bool))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) :
    (tfheSignedExtendDecodeErrorGame (k' := k') q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  simp [tfheSignedExtendDecodeErrorGame, Nat.not_le_of_gt hlt, Game.succProbability, PMF.pure_apply]

/-- Exact `= 1` failure of `tfheSignedExtendDecodeErrorGame` under a unit-limb shift `q / (2 * B)`
on limb `0` of `aErrLaw` (`k ≠ 0`, with `a 0 + 1 < 2 * B`, input decoding budget on limb `0`, and
limb-`0` noise support guarded on `k ≤ k'`; when `k' < k`, failure is unconditional; requires zero
PBS hypotheses). -/
theorem succProbability_tfheSignedExtendDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (B B_in b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a : Fin k → ℕ)
    (ha0 : k ≤ k' → a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < 2 * B)
    (hbudget_in :
      k ≤ k' → 2 * (2 * B * B_in + (a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1) * (q % (2 * B))) < q)
    (hA_supp : k ≤ k' → ∀ e ∈ aErrLaw.support, |e ⟨0, Nat.pos_of_ne_zero hk⟩| ≤ (B_in : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheSignedExtendDecodeErrorGame (k' := k') q B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  intro i0
  by_cases hk_le : k ≤ k'
  · have h0_lt : (0 : ℕ) < k' := lt_of_lt_of_le (Nat.pos_of_ne_zero hk) hk_le
    have hk' : k' ≠ 0 := Nat.ne_of_gt h0_lt
    refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    simp only [tfheSignedExtendDecodeErrorGame, hk_le, ↓reduceDIte, hk', ↓reduceIte]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_A => ?_
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le (err := 0)
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))) _
      (fun e => ∃ e₀, |e₀ i0| ≤ (B_in : ℤ) ∧
        e = Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ))) {false}
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
        obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        exact ⟨e₀, hA_supp hk_le e₀ he₀, rfl⟩)
      fun e_A ⟨e₀, he₀, he_eq⟩ => PMF.toOuterMeasure_bind_le _ _ _ fun cbk =>
        PMF.toOuterMeasure_bind_le _ _ _ fun ksk => ?_).trans_eq (by simp)
    rw [he_eq]
    have hct_eq := signedExtend_zero_ct_eq hk hk_le h0_lt B b_br b_ks b_pf b_out ℓ_out cbk ksk
      (fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) +
          (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ)) i : ZMod q)))
    rw [show (⟨0, Nat.pos_of_ne_zero hk⟩ : Fin k) = i0 from rfl, Function.update_self] at hct_eq
    have hdec0 : ZMod.modulusSwitch (2 * B) ((lweEncrypt (binarySecret q s_in) (a_A i0)
        (((a i0 * (q / (2 * B)) : ℕ) : ZMod q) +
          ((e₀ i0 + ((q / (2 * B) : ℕ) : ℤ) : ℤ) : ZMod q))).phase (binarySecret q s_in)) =
        ((a i0 + 1 : ℕ) : ZMod (2 * B)) := by
      refine encryptsLimb_decode_tight ⟨ha0 hk_le, e₀ i0, ?_, he₀⟩ (hbudget_in hk_le)
      rw [phase_lweEncrypt]
      simp only [Nat.add_mul, Nat.one_mul, Nat.cast_add, Int.cast_add, Int.cast_natCast]; ring
    rw [show (pure : Bool → PMF Bool) = PMF.pure from rfl]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not,
      not_not]
    rw [ite_eq_right fun hall => ?_]
    · exact le_rfl
    have h0 := hall ⟨0, h0_lt⟩
    simp only [hk, Nat.pos_of_ne_zero hk, ↓reduceIte, ↓reduceDIte, hct_eq, hdec0] at h0
    have hv := congrArg ZMod.val
      (h0 : ((a i0 + 1 : ℕ) : ZMod (2 * B)) = ((a i0 : ℕ) : ZMod (2 * B)))
    rw [ZMod.val_natCast_of_lt (ha0 hk_le),
      ZMod.val_natCast_of_lt (Nat.lt_of_succ_lt (ha0 hk_le))] at hv
    exact Nat.succ_ne_self _ hv
  · exact succProbability_tfheSignedExtendDecodeErrorGame_of_lt (Nat.lt_of_not_le hk_le)
      B b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw _ bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a

/-! ### 7. Concrete Non-Degenerate Witnesses and Sharp Boundaries -/

private def witSRCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem witSRCoin_subgaussian :
    HasSubgaussianMGF (fun x : Bool => (witSRCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := by
  simpa [witSRCoin] using PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witSR_tail_lt_one {c : ℕ} (h : 2 * c < 2 ^ 18) :
    Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      < 1 := by
  have hinv : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [NNReal.coe_one]
    exact Real.exp_le_half_pow 18 (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  have hr : (2 : ℝ) * c < (2 : ℝ) ^ 18 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg c)
  norm_num at hr h1 ⊢
  linarith

private theorem witSR_pair_tails_lt_one :
    let t (c : ℕ) := Real.toNNReal ((c : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    (0 : ℝ≥0) + 0 + 2 * t 2 + t (2 * 1 * 30 * 16) + t ((16 + 1) * 30 * 16) +
      t ((16 + 1) * 30 * 16) + t (16 * 30) < 1 := by
  set e : ℝ := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))
  have hinv : e ≤ (1 / 2 : ℝ) ^ 18 :=
    (show e = Real.exp (-18) by norm_num [e]) ▸ Real.exp_le_half_pow 18 (by norm_num)
  have hnn (c : ℝ) (hc : 0 ≤ c) : (Real.toNNReal (c * (2 * e)) : ℝ) = c * (2 * e) :=
    Real.coe_toNNReal _ (mul_nonneg hc (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  dsimp only
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_zero, NNReal.coe_ofNat]
  rw [hnn _ (by norm_num), hnn _ (by norm_num), hnn _ (by norm_num), hnn _ (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2 * (17764 : ℝ))
  norm_num at h1 ⊢
  linarith

private theorem witSR_single_tails_lt_one :
    let t (c : ℕ) := Real.toNNReal ((c : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    (0 : ℝ≥0) + 0 + t 2 + t (2 * 1 * 30 * 16) + t ((16 + 1) * 30 * 16) +
      t ((16 + 1) * 30 * 16) + t (16 * 30) < 1 := by
  refine lt_of_le_of_lt ?_ witSR_pair_tails_lt_one
  dsimp only
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

private noncomputable def witSR_sIn : PMF (Fin 1 → Bool) := PMF.pure ![true]
private noncomputable def witSR_sRLWE : PMF (Negacyclic ℤ 16) :=
  PMF.pure (Negacyclic.ofCoeffs fun i => if i.val = 0 then 1 else 0)
private noncomputable def witSR_muBool : PMF Bool := PMF.uniformOfFintype Bool

private theorem witSR_supps :
    (∀ s ∈ witSR_sIn.support, BitString.weight s ≤ 1) ∧
    (∀ S ∈ witSR_sRLWE.support, ∀ r, |S.coeffs r| ≤ (1 : ℤ)) ∧
    (∀ e ∈ ((PMF.pi fun _ : Fin 2 => witSR_muBool).map fun ω i => witSRCoin (ω i)).support,
      ∀ i, |e i| ≤ (5 : ℤ)) ∧
    (∀ err ∈ (bkErrLawOfCoeff witSRCoin
      (fun (_ : Fin 1) (_ : RGSWCoeffIdx 16 30) => witSR_muBool)).support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ 5 ∧ |(err.2 i j).coeffs r| ≤ 5) ∧
    (∀ err ∈ (pfksErrLawOfCoeff witSRCoin
      (fun (_ : Fin 17 × Fin 30 × Fin 16) => witSR_muBool)).support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ 5) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ 5) ∧
    (∀ err ∈ ((PMF.pi fun _ : Fin 16 × Fin 30 => witSR_muBool).map fun ω j r =>
      witSRCoin (ω (j, r))).support, ∀ j r, |err j r| ≤ (5 : ℤ)) := by
  have hc (b : Bool) : |witSRCoin b| ≤ (5 : ℤ) := by cases b <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [(PMF.mem_support_pure_iff _ _).mp hs]
    decide
  · intro S hS r
    rw [(PMF.mem_support_pure_iff _ _).mp hS, Negacyclic.coeffs_ofCoeffs]
    split_ifs <;> simp
  · intro e he i
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact hc _
  · intro err herr i j r
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨hc _, hc _⟩
  · intro err herr
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨fun _ _ _ => hc _, fun _ _ => hc _⟩
  · intro err herr j r
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact hc _

private theorem witSR_fm_max :
    let B_fd := fullDomainPBSNoiseBound 1 16 1 30 5 1 1 30 5 1 30 5 1 30
    2 * (2 * 16 * max 5 B_fd + (2 * 4 - 1) * (16 / 4) * (1073741823 % 8)) +
      1073741823 * (1 + 1) < 1073741823 * (16 / 4) := by decide

-- W1a: `tfheSignedSignBit` and `tfheSignedNeg` at `n = 1, d = 16, B = 4, k = 2, q = 2 ^ 30 - 1`,
-- `b = 1, ℓ = 30`, fair `±1` Rademacher coins (`σ = 1, B_err = 5`): `< 1` tails + `= 1` shift.
private example :
    let q : ℕ := 1073741823
    let eA := (PMF.pi fun _ : Fin 2 => witSR_muBool).map fun ω i => witSRCoin (ω i)
    let bk := bkErrLawOfCoeff witSRCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 16 30) => witSR_muBool)
    let pf := pfksErrLawOfCoeff witSRCoin (fun (_ : Fin 17 × Fin 30 × Fin 16) => witSR_muBool)
    let ks := (PMF.pi fun _ : Fin 16 × Fin 30 => witSR_muBool).map fun ω j r => witSRCoin (ω (j, r))
    (tfheSignedSignBitDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE eA bk pf pf ks
      ![0, 1]).succProbability < 1 ∧
    (tfheSignedSignBitDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE
      (eA.map fun e => Function.update e ⟨1, by decide⟩ (e ⟨1, by decide⟩ + ((q / 8 : ℕ) : ℤ)))
      bk pf pf ks ![0, 1]).succProbability = 1 ∧
    (tfheSignedNegDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE eA bk pf pf ks
      ![0, 2]).succProbability < 1 ∧
    (tfheSignedNegDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE
      (eA.map fun e => Function.update e ⟨0, by decide⟩ (e ⟨0, by decide⟩ + ((q / 8 : ℕ) : ℤ)))
      bk pf pf ks ![0, 2]).succProbability = 1 := by
  intro q eA bk pf ks
  obtain ⟨hs, hS, hA, hbk, hpf, hks⟩ := witSR_supps
  have hsb := succProbability_tfheSignedSignBitDecodeErrorGame_le_of_subgaussian
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    (fun _ => witSRCoin_subgaussian) (fun _ _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) ![0, 1] (by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => witSR_fm_max) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have hsb1 := succProbability_tfheSignedSignBitDecodeErrorGame_shift_eq_one
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2) (by decide)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE eA bk pf pf ks ![0, 1] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    witSR_fm_max hs hS (fun e he => hA e he _) hbk hpf hpf hks
  have hng := succProbability_tfheSignedNegDecodeErrorGame_le_of_subgaussian
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) ![0, 2] (by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have hng1 := succProbability_tfheSignedNegDecodeErrorGame_shift_eq_one
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2) (by decide)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE eA bk pf pf ks ![0, 2] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hs hS hA hbk hpf hpf hks
  refine ⟨lt_of_le_of_lt hsb (lt_of_le_of_lt ?_ witSR_single_tails_lt_one), hsb1,
    lt_of_le_of_lt hng (by
      have ht := witSR_single_tails_lt_one
      norm_num at ht ⊢
      exact ht), hng1⟩
  norm_num only [OfNat.ofNat_ne_zero, ↓reduceIte]
  gcongr
  exact le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)

-- W1b: `tfheSignedSub` and `tfheSignedExtend` (`2 → 3` of `-6`) at the same parameters:
-- `< 1` sub-Gaussian tails and exact `= 1` limb-`0` shift failures.
private example :
    let q : ℕ := 1073741823
    let eA := (PMF.pi fun _ : Fin 2 => witSR_muBool).map fun ω i => witSRCoin (ω i)
    let bk := bkErrLawOfCoeff witSRCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 16 30) => witSR_muBool)
    let pf := pfksErrLawOfCoeff witSRCoin (fun (_ : Fin 17 × Fin 30 × Fin 16) => witSR_muBool)
    let ks := (PMF.pi fun _ : Fin 16 × Fin 30 => witSR_muBool).map fun ω j r => witSRCoin (ω (j, r))
    (tfheSignedSubDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE eA eA bk pf pf ks
      ![0, 0] ![0, 2]).succProbability < 1 ∧
    (tfheSignedSubDecodeErrorGame q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE
      (eA.map fun e => Function.update e ⟨0, by decide⟩ (e ⟨0, by decide⟩ + ((q / 8 : ℕ) : ℤ)))
      eA bk pf pf ks ![0, 0] ![0, 2]).succProbability = 1 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 3) q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE eA bk pf pf ks
      ![2, 2]).succProbability < 1 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 3) q 4 1 1 1 1 30 witSR_sIn witSR_sRLWE
      (eA.map fun e => Function.update e ⟨0, by decide⟩ (e ⟨0, by decide⟩ + ((q / 8 : ℕ) : ℤ)))
      bk pf pf ks ![2, 2]).succProbability = 1 := by
  intro q eA bk pf ks
  obtain ⟨hs, hS, hA, hbk, hpf, hks⟩ := witSR_supps
  have hsub := succProbability_tfheSignedSubDecodeErrorGame_le_of_subgaussian
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE witSRCoin (fun _ => witSR_muBool)
    (fun _ => witSR_muBool) 1 witSRCoin (fun _ _ => witSR_muBool) 1 witSRCoin
    (fun _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1 witSRCoin
    (fun _ => witSR_muBool) 1 (fun _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) ![0, 0] ![0, 2] (by decide) (by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have hsub1 := succProbability_tfheSignedSubDecodeErrorGame_shift_eq_one
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2) (by decide)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE eA eA bk pf pf ks ![0, 0] ![0, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hs hS hA hA hbk hpf hpf hks
  have hext := succProbability_tfheSignedExtendDecodeErrorGame_le_of_subgaussian
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2) (k' := 3)
    (by decide) 4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    (fun _ _ _ => witSRCoin_subgaussian) (fun _ _ _ _ => witSRCoin_subgaussian)
    (fun _ _ _ => witSRCoin_subgaussian) (fun _ _ _ => witSRCoin_subgaussian)
    (fun _ _ _ => witSRCoin_subgaussian) ![2, 2] (by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => witSR_fm_max)
    (fun _ h => absurd h (by decide)) 0 0
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have hext1 := succProbability_tfheSignedExtendDecodeErrorGame_shift_eq_one
    (n := 1) (d := 16) (q := q) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2) (k' := 3)
    (by decide) 4 5 1 1 1 1 30 witSR_sIn witSR_sRLWE eA bk pf pf ks ![2, 2]
    (fun _ => by decide) (fun _ => by decide) (fun _ e he => hA e he _)
  exact ⟨lt_of_le_of_lt hsub (by
      have ht := witSR_pair_tails_lt_one
      norm_num at ht ⊢
      exact ht), hsub1,
    lt_of_le_of_lt hext (by
      have ht := witSR_single_tails_lt_one
      norm_num [show q ≠ 1 by decide] at ht ⊢
      exact ht), hext1⟩

-- W2a: Sharp boundaries — `k = 0` (`= 0` at `B = 0`, even `q = 4`, non-divisible `d = 3`),
-- `k = 0 < k' = 2` Extend (`= 0`, arbitrary unbounded laws), un-short-circuited
-- `0 < k = k' = 2` Extend (`b = ℓ = 0`, even `q = 108`, `d = 3`, `< 1` tail + `= 1` shift),
-- and `q = 1, B = 1, k = k' = 1` Extend (`= 0`, arbitrary unbounded `a1`).
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 3))
    (a0 b0 : PMF (Fin 0 → ℤ))
    (bk0 : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 3) × (Fin 2 → Fin 1 → Negacyclic ℤ 3)))
    (pf0 : PMF ((Fin 3 → Fin 1 → Negacyclic ℤ 3) × (Fin 1 → Negacyclic ℤ 3)))
    (ks0 : PMF (Fin 3 → Fin 1 → ℤ)) :
    let e2 := (PMF.pi fun _ : Fin 2 => witSR_muBool).map fun ω i => witSRCoin (ω i)
    (tfheSignedSignBitDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw a0 bk0 pf0 pf0 ks0
      Fin.elim0).succProbability = 0 ∧
    (tfheSignedNegDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw a0 bk0 pf0 pf0 ks0
      Fin.elim0).succProbability = 0 ∧
    (tfheSignedSubDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw a0 b0 bk0 pf0 pf0 ks0
      Fin.elim0 Fin.elim0).succProbability = 0 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 0) 4 0 0 0 0 1 1 sInLaw sRLWELaw a0 bk0 pf0 pf0 ks0
      Fin.elim0).succProbability = 0 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 2) 4 0 0 0 0 1 1 sInLaw sRLWELaw a0 bk0 pf0 pf0 ks0
      Fin.elim0).succProbability = 0 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 2) 108 4 0 0 0 0 1 sInLaw sRLWELaw e2 bk0 pf0 pf0 ks0
      ![2, 2]).succProbability < 1 ∧
    (tfheSignedExtendDecodeErrorGame (k' := 2) 108 4 0 0 0 0 1 sInLaw sRLWELaw
      (e2.map fun e => Function.update e ⟨0, by decide⟩ (e ⟨0, by decide⟩ + ((108 / 8 : ℕ) : ℤ)))
      bk0 pf0 pf0 ks0 ![2, 2]).succProbability = 1 ∧
    ∀ a1 : PMF (Fin 1 → ℤ),
      (tfheSignedExtendDecodeErrorGame (k' := 1) 1 1 0 0 0 0 1 sInLaw sRLWELaw a1
        bk0 pf0 pf0 ks0 ![0]).succProbability = 0 := by
  intro e2
  have he2_tail : e2.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (5 : ℤ)} ≤
      Real.toNNReal (((2 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) :=
    (PMF.toOuterMeasure_map_pi_le_of_subgaussian (fun _ : Fin 2 => witSR_muBool) witSRCoin 1 5
      (fun _ => witSRCoin_subgaussian) (fun ω i => witSRCoin (ω i))
      {e | ¬ ∀ i, |e i| ≤ (5 : ℤ)} fun _ hω hall => hω hall).trans_eq (by simp)
  have hext_eq := succProbability_tfheSignedExtendDecodeErrorGame_le
    (n := 2) (d := 3) (q := 108) (ℓ_br := 1) (ℓ_ks := 1) (ℓ_pf := 1) (k := 2) (k' := 2) le_rfl
    4 5 0 0 0 0 1 0 0 0 0 0 sInLaw sRLWELaw e2 bk0 pf0 pf0 ks0 ![2, 2] (by decide) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ _ => by decide)
    0 0 _ 0 0 0 0 (by simp) (by simp) (fun _ _ => he2_tail) (by simp) (by simp) (by simp) (by simp)
  have hext_eq1 := succProbability_tfheSignedExtendDecodeErrorGame_shift_eq_one
    (n := 2) (d := 3) (q := 108) (ℓ_br := 1) (ℓ_ks := 1) (ℓ_pf := 1) (k := 2) (k' := 2)
    (by decide) 4 5 0 0 0 0 1 sInLaw sRLWELaw e2 bk0 pf0 pf0 ks0 ![2, 2]
    (fun _ => by decide) (fun _ => by decide) (fun _ e he => witSR_supps.2.2.1 e he _)
  have h0k := succProbability_tfheSignedExtendDecodeErrorGame_le (k := 0) (k' := 2) (d := 3)
    (q := 4) (by decide) 0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw a0 bk0 pf0 pf0 ks0 Fin.elim0
    (fun i => i.elim0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) 0 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)
  refine ⟨by simp [tfheSignedSignBitDecodeErrorGame, Game.succProbability_pure_false],
    by simp [tfheSignedNegDecodeErrorGame, Game.succProbability_pure_false],
    by simp [tfheSignedSubDecodeErrorGame, Game.succProbability_pure_false],
    by simp [tfheSignedExtendDecodeErrorGame, Game.succProbability_pure_false],
    nonpos_iff_eq_zero.mp (by simpa only [true_or, ↓reduceIte] using h0k),
    lt_of_le_of_lt (by simpa only [OfNat.ofNat_ne_zero, show (108 : ℕ) ≠ 1 by decide, or_self,
      lt_irrefl, ↓reduceIte] using hext_eq) (witSR_tail_lt_one (c := 2) (by decide)),
    hext_eq1, fun a1 => nonpos_iff_eq_zero.mp (by
      have h := succProbability_tfheSignedExtendDecodeErrorGame_le (k := 1) (k' := 1) (d := 3)
        (q := 1) le_rfl 1 0 0 0 0 0 1 0 0 0 0 0 sInLaw sRLWELaw a1 bk0 pf0 pf0 ks0 ![0] (by decide)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by decide)
        0 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      simpa only [or_true, ↓reduceIte] using h)⟩

-- W2b: MSB-only `SignBit` (unbounded non-MSB noise `e0 : ℤ`).
private example (e0 : ℤ) :
    let eMSB : PMF (Fin 2 → ℤ) := PMF.pure ![e0, 0]
    let bk := bkErrLawOfCoeff witSRCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 16 30) => witSR_muBool)
    let pf := pfksErrLawOfCoeff witSRCoin (fun (_ : Fin 17 × Fin 30 × Fin 16) => witSR_muBool)
    let ks := (PMF.pi fun _ : Fin 16 × Fin 30 => witSR_muBool).map fun ω j r => witSRCoin (ω (j, r))
    (tfheSignedSignBitDecodeErrorGame 1073741823 4 1 1 1 1 30 witSR_sIn witSR_sRLWE eMSB bk pf pf
      ks ![0, 1]).succProbability < 1 := by
  intro eMSB bk pf ks
  obtain ⟨hs, hS, _, hbk, hpf, hks⟩ := witSR_supps
  have z {α : Type} {p : PMF α} {P : α → Prop} (h : ∀ x ∈ p.support, P x) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp h
  have hsb := succProbability_tfheSignedSignBitDecodeErrorGame_le
    (n := 1) (d := 16) (q := 1073741823) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2)
    4 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn witSR_sRLWE eMSB bk pf pf ks ![0, 1] (by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => witSR_fm_max)
    0 0 0 0 0 0 0 (fun _ => z hs) (fun _ => z hS)
    (fun _ => z fun e he => by
      rw [(PMF.mem_support_pure_iff _ _).mp he]
      norm_num)
    (fun _ => z hbk) (fun _ => z hpf) (fun _ => z hpf) (fun _ => z hks)
  exact lt_of_le_of_lt hsb (by norm_num)

-- W2c: Odd radix `B = 3` (`d = 15`) on `Neg_le` (no `2 ∣ B` required).
private example :
    let eO := (PMF.pi fun _ : Fin 2 => witSR_muBool).map fun ω i => witSRCoin (ω i)
    let bk := bkErrLawOfCoeff witSRCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 15 30) => witSR_muBool)
    let pf := pfksErrLawOfCoeff witSRCoin (fun (_ : Fin 16 × Fin 30 × Fin 15) => witSR_muBool)
    let ks := (PMF.pi fun _ : Fin 15 × Fin 30 => witSR_muBool).map fun ω j r => witSRCoin (ω (j, r))
    (tfheSignedNegDecodeErrorGame 1073741823 3 1 1 1 1 30 witSR_sIn (PMF.pure 1) eO bk pf pf ks
      ![1, 2]).succProbability < 1 := by
  have hs0 := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witSR_supps.1
  have hS0 := ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun S hS' =>
    (PMF.mem_support_pure_iff (1 : Negacyclic ℤ 15) S).mp hS' ▸ Negacyclic.abs_one_coeffs_le
  have hng := succProbability_tfheSignedNegDecodeErrorGame_le_of_subgaussian
    (n := 1) (d := 15) (q := 1073741823) (ℓ_br := 30) (ℓ_ks := 30) (ℓ_pf := 30) (k := 2)
    3 5 1 1 1 1 30 1 1 5 5 5 witSR_sIn (PMF.pure 1) witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    witSRCoin (fun _ => witSR_muBool) 1 witSRCoin (fun _ => witSR_muBool) 1
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) (fun _ _ => witSRCoin_subgaussian)
    (fun _ _ => witSRCoin_subgaussian) ![1, 2] (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) 0 0 (fun _ => hs0) (fun _ => hS0)
  have hodd_lt :
      let t (c : ℕ) := Real.toNNReal ((c : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
      (0 : ℝ≥0) + 0 + t 2 + t (2 * 1 * 30 * 15) + t ((15 + 1) * 30 * 15) +
        t ((15 + 1) * 30 * 15) + t (15 * 30) < 1 :=
    lt_of_le_of_lt (by dsimp only; gcongr <;> norm_num) witSR_single_tails_lt_one
  exact lt_of_le_of_lt hng (by norm_num at hodd_lt ⊢; exact hodd_lt)

-- W2d: Narrowing (`k' < k`) vs equal-width (`k = k' = 2`) at `B = 4, q = 65, B_in = 3`:
-- narrowing `k = 2 → k' = 1` on `![2, 0]` (`+2`) and `![1, 3]` (`-3`) fails with exact
-- `succProbability = 1`, narrowing `k = 2 → k' = 0` under `shift_eq_one` needs neither `k' ≠ 0`
-- nor `B`/`aErrLaw` bounds, while `k = k' = 2` under bounded noise `|e i| ≤ 3` succeeds with `= 0`.
private example (sInLaw : PMF (Fin 1 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 16))
    (bk : PMF ((Fin 1 → Fin 1 → Negacyclic ℤ 16) × (Fin 1 → Fin 1 → Negacyclic ℤ 16)))
    (pf : PMF ((Fin 16 → Fin 1 → Negacyclic ℤ 16) × (Fin 1 → Negacyclic ℤ 16)))
    (ks : PMF (Fin 16 → Fin 1 → ℤ)) :
    let eA : PMF (Fin 2 → ℤ) := PMF.pure ![3, -3]
    (tfheSignedExtendDecodeErrorGame (k := 2) (k' := 1) 65 4 0 0 0 0 1 sInLaw sRLWELaw eA bk pf pf
      ks ![2, 0]).succProbability = 1 ∧
    (tfheSignedExtendDecodeErrorGame (k := 2) (k' := 1) 65 4 0 0 0 0 1 sInLaw sRLWELaw eA bk pf pf
      ks ![1, 3]).succProbability = 1 ∧
    (∀ aAny : PMF (Fin 2 → ℤ),
      (tfheSignedExtendDecodeErrorGame (k := 2) (k' := 0) 65 0 0 0 0 0 1 sInLaw sRLWELaw
        (aAny.map fun e => Function.update e ⟨0, by decide⟩ (e ⟨0, by decide⟩ + ((65 / 0 : ℕ) : ℤ)))
        bk pf pf ks ![2, 0]).succProbability = 1) ∧
    (tfheSignedExtendDecodeErrorGame (k := 2) (k' := 2) 65 4 0 0 0 0 1 sInLaw sRLWELaw eA bk pf pf
      ks ![2, 0]).succProbability = 0 := by
  intro eA
  have h0 := succProbability_tfheSignedExtendDecodeErrorGame_le
    (n := 1) (d := 16) (q := 65) (ℓ_br := 1) (ℓ_ks := 1) (ℓ_pf := 1) (k := 2) (k' := 2) le_rfl
    4 3 0 0 0 0 1 0 0 0 0 0 sInLaw sRLWELaw eA bk pf pf ks ![2, 0] (by decide) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ _ => by decide)
    0 0 0 0 0 0 0 (by simp) (by simp)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he i => by
      rw [(PMF.mem_support_pure_iff _ _).mp he]; fin_cases i <;> decide)
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨succProbability_tfheSignedExtendDecodeErrorGame_of_lt (by decide) 4 0 0 0 0 1 sInLaw
      sRLWELaw eA bk pf pf ks ![2, 0],
    succProbability_tfheSignedExtendDecodeErrorGame_of_lt (by decide) 4 0 0 0 0 1 sInLaw sRLWELaw
      eA bk pf pf ks ![1, 3],
    fun aAny => succProbability_tfheSignedExtendDecodeErrorGame_shift_eq_one
      (n := 1) (d := 16) (q := 65) (ℓ_br := 1) (ℓ_ks := 1) (ℓ_pf := 1) (k := 2) (k' := 0)
      (by decide) 0 0 0 0 0 0 1 sInLaw sRLWELaw aAny bk pf pf ks ![2, 0]
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)),
    nonpos_iff_eq_zero.mp (by simpa only [OfNat.ofNat_ne_zero, show (65 : ℕ) ≠ 1 by decide,
      or_self, lt_irrefl, ↓reduceIte] using h0)⟩

end Cslib.Crypto.RLWE.TFHE
