/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixDiv
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Nat.OfDigits
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for TFHE Radix-`2 ^ w` Restoring Division

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixDiv`, defining a probabilistic decoding-error
game, tail union bound, independent sub-Gaussian specialization, and exact `= 1` limb-`0`
noise-shift failure sharpness for `k`-limb unsigned restoring radix-`2 ^ w` division and remainder
(`tfheRadixDivMod`) (background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013],
[Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game (`tfheRadixDivModDecodeErrorGame`)**: samples binary LWE secret `s_in`,
   integer RLWE secret `S`, independent per-limb masks and error vectors `(a_A, e_A)` and
   `(a_B, e_B)`, circuit-bootstrapping key `cbk`, and key-switching key `ksk` when `w ≠ 0` and
   `k ≠ 0`, and returns `true` iff any decoded quotient or remainder limb disagrees with the
   expected `(quot, rem)` digits (covering both `b_val ≠ 0` and totalized division by zero
   `b_val = 0`, where `quot = (2 ^ w) ^ k - 1` and `rem = a_val`). When `w = 0 ∨ k = 0`, returns
   `pure false` with zero sampling, matching `tfheRadixDivMod`'s `w * k = 0` fast path.
2. **Union bound and independent sub-Gaussian specialization**: reuses `margin_of_flat_margin`,
   `toOuterMeasure_radixPairNoCin_le`, `radixSubgaussian_tails`, `validFDPBSKeys_of_parts`, and
   `encryptsLimb_of_lweEncrypt` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArithNoise.lean`, keeping every key,
   secret, operand, divisibility, parity, and margin hypothesis guarded by `w ≠ 0 → k ≠ 0 →`,
   guarding operand digit bounds by `w ≠ 0 →`, deriving the standard PBS margin from
   `hflat_margin` (since `w ≠ 0` gives `2 ≤ 2 ^ w`), and allowing `σ_* = 0` without positivity
   hypotheses.
3. **Exact `= 1` limb-`0` shift failure sharpness**: shifting limb `0` of `aErrLaw` by
   `((q / (2 * 2 ^ w) : ℕ) : ℤ)` increments `a_val` by `1` with zero extra rounding noise
   (via `Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ`), forcing failure probability `1`
   with no extra condition on `a` or `b` (both `b_val ≠ 0`, where `b_val * q + r = a_val` determines
   `a_val`, and totalized `b_val = 0`, where `r = a_val`, strictly change).

## Scope

* All upper bounds feed the deterministic guarantee of `tfheRadixDivMod_decode_correct` with
  independent randomness conditional on `(s_in, S)`.
* `[NeZero d]` is required because `tfheRadixDivMod` uses `fullDomainPBS`; `[NeZero q]` stays on
  the game for uniform mask sampling, while `Odd q`, `2 ^ w ∣ d`, and `hflat_margin` are guarded
  by `w ≠ 0 → k ≠ 0 →` (and `hmargin` is omitted entirely since `w ≠ 0` implies `2 ≤ 2 ^ w`).
* When `w = 0 ∨ k = 0`, the game returns `pure false` and the failure probability is `≤ 0`.
* In `succProbability_tfheRadixDivModDecodeErrorGame_shift_eq_one`, `a 0 + 1 < 2 ^ w` implies
  `w ≠ 0`, so no separate `hw : w ≠ 0` premise is taken.
* Sub-Gaussian theorems allow `σ_* = 0` without positivity hypotheses: at `σ = 0`, Lean's division
  gives `-t ^ 2 / 0 = 0`, reducing each per-coordinate tail to `2 * exp 0 = 2`.
* The game definition is `noncomputable`. Runtime certificates, variance-based noise bounds, signed
  division, and computational or circular security assumptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModDecodeErrorGame`: decoding-error game for
  `tfheRadixDivMod`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixDivModDecodeErrorGame_le`: tail union bound on
  `tfheRadixDivModDecodeErrorGame` with sharp `w ≠ 0 → k ≠ 0 →` guards.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixDivModDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization allowing `σ_* = 0` without positivity hypotheses.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixDivModDecodeErrorGame_shift_eq_one`: exact
  `= 1` failure probability under a unit-limb shift `q / (2 * 2 ^ w)` on limb `0` of `aErrLaw`.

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

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for `tfheRadixDivMod`: returns `true` iff any quotient or
remainder output limb fails to match the canonical base-`2 ^ w` digits of the expected `(quot, rem)`
pair (`(a_val / b_val, a_val % b_val)` when `b_val ≠ 0`, and `((2 ^ w) ^ k - 1, a_val)` when
`b_val = 0`) under `ZMod.modulusSwitch (2 * 2 ^ w)`. When `w = 0 ∨ k = 0`, returns `pure false`
with zero sampling. -/
@[expose] noncomputable def tfheRadixDivModDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) : Game :=
  if w = 0 ∨ k = 0 then pure false
  else do
    let B := 2 ^ w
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
    let a_val := Nat.ofDigits B (List.ofFn a)
    let b_val := Nat.ofDigits B (List.ofFn b)
    let expQ := if b_val = 0 then B ^ k - 1 else a_val / b_val
    let expR := if b_val = 0 then a_val else a_val % b_val
    let res := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a) (mk a_B e_B b)
    pure (decide (¬ ((∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
          (((expQ / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
      (∀ i : Fin k,
        ZMod.modulusSwitch (2 * B) ((res.2.get i).phase (binarySecret q s_in)) =
          (((expR / B ^ i.val) % B : ℕ) : ZMod (2 * B))))))

/-! ### 2. Private Helpers -/

private abbrev divModFail {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ) (a b : Fin k → ℕ) (s_in : Fin n → Bool)
    (A B_ct : Fin k → LWECiphertext n q) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Bool :=
  let B := 2 ^ w
  let a_val := Nat.ofDigits B (List.ofFn a)
  let b_val := Nat.ofDigits B (List.ofFn b)
  let expQ := if b_val = 0 then B ^ k - 1 else a_val / b_val
  let expR := if b_val = 0 then a_val else a_val % b_val
  let res := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
  decide (¬ ((∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
        (((expQ / B ^ i.val) % B : ℕ) : ZMod (2 * B))) ∧
    (∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.2.get i).phase (binarySecret q s_in)) =
        (((expR / B ^ i.val) % B : ℕ) : ZMod (2 * B)))))

private theorem ofDigits_eq_of_decode_eq {B k N : ℕ} {out : Fin k → ℕ}
    (hout : ∀ i, out i < B) (hN : N < B ^ k)
    (hdec : ∀ i : Fin k, (out i : ZMod (2 * B)) = (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))) :
    Nat.ofDigits B (List.ofFn out) = N := by
  cases k with
  | zero => exact (by simpa only [pow_zero, Nat.lt_one_iff] using hN : N = 0).symm
  | succ k =>
    have hBpos : 0 < B := Nat.zero_lt_of_lt (hout ⟨0, Nat.succ_pos k⟩)
    obtain ⟨t, ht, ht_val⟩ := Nat.exists_ofDigits_ofFn hN
    have heq : out = t := funext fun i => by
      have hval := congrArg ZMod.val (hdec i)
      have ho_lt : out i < 2 * B := lt_of_lt_of_le (hout i) (Nat.le_mul_of_pos_left _ two_pos)
      have hm_lt : (N / B ^ i.val) % B < 2 * B :=
        lt_of_lt_of_le (Nat.mod_lt _ hBpos) (Nat.le_mul_of_pos_left _ two_pos)
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ho_lt, Nat.mod_eq_of_lt hm_lt] at hval
      rw [hval, ← ht_val, Nat.ofDigits_ofFn_div_mod t ht i]
    rw [heq, ht_val]

private theorem divMod_margin_of_flat {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    {w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ} (hw : w ≠ 0)
    (hflat :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) :
    d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q :=
  margin_of_flat_margin (B_in := 0)
    (by simpa using Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero hw))
    (flatMargin_mono (by
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      have h1 : B_fd ≤ max B_in B_fd + 2 * B_fd :=
        (le_max_right B_in B_fd).trans (Nat.le_add_right _ _)
      simpa only [mul_zero, zero_add] using h1) hflat)

/-! ### 3. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Shift -/

/-- Tail union bound on `tfheRadixDivModDecodeErrorGame`: every key, secret, operand, divisibility,
parity, and margin hypothesis is guarded by `w ≠ 0 → k ≠ 0 →`, operand digit bounds are guarded by
`w ≠ 0 →`, and the standard PBS margin is derived from `hflat_margin` whenever `w ≠ 0`. -/
theorem succProbability_tfheRadixDivModDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q]
    (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ)
    (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
    (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
    (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : w ≠ 0 → k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w))
    (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : w ≠ 0 → k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : w ≠ 0 → k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : w ≠ 0 → k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : w ≠ 0 → k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : w ≠ 0 → k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : w ≠ 0 → k ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixDivModDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hwk : w = 0 ∨ k = 0
  · simp [tfheRadixDivModDecodeErrorGame, hwk]
  · obtain ⟨hw, hk⟩ := not_or.mp hwk
    simp only [tfheRadixDivModDecodeErrorGame, hwk, ↓reduceIte]
    refine (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) (2 ^ w) b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true}
      (divModFail w b_br b_ks b_pf b_out ℓ_out a b)
      (hsIn hw hk) (hS hw hk) (hA hw hk) (hB_err hw hk)
      (hbk hw hk) (hpm hw hk) (hpb hw hk) (hks hw hk) ?_).trans_eq (by
        simp only [ENNReal.coe_add])
    intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
    have hm := divMod_margin_of_flat hw (hflat_margin hw hk)
    have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (Nat.add_le_add_left hW 1)) _) (hflat_margin hw hk)
    obtain ⟨qd, rd, hq_lt, hr_lt, hq_dec, hr_dec, hdiv, hzero⟩ :=
      tfheRadixDivMod_decode_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ _ => hBd hw hk) s_in cbk ksk
        (fun _ _ => validFDPBSKeys_of_parts (hq_odd hw hk) (hq_br hw hk) (hq_ks hw hk)
          (hq_pf hw hk) (hq_out hw hk) hW hS' hcbk hksk hm)
        (fun _ _ => hfw) _ _ a b (ha_lt hw) (hb_lt hw)
        (fun _ _ i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt hw i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_A i))
        (fun _ _ i => encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (hb_lt hw i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_B i))
    have hq_eq : Nat.ofDigits (2 ^ w) (List.ofFn qd) =
        if Nat.ofDigits (2 ^ w) (List.ofFn b) = 0 then (2 ^ w) ^ k - 1
        else Nat.ofDigits (2 ^ w) (List.ofFn a) / Nat.ofDigits (2 ^ w) (List.ofFn b) := by
      by_cases hb0 : Nat.ofDigits (2 ^ w) (List.ofFn b) = 0
      · simpa only [hb0, ↓reduceIte] using (hzero hb0).1
      · simpa only [hb0, ↓reduceIte] using (hdiv hb0).1
    have hr_eq : Nat.ofDigits (2 ^ w) (List.ofFn rd) =
        if Nat.ofDigits (2 ^ w) (List.ofFn b) = 0 then Nat.ofDigits (2 ^ w) (List.ofFn a)
        else Nat.ofDigits (2 ^ w) (List.ofFn a) % Nat.ofDigits (2 ^ w) (List.ofFn b) := by
      by_cases hb0 : Nat.ofDigits (2 ^ w) (List.ofFn b) = 0
      · simpa only [hb0, ↓reduceIte] using (hzero hb0).2
      · simpa only [hb0, ↓reduceIte] using (hdiv hb0).2
    simp only [divModFail, Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact ⟨fun i => (hq_dec i).trans (by rw [← hq_eq, Nat.ofDigits_ofFn_div_mod qd hq_lt i]),
      fun i => (hr_dec i).trans (by rw [← hr_eq, Nat.ofDigits_ofFn_div_mod rd hr_lt i])⟩

/-- Independent sub-Gaussian specialization of
`succProbability_tfheRadixDivModDecodeErrorGame_le`, allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheRadixDivModDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : w ≠ 0 → k ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : w ≠ 0 → k ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : w ≠ 0 → k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : w ≠ 0 → k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : w ≠ 0 → k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : w ≠ 0 → k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ)
    (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
    (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
    (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : w ≠ 0 → k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w))
    (δ_sIn δ_S : ℝ≥0)
    (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixDivModDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S +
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
  by_cases hwk : w = 0 ∨ k = 0
  · refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp [tfheRadixDivModDecodeErrorGame, hwk]
  · obtain ⟨hw, hk⟩ := not_or.mp hwk
    obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
      val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
      (hsub_A hw) (hsub_B hw) (hsub_bk hw) (hsub_pm hw) (hsub_pb hw) (hsub_ks hw)
    refine (succProbability_tfheRadixDivModDecodeErrorGame_le
      (n := n) (d := d) (q := q) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks) (ℓ_pf := ℓ_pf) (k := k)
      w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
      sInLaw sRLWELaw _ _ _ _ _ _ a b ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out
      hflat_margin δ_sIn δ_S _ _ _ _ _ _ hsIn hS
      (fun _ => hA') (fun _ => hB') (fun _ => hbk') (fun _ => hpm') (fun _ => hpb')
      (fun _ => hks')).trans_eq ?_
    simp only [hwk, ↓reduceIte]
    ring

/-- Exact `= 1` failure of `tfheRadixDivModDecodeErrorGame` under a unit-limb shift
`q / (2 * 2 ^ w)` on limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < 2 ^ w`, which implies `w ≠ 0`).
Holds with no extra condition on `a` or `b`, covering both normal (`b_val ≠ 0`) and totalized
(`b_val = 0`) division. -/
theorem succProbability_tfheRadixDivModDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < 2 ^ w)
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w))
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
    (tfheRadixDivModDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hw : w ≠ 0 := fun h0 => by
    simp only [h0, pow_zero] at ha0
    omega
  have hwk : ¬ (w = 0 ∨ k = 0) := not_or.mpr ⟨hw, hk⟩
  have hmargin := divMod_margin_of_flat hw hflat_margin
  unfold tfheRadixDivModDecodeErrorGame
  dsimp only
  rw [ite_eq_right hwk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk (2 ^ w) B_in b_br
    b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b (divModFail w b_br b_ks b_pf b_out ℓ_out a b)
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  obtain ⟨qd', rd', hq'_lt, hr'_lt, hq'_dec, hr'_dec, hdiv', hzero'⟩ :=
    tfheRadixDivMod_decode_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ _ => hBd) s_in cbk ksk
      (fun _ _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
      (fun _ _ => hfw)
      (mk a_A (Function.update e₀ i0 (e₀ i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) a)
      (mk a_B e_B b) a' b ha'_lt hb_lt (fun _ _ => hA_enc)
      (fun _ _ i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  have ha'_val := Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (B := 2 ^ w) hk a
  have ha_pow := Nat.ofDigits_ofFn_lt a ha_lt
  simp only [divModFail, decide_eq_true_eq]
  intro ⟨hq_eq, hr_eq⟩
  by_cases hb0 : Nat.ofDigits (2 ^ w) (List.ofFn b) = 0
  · have hr_id := ofDigits_eq_of_decode_eq hr'_lt (by simpa only [hb0, ↓reduceIte] using ha_pow)
      fun i => (hr'_dec i).symm.trans (by simpa only [hb0, ↓reduceIte] using hr_eq i)
    rw [(hzero' hb0).2, ha'_val] at hr_id
    omega
  · have hq_id := ofDigits_eq_of_decode_eq hq'_lt
      (lt_of_le_of_lt (Nat.div_le_self _ (Nat.ofDigits (2 ^ w) (List.ofFn b))) ha_pow)
      fun i => (hq'_dec i).symm.trans (by simpa only [hb0, ↓reduceIte] using hq_eq i)
    have hr_id := ofDigits_eq_of_decode_eq hr'_lt
      (lt_of_le_of_lt (Nat.mod_le _ (Nat.ofDigits (2 ^ w) (List.ofFn b))) ha_pow)
      fun i => (hr'_dec i).symm.trans (by simpa only [hb0, ↓reduceIte] using hr_eq i)
    rw [(hdiv' hb0).1] at hq_id
    rw [(hdiv' hb0).2] at hr_id
    have h1 := Nat.div_add_mod (Nat.ofDigits (2 ^ w) (List.ofFn a))
      (Nat.ofDigits (2 ^ w) (List.ofFn b))
    have h2 := Nat.div_add_mod (Nat.ofDigits (2 ^ w) (List.ofFn a'))
      (Nat.ofDigits (2 ^ w) (List.ofFn b))
    rw [hq_id, hr_id, ha'_val] at h2
    omega

/-! ### 4. Boundary Witness (`w = 0 ∨ k = 0`)

Non-degenerate `n = 2, d = 8, w = 1, k = 2, q = 2 ^ 31 - 1` Rademacher sub-Gaussian (`< 1`) and
exact `= 1` shift-failure witnesses (both `b_val ≠ 0` and totalized `b_val = 0`) live in
`CslibFrontierTests.Crypto.TFHE` (`section RadixNoiseWitnesses`). -/

-- W2: Guarded degenerate boundaries (`w = 0, k = 2` and `w = 1, k = 0`) at even modulus `q = 4`,
-- non-divisible `d = 3`, arbitrary unbounded laws, and arbitrary operand digits (`![9, 9]`).
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 3))
    (aErrLaw2 bErrLaw2 : PMF (Fin 2 → ℤ)) (aErrLaw0 bErrLaw0 : PMF (Fin 0 → ℤ))
    (bkErrLaw : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 3) × (Fin 2 → Fin 1 → Negacyclic ℤ 3)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin 3 → Fin 1 → Negacyclic ℤ 3) × (Fin 1 → Negacyclic ℤ 3)))
    (kskErrLaw : PMF (Fin 3 → Fin 1 → ℤ)) :
    (tfheRadixDivModDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw2 bErrLaw2
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9] ![9, 9]).succProbability ≤ 0 ∧
    (tfheRadixDivModDecodeErrorGame 4 1 0 0 0 1 1 sInLaw sRLWELaw aErrLaw0 bErrLaw0
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤
      0 :=
  ⟨by
    simpa only [true_or, ↓reduceIte] using
      succProbability_tfheRadixDivModDecodeErrorGame_le (k := 2) (d := 3) (q := 4)
        0 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw2 bErrLaw2
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9] ![9, 9]
        (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) 100 100 100 100 100 100 100 100
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h),
   by
    simpa only [or_true, ↓reduceIte] using
      succProbability_tfheRadixDivModDecodeErrorGame_le (k := 0) (d := 3) (q := 4)
        1 0 0 0 0 1 1 0 0 0 0 0 sInLaw sRLWELaw aErrLaw0 bErrLaw0
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0
        (fun _ i => i.elim0) (fun _ i => i.elim0)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) 100 100 100 100 100 100 100 100
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)⟩

end Cslib.Crypto.RLWE.TFHE
