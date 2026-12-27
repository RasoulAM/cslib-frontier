/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Foundations.Data.Polynomial.FiniteFieldCompare
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Homomorphic Equality, Sign, Comparison, and Selection in BFV

Defines and verifies exact finite-field polynomial evaluation for equality, sign, strict
half-range less-than, and slotwise selection in scale-invariant BFV over `ZMod t` for an odd prime
`t`, lifted componentwise across all `2 ^ m` SIMD slots via `SlotBatching.batchEquiv` (background:
[Brakerski2012], [FanVercauteren2012], [SmartVercauteren2014]):

1. **Finite-field comparison polynomials** (reused from
   `CslibFrontier/Foundations/Data/Polynomial/FiniteFieldCompare.lean`): `eqPoly`, `signPoly`,
   `signPolyCoeff`, and `ltPoly` together with their exact evaluation, parity, coefficient, and
   degree theorems over `ZMod t`.
2. **Homomorphic BFV operations and noise bounds** (`bfvPow`, `bfvEq`, `bfvSelect`, `bfvOddSum`,
   `bfvSign`, `bfvLt`): all six operations and their `ℕ`-valued worst-case `ℓ_∞` noise bounds
   (`bfvScalarMulNoise`, `bfvPowNoise`, `bfvEqNoise`, `bfvSelectNoise`, `bfvOddSumNoise`,
   `bfvSignNoise`, `bfvLtNoise`) are computable and `@[expose]`, reusing `BFV.mulNoise`,
   `BFV.mul_phaseRel_le`, and `RLWE.materializeCiphertext` (avoiding recursive `Fin d` closure
   stacking). `bfvPow` uses binary square-and-multiply and requires relinearization keys only when
   `2 ≤ n`; `bfvOddSum` skips zero coefficients; `bfvEq` requires relinearization keys only when
   `3 ≤ t`, and `bfvSign` only when `5 ≤ t`.
3. **Decryption correctness and SIMD slotwise lifting** (`bfvEq_decrypt_eq_aeval`,
   `bfvSign_decrypt_eq_aeval`, `bfvLt_decrypt_eq_aeval`, `bfvEq_decrypt_correct`,
   `bfvSelect_decrypt_correct`, `bfvSign_decrypt_correct`, `bfvLt_decrypt_correct`, and
   `batchEquiv_decrypt_bfv*`): algebraic polynomial-evaluation decryption steps over arbitrary
   `Negacyclic (ZMod t) d`, exact prime-field scalar comparison decryption correctness under
   `[Fact t.Prime]` (and `t ≠ 2` for sign/less-than) and the BFV guard
   `2 * (t * B + (q % t) * (t - 1)) < q`, and simultaneous componentwise evaluation across all
   `2 × (2 ^ m / 2)` CRT slots.

## Scope

All bounds are deterministic worst-case `ℓ_∞` coefficient noise bounds over the single-modulus
scale-invariant BFV scheme (`BFV.Basic` and `BFV`), using the unsigned base-`2 ^ b`
relinearization of `RLWE.Tensor` and `⌊tensorNoiseBound⌋₊` for integer multiplication noise. As
in `BFV.Leveled`, a phase-and-noise theorem whose multiplication bound reaches `q / 2` holds
trivially via `centerLiftPoly`; the decryption-correctness theorems enforce
`2 * (t * B + (q % t) * (t - 1)) < q` and therefore guarantee non-trivial noise below `q / 2`.
RNS variants, sub-Gaussian noise tails, baby-step/giant-step polynomial evaluation (e.g.
Paterson–Stockmeyer), and full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvPow`, `Cslib.Crypto.RLWE.BFV.bfvEq`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect`, `Cslib.Crypto.RLWE.BFV.bfvOddSum`,
  `Cslib.Crypto.RLWE.BFV.bfvSign`, `Cslib.Crypto.RLWE.BFV.bfvLt`: computable homomorphic BFV
  exponentiation, equality, selection, odd-polynomial summation, sign, and less-than.
* `Cslib.Crypto.RLWE.BFV.bfvScalarMulNoise`, `Cslib.Crypto.RLWE.BFV.bfvPowNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvEqNoise`, `Cslib.Crypto.RLWE.BFV.bfvSelectNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvOddSumNoise`, `Cslib.Crypto.RLWE.BFV.bfvSignNoise`,
  `Cslib.Crypto.RLWE.BFV.bfvLtNoise`: `ℕ`-valued worst-case `ℓ_∞` noise bounds for the operations
  above (reusing `Cslib.Crypto.RLWE.BFV.mulNoise` for multiplication).

## Main results

* `Cslib.Crypto.RLWE.BFV.phase_nsmul_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvPow_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvEq_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvOddSum_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvSign_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.bfvLt_phase_and_noise_le`: phase invariants and noise bounds.
* `Cslib.Crypto.RLWE.BFV.bfvEq_decrypt_eq_aeval`,
  `Cslib.Crypto.RLWE.BFV.bfvSign_decrypt_eq_aeval`,
  `Cslib.Crypto.RLWE.BFV.bfvLt_decrypt_eq_aeval`: algebraic polynomial-evaluation decryption steps
  (evaluating `eqPoly t`, `signPoly t`, `ltPoly t` in `Negacyclic (ZMod t) d`).
* `Cslib.Crypto.RLWE.BFV.bfvEq_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvSelect_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvSign_decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.bfvLt_decrypt_correct`: exact prime-field scalar comparison decryption
  correctness and affine selection.
* `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvEq`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvSelect`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvSign`,
  `Cslib.Crypto.RLWE.BFV.batchEquiv_decrypt_bfvLt`: exact SIMD slotwise decryption correctness.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, LNCS 7417, pp. 868–886, Springer,
  2012 (background on scale-invariant encryption at a single modulus).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012 (background on
  the ring-LWE BFV scheme, relinearization, and multiplicative noise growth).
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014 (background on CRT slot batching and
  componentwise homomorphic polynomial evaluation).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open Polynomial

/-! ### Homomorphic Noise Combinators and Operations -/

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for multiplying a BFV ciphertext by a scalar `c : ℕ`. -/
@[expose] def bfvScalarMulNoise (t q c B : ℕ) : ℕ :=
  c * B + (c - 1) * (q % t)

/-- Binary square-and-multiply in BFV: computes the `n`-th power of `ct` using `BFV.mul`,
materializing intermediate products so recursive calls do not stack `Fin d` closures. -/
@[expose] def bfvPow (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))
  | 1 => ct
  | n + 2 =>
    let half := bfvPow t b ℓ rlk ct ((n + 2) / 2)
    let sq := materializeCiphertext (BFV.mul t b ℓ rlk half half)
    if (n + 2) % 2 = 0 then sq else materializeCiphertext (BFV.mul t b ℓ rlk sq ct)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bfvPow`. -/
@[expose] def bfvPowNoise (d t q b ℓ B_ksk B_s B : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => B
  | n + 2 =>
    let hB := bfvPowNoise d t q b ℓ B_ksk B_s B ((n + 2) / 2)
    let sB := mulNoise d t q b ℓ B_ksk B_s hB hB
    if (n + 2) % 2 = 0 then sB else mulNoise d t q b ℓ B_ksk B_s sB B

/-- Homomorphic equality `1 - (ct_a - ct_b) ^ (t - 1)` in BFV, materializing the difference and
output ciphertexts. -/
@[expose] def bfvEq (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_a - ct_b)
  materializeCiphertext
    (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d)) - bfvPow t b ℓ rlk diff (t - 1))

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvEq`. -/
@[expose] def bfvEqNoise (d t q b ℓ B_ksk B_s B_a B_b : ℕ) : ℕ :=
  bfvPowNoise d t q b ℓ B_ksk B_s (B_a + B_b + q % t) (t - 1) + q % t

/-- Homomorphic selection `ct_y + ct_c * (ct_x - ct_y)` in BFV, materializing the difference and
output ciphertexts. -/
@[expose] def bfvSelect (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_c ct_x ct_y : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_x - ct_y)
  materializeCiphertext (ct_y + BFV.mul t b ℓ rlk ct_c diff)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvSelect`. -/
@[expose] def bfvSelectNoise (d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ) : ℕ :=
  B_y + mulNoise d t q b ℓ B_ksk B_s B_c (B_x + B_y + q % t) + q % t

/-- Evaluate an odd polynomial `∑ k ∈ range n, c k * X ^ (2 * k + 1)` homomorphically in BFV,
skipping zero coefficients and materializing each accumulated partial sum. -/
@[expose] def bfvOddSum (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (c : ℕ → ZMod t) (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => 0
  | n + 1 =>
    let acc := bfvOddSum t b ℓ rlk c ct n
    if c n = 0 then acc
    else materializeCiphertext (acc + ((c n).val : ZMod q) • bfvPow t b ℓ rlk ct (2 * n + 1))

/-- Worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bfvOddSum` (skipping zero coefficients). -/
@[expose] def bfvOddSumNoise (d t q b ℓ B_ksk B_s B : ℕ) (c : ℕ → ZMod t) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let acc := bfvOddSumNoise d t q b ℓ B_ksk B_s B c n
    if c n = 0 then acc
    else
      acc + bfvScalarMulNoise t q (c n).val (bfvPowNoise d t q b ℓ B_ksk B_s B (2 * n + 1)) + q % t

/-- Homomorphic evaluation of `signPoly t` in BFV, summing only odd powers. -/
@[expose] def bfvSign (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  bfvOddSum t b ℓ rlk (signPolyCoeff t) ct ((t - 1) / 2)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvSign`. -/
@[expose] def bfvSignNoise (d t q b ℓ B_ksk B_s B : ℕ) : ℕ :=
  bfvOddSumNoise d t q b ℓ B_ksk B_s B (signPolyCoeff t) ((t - 1) / 2)

/-- Homomorphic evaluation of `ltPoly t` on `ct_b - ct_a` in BFV, materializing intermediate
difference, sum, and output ciphertexts. -/
@[expose] def bfvLt (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_b - ct_a)
  let sum := materializeCiphertext (bfvSign t b ℓ rlk diff + bfvPow t b ℓ rlk diff (t - 1))
  materializeCiphertext (((2 : ZMod t)⁻¹.val : ZMod q) • sum)

/-- Worst-case `ℓ_∞` noise bound in `ℕ` for `bfvLt`. -/
@[expose] def bfvLtNoise (d t q b ℓ B_ksk B_s B_a B_b : ℕ) : ℕ :=
  let B_d := B_b + B_a + q % t
  bfvScalarMulNoise t q (2 : ZMod t)⁻¹.val
    (bfvSignNoise d t q b ℓ B_ksk B_s B_d + bfvPowNoise d t q b ℓ B_ksk B_s B_d (t - 1) + q % t)

/-! ### Phase and Noise Invariants -/

private theorem phase_sub_noise_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : PhaseRel t s ct₁ (plainLift m₁) v₁) (hph₂ : PhaseRel t s ct₂ (plainLift m₂) v₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t s (ct₁ - ct₂) (plainLift (m₁ - m₂)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  let w := addWrap (m₁ - m₂) m₂
  refine ⟨v₁ - v₂ + ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
  · have hw : plainLift m₁ = plainLift (m₁ - m₂) + plainLift m₂ - (t : ℤ) • w := by
      have h := plainLift_add_eq (m₁ - m₂) m₂
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have hrearr : (delta q t : ℤ) • (plainLift m₁ - plainLift m₂) + (v₁ - v₂) =
        (delta q t : ℤ) • plainLift (m₁ - m₂) + (v₁ - v₂) - (delta q t : ℤ) • ((t : ℤ) • w) := by
      rw [hw]
      simp only [smul_sub, smul_add]
      abel
    rw [PhaseRel, phaseRel_sub hph₁ hph₂, hrearr, map_sub, castPoly_delta_mul_t]
    simp only [map_add, map_sub, sub_neg_eq_add]
    abel
  · simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    have h1 := abs_add_le (v₁.coeffs i - v₂.coeffs i) (((q % t : ℕ) : ℤ) * w.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    linarith [abs_sub (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i,
      mul_le_mul_of_nonneg_left (abs_addWrap_le_one (m₁ - m₂) m₂ i) (Int.natCast_nonneg (q % t))]

/-- Phase and noise bound for `ℕ`-scalar multiplication in BFV, validating `bfvScalarMulNoise`. -/
theorem phase_nsmul_noise_le {d t q c B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t s ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t s ((c : ZMod q) • ct) (plainLift ((c : ZMod t) • m)) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (bfvScalarMulNoise t q c B : ℕ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine ⟨0, ?_, fun i => by simp [bfvScalarMulNoise]⟩
    rw [PhaseRel, Nat.cast_zero, Ciphertext.phase_smul, zero_smul, Nat.cast_zero, zero_smul,
      plainLift_zero, smul_zero, add_zero, map_zero]
  · let w : Negacyclic ℤ d :=
      Negacyclic.ofCoeffs fun i => ((c * (m.coeffs i).val / t : ℕ) : ℤ)
    have hlift : (c : ℤ) • plainLift m = plainLift ((c : ZMod t) • m) + (t : ℤ) • w := by
      ext i
      have hval : (((c : ZMod t) • m).coeffs i).val = c * (m.coeffs i).val % t := by
        have hcast : ((c * (m.coeffs i).val : ℕ) : ZMod t) = ((c : ZMod t) • m).coeffs i := by
          simp
        rw [← hcast, ZMod.val_natCast]
      simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, coeffs_plainLift, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      change (c : ℤ) * ((m.coeffs i).val : ℤ) =
        ((((c : ZMod t) • m).coeffs i).val : ℤ) + (t : ℤ) * ((c * (m.coeffs i).val / t : ℕ) : ℤ)
      rw [hval]
      exact_mod_cast (Nat.mod_add_div (c * (m.coeffs i).val) t).symm
    have hw : ∀ i : Fin d, |w.coeffs i| ≤ ((c - 1 : ℕ) : ℤ) := fun i => by
      dsimp only [w]
      rw [Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
      have hlt : c * (m.coeffs i).val < t * c := by
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (m.coeffs i)) hc
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hlt)
    refine ⟨(c : ℤ) • v - ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
    · have hsm := phaseRel_smul (c : ℤ) hph
      rw [PhaseRel, Int.cast_natCast, hlift, smul_add] at hsm
      rw [PhaseRel, hsm, show (delta q t : ℤ) • plainLift ((c : ZMod t) • m) +
          (delta q t : ℤ) • ((t : ℤ) • w) + (c : ℤ) • v =
          (delta q t : ℤ) • plainLift ((c : ZMod t) • m) + (c : ℤ) • v +
            (delta q t : ℤ) • ((t : ℤ) • w) by abel,
        map_add, castPoly_delta_mul_t]
      simp only [map_add, map_sub]
      abel
    · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, bfvScalarMulNoise, Nat.cast_add, Nat.cast_mul]
      have h1 := abs_sub ((c : ℤ) * v.coeffs i) (((q % t : ℕ) : ℤ) * w.coeffs i)
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
        abs_of_nonneg (Int.natCast_nonneg _)] at h1
      linarith [mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg c),
        mul_le_mul_of_nonneg_left (hw i) (Int.natCast_nonneg (q % t))]

/-- Phase and noise bound for `bfvPow`: if `ct` encrypts `m` with noise at most `B`, then
`bfvPow t b ℓ rlk ct n` encrypts `m ^ n` with noise at most `bfvPowNoise ... B n`. Relinearization
keys and modulus bounds are only required when `2 ≤ n`. -/
theorem bfvPow_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ}
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∀ n : ℕ,
      (2 ≤ n → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
        ∃ e_int : Fin ℓ → Negacyclic ℤ d,
          IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧
          ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        PhaseRel t (castPoly s) (bfvPow t b ℓ rlk ct n) (plainLift (m ^ n)) v' ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ (bfvPowNoise d t q b ℓ B_ksk B_s B n : ℕ)
  | 0, _ => ⟨0, by simpa [bfvPow] using phaseRel_trivialCt (plainLift (1 : Negacyclic (ZMod t) d)),
      fun i => by simp [bfvPowNoise]⟩
  | 1, _ => ⟨v, by simpa [bfvPow] using hph, fun i => by simpa [bfvPowNoise] using hv i⟩
  | n + 2, hkey => by
    obtain ⟨hq0, hq, hs, e_int, hrlk, he⟩ := hkey (by omega)
    have : NeZero q := ⟨hq0.ne'⟩
    obtain ⟨vh, hph_h, hvh⟩ :=
      bfvPow_phase_and_noise_le s rlk ct m v hph hv ((n + 2) / 2) (fun _ => hkey (by omega))
    obtain ⟨vs, hph_s, hvs⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
      ⟨vh, hph_h, hvh⟩ ⟨vh, hph_h, hvh⟩
    rw [bfvPow, bfvPowNoise]
    dsimp only
    simp only [materializeCiphertext_eq]
    split_ifs with heven
    · have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) = m ^ (n + 2) := by
        rw [← pow_add]
        congr 1
        omega
      exact ⟨vs, hexp ▸ hph_s, hvs⟩
    · obtain ⟨vp, hph_p, hvp⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
        ⟨vs, hph_s, hvs⟩ ⟨v, hph, hv⟩
      have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) * m = m ^ (n + 2) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      exact ⟨vp, hexp ▸ hph_p, hvp⟩

/-- Phase and noise bound for `bfvEq`: `bfvEq t b ℓ rlk ct_a ct_b` encrypts
`aeval (m_a - m_b) (eqPoly t)` with noise at most `bfvEqNoise ...`. Relinearization keys are only
required when `3 ≤ t`. -/
theorem bfvEq_phase_and_noise_le {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b)
        (plainLift (aeval (m_a - m_b) (eqPoly t))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b : ℕ) := by
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b
  obtain ⟨vp, hph_p, hvp⟩ := bfvPow_phase_and_noise_le s rlk _ _ vd hph_d hvd (t - 1) fun h =>
    hkey (by omega)
  obtain ⟨v, hph, hv⟩ := phase_sub_noise_le (B₁ := 0) (castPoly s) (trivialCt t (plainLift 1)) _
    1 _ 0 vp (phaseRel_trivialCt _) hph_p (by simp) hvp
  refine ⟨v, ?_, fun i => by simpa only [bfvEqNoise, zero_add] using hv i⟩
  simpa only [bfvEq, materializeCiphertext_eq, eqPoly, map_sub, map_one, map_pow, aeval_X] using hph

/-- Phase and noise bound for `bfvSelect`: `bfvSelect t b ℓ rlk ct_c ct_x ct_y` encrypts
`m_y + m_c * (m_x - m_y)` with noise at most `bfvSelectNoise ...`. -/
theorem bfvSelect_phase_and_noise_le {d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [NeZero t]
    (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (m_c m_x m_y : Negacyclic (ZMod t) d)
    (v_c v_x v_y : Negacyclic ℤ d)
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift m_c) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift m_x) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift m_y) v_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y)
        (plainLift (m_y + m_c * (m_x - m_y))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ) := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_x ct_y m_x m_y v_x v_y
    hph_x hph_y hv_x hv_y
  obtain ⟨vm, hph_m, hvm⟩ := mul_phaseRel_le b ℓ B_ksk B_s _ _ hq s hs rlk e_int hrlk he
    ⟨v_c, hph_c, hv_c⟩ ⟨vd, hph_d, hvd⟩
  obtain ⟨hadd, hbd⟩ := phase_add_noise_le (castPoly s) ct_y _ m_y _ v_y vm hph_y hph_m hv_y hvm
  refine ⟨_, ?_, hbd⟩
  simpa only [bfvSelect, materializeCiphertext_eq] using hadd

/-- Phase and noise bound for `bfvOddSum`: validates `bfvOddSum` and `bfvOddSumNoise` for odd
polynomials `∑ k ∈ range n, c k * X ^ (2 * k + 1)`. Relinearization keys and modulus bounds are
only required when some nonzero coefficient has index `1 ≤ k < n`. -/
theorem bfvOddSum_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (c : ℕ → ZMod t) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∀ n : ℕ,
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) →
        0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
        ∃ e_int : Fin ℓ → Negacyclic ℤ d,
          IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧
          ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        PhaseRel t (castPoly s) (bfvOddSum t b ℓ rlk c ct n)
          (plainLift (∑ k ∈ Finset.range n, c k • m ^ (2 * k + 1))) v' ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ (bfvOddSumNoise d t q b ℓ B_ksk B_s B c n : ℕ)
  | 0, _ => ⟨0, by simp [bfvOddSum, PhaseRel, Ciphertext.phase],
      fun i => by simp [bfvOddSumNoise]⟩
  | n + 1, hkey => by
    obtain ⟨va, hph_a, hva⟩ :=
      bfvOddSum_phase_and_noise_le s rlk c ct m v hph hv n
        fun ⟨k, hk1, hkn, hck⟩ => hkey ⟨k, hk1, by omega, hck⟩
    rw [bfvOddSum, bfvOddSumNoise]
    dsimp only
    by_cases hc : c n = 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine ⟨va, ?_, hva⟩
      simpa only [Finset.sum_range_succ, hc, zero_smul, add_zero] using hph_a
    · rw [ite_eq_right hc, ite_eq_right hc, materializeCiphertext_eq]
      obtain ⟨vp, hph_p, hvp⟩ :=
        bfvPow_phase_and_noise_le s rlk ct m v hph hv (2 * n + 1)
          fun h => hkey ⟨n, by omega, Nat.lt_succ_self n, hc⟩
      obtain ⟨vs, hph_s, hvs⟩ :=
        phase_nsmul_noise_le (c := (c n).val) (castPoly s) _ _ vp hph_p hvp
      rw [ZMod.natCast_zmod_val] at hph_s
      obtain ⟨hadd, hbd⟩ := phase_add_noise_le (castPoly s) _ _ _ _ va vs hph_a hph_s hva hvs
      refine ⟨_, ?_, hbd⟩
      simpa only [Finset.sum_range_succ] using hadd

/-- Phase and noise bound for `bfvSign`: for odd `t`, `bfvSign t b ℓ rlk ct` encrypts
`aeval m (signPoly t)` with noise at most `bfvSignNoise ...`. Relinearization keys are only
required when `5 ≤ t`. -/
theorem bfvSign_phase_and_noise_le {d t q b ℓ B_ksk B_s B : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hkey : 5 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvSign t b ℓ rlk ct) (plainLift (aeval m (signPoly t))) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (bfvSignNoise d t q b ℓ B_ksk B_s B : ℕ) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  rw [aeval_signPoly_eq_sum ht m]
  exact bfvOddSum_phase_and_noise_le s rlk (signPolyCoeff t) ct m v hph hv ((t - 1) / 2)
    fun ⟨_, _, hkn, _⟩ => hkey (by omega)

/-- Phase and noise bound for `bfvLt`: for odd `t`, `bfvLt t b ℓ rlk ct_a ct_b` encrypts
`aeval (m_b - m_a) (ltPoly t)` with noise at most `bfvLtNoise ...`. Relinearization keys and
modulus bounds are only required when `3 ≤ t`. -/
theorem bfvLt_phase_and_noise_le {d t q b ℓ B_ksk B_s B_a B_b : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → 0 < q ∧ q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b)
        (plainLift (aeval (m_b - m_a) (ltPoly t))) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b : ℕ) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly s) ct_b ct_a m_b m_a v_b v_a
    hph_b hph_a hv_b hv_a
  obtain ⟨vs, hph_s, hvs⟩ := bfvSign_phase_and_noise_le ht s rlk _ _ vd hph_d hvd
    fun h => hkey (by omega)
  obtain ⟨vp, hph_p, hvp⟩ := bfvPow_phase_and_noise_le s rlk _ _ vd hph_d hvd (t - 1)
    fun h => hkey (by omega)
  obtain ⟨hadd, hadd_bd⟩ := phase_add_noise_le (castPoly s) _ _ _ _ vs vp hph_s hph_p hvs hvp
  obtain ⟨vf, hph_f, hvf⟩ := phase_nsmul_noise_le (c := (2 : ZMod t)⁻¹.val) (castPoly s) _ _ _
    hadd hadd_bd
  rw [ZMod.natCast_zmod_val] at hph_f
  refine ⟨vf, ?_, hvf⟩
  simpa only [bfvLt, materializeCiphertext_eq, ltPoly, map_mul, aeval_C, map_add, map_pow,
    aeval_X, Algebra.smul_def] using hph_f

/-! ### Decryption Correctness and SIMD Slotwise Theorems -/

/-- Algebraic polynomial-evaluation decryption step for `bfvEq` (not semantic equality
correctness): for any `[NeZero t]` and `m_a, m_b : Negacyclic (ZMod t) d`, decrypting `bfvEq`
yields `aeval (m_a - m_b) (eqPoly t)`. Because `eqPoly t = 1 - X ^ (t - 1)` relies on Fermat's
Little Theorem, this agrees with equality only over a prime field `ZMod t` (see
`bfvEq_decrypt_correct` for scalar plaintexts and `batchEquiv_decrypt_bfvEq` for split CRT slots),
and fails on composite moduli or unsplit non-scalar plaintexts. -/
theorem bfvEq_decrypt_eq_aeval {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [NeZero t]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b) = aeval (m_a - m_b) (eqPoly t) := by
  obtain ⟨v, hph, hv⟩ := bfvEq_phase_and_noise_le s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-- BFV homomorphic equality decryption correctness for scalar plaintexts over a prime field
`ZMod t`: decrypting `bfvEq t b ℓ rlk ct_a ct_b` yields `1` if `m_a = m_b` and `0` otherwise. For
packed SIMD plaintexts across split CRT slots, see `batchEquiv_decrypt_bfvEq`. -/
theorem bfvEq_decrypt_correct {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime]
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : ZMod t) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a
      (plainLift (algebraMap (ZMod t) (Negacyclic (ZMod t) d) m_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b
      (plainLift (algebraMap (ZMod t) (Negacyclic (ZMod t) d) m_b)) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvEqNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b) = if m_a = m_b then 1 else 0 := by
  rw [bfvEq_decrypt_eq_aeval s rlk ct_a ct_b _ _ v_a v_b hph_a hph_b hv_a hv_b hkey hdec,
    ← map_sub, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, eval_eqPoly_sub]
  split_ifs <;> simp

/-- BFV homomorphic selection decryption correctness: decrypts to the affine combination
`m_y + m_c * (m_x - m_y)`, selecting `m_x` when `m_c = 1` and `m_y` when `m_c = 0`. -/
theorem bfvSelect_decrypt_correct {d t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [NeZero t]
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (m_c m_x m_y : Negacyclic (ZMod t) d)
    (v_c v_x v_y : Negacyclic ℤ d)
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift m_c) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift m_x) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift m_y) v_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y)
    (hdec : 2 * (t * bfvSelectNoise d t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y) = m_y + m_c * (m_x - m_y) := by
  obtain ⟨v, hph, hv⟩ := bfvSelect_phase_and_noise_le (by omega) hq s hs rlk e_int hrlk he
    ct_c ct_x ct_y m_c m_x m_y v_c v_x v_y hph_c hph_x hph_y hv_c hv_x hv_y
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-- Algebraic polynomial-evaluation decryption step for `bfvSign` (not semantic sign correctness):
for odd `t` and arbitrary `m : Negacyclic (ZMod t) d`, decrypting `bfvSign` yields
`aeval m (signPoly t)`. Because `signPoly t` relies on Fermat's Little Theorem, this agrees with
the sign in `{0, 1, -1}` only over an odd prime field `ZMod t` (see `bfvSign_decrypt_correct` for
scalar plaintexts and `batchEquiv_decrypt_bfvSign` for split CRT slots). -/
theorem bfvSign_decrypt_eq_aeval {d t q b ℓ B_ksk B_s B : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hkey : 5 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvSign t b ℓ rlk ct) = aeval m (signPoly t) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨v', hph', hv'⟩ := bfvSign_phase_and_noise_le ht s rlk ct m v hph hv
    fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v' hph' hv' hdec

/-- BFV homomorphic sign decryption correctness for scalar plaintexts over an odd prime field
`ZMod t`: decrypting `bfvSign t b ℓ rlk ct` yields `0` if `m = 0`, `1` if
`1 ≤ m.val ≤ (t - 1) / 2`, and `-1` otherwise. For packed SIMD plaintexts across split CRT slots,
see `batchEquiv_decrypt_bfvSign`. -/
theorem bfvSign_decrypt_correct {d t q b ℓ B_ksk B_s B : ℕ} [Fact t.Prime] (ht2 : t ≠ 2)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) (ct : Ciphertext d q)
    (m : ZMod t) (v : Negacyclic ℤ d)
    (hph : PhaseRel t (castPoly s) ct
      (plainLift (algebraMap (ZMod t) (Negacyclic (ZMod t) d) m)) v)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hkey : 5 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvSignNoise d t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvSign t b ℓ rlk ct) =
      if m = 0 then 0 else if m.val ≤ (t - 1) / 2 then 1 else -1 := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bfvSign_decrypt_eq_aeval hodd s rlk ct _ v hph hv hkey hdec,
    Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, eval_signPoly_eq_ite ht2]
  split_ifs <;> simp

/-- Algebraic polynomial-evaluation decryption step for `bfvLt` (not semantic less-than
correctness): for odd `t` and arbitrary `m_a, m_b : Negacyclic (ZMod t) d`, decrypting `bfvLt`
yields `aeval (m_b - m_a) (ltPoly t)`. Because `ltPoly t` relies on Fermat's Little Theorem and
half-range sign encoding, this agrees with strict less-than only over an odd prime field `ZMod t`
on half-range inputs (see `bfvLt_decrypt_correct` for scalar plaintexts and
`batchEquiv_decrypt_bfvLt` for split CRT slots). -/
theorem bfvLt_decrypt_eq_aeval {d t q b ℓ B_ksk B_s B_a B_b : ℕ} (ht : Odd t)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift m_a) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift m_b) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b) = aeval (m_b - m_a) (ltPoly t) := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨vf, hph_f, hvf⟩ := bfvLt_phase_and_noise_le ht s rlk ct_a ct_b m_a m_b v_a v_b
    hph_a hph_b hv_a hv_b fun h => ⟨by omega, hkey h⟩
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ vf hph_f hvf hdec

/-- BFV homomorphic strict less-than decryption correctness for half-range scalar plaintexts over
an odd prime field `ZMod t`: when `m_a.val, m_b.val ≤ (t - 1) / 2`, decrypting
`bfvLt t b ℓ rlk ct_a ct_b` yields `1` if `m_a.val < m_b.val` and `0` otherwise. For packed SIMD
plaintexts across split CRT slots, see `batchEquiv_decrypt_bfvLt`. -/
theorem bfvLt_decrypt_correct {d t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime] (ht2 : t ≠ 2)
    (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : ZMod t) (v_a v_b : Negacyclic ℤ d)
    (hph_a : PhaseRel t (castPoly s) ct_a
      (plainLift (algebraMap (ZMod t) (Negacyclic (ZMod t) d) m_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b
      (plainLift (algebraMap (ZMod t) (Negacyclic (ZMod t) d) m_b)) v_b)
    (hv_a : ∀ i : Fin d, |v_a.coeffs i| ≤ B_a) (hv_b : ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hkey : 3 ≤ t → q ≤ 2 ^ (ℓ * b) ∧ (∀ i : Fin d, |s.coeffs i| ≤ B_s) ∧
      ∃ e_int : Fin ℓ → Negacyclic ℤ d,
        IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int ∧ ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : 2 * (t * bfvLtNoise d t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (ha : m_a.val ≤ (t - 1) / 2) (hb : m_b.val ≤ (t - 1) / 2) :
    decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b) = if m_a.val < m_b.val then 1 else 0 := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bfvLt_decrypt_eq_aeval hodd s rlk ct_a ct_b _ _ v_a v_b hph_a hph_b hv_a hv_b hkey hdec,
    ← map_sub, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    eval_ltPoly_sub_eq_ite ha hb]
  split_ifs <;> simp

/-- SIMD slotwise BFV equality: slot `(row, col)` decrypts to `1` if `u_a row col = u_b row col`
and `0` otherwise. -/
theorem batchEquiv_decrypt_bfvEq {m t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift ((batchEquiv hm ζ hprim).symm u_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift ((batchEquiv hm ζ hprim).symm u_b)) v_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * (t * bfvEqNoise (2 ^ m) t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvEq t b ℓ rlk ct_a ct_b)) row col =
      if u_a row col = u_b row col then 1 else 0 := by
  rw [bfvEq_decrypt_eq_aeval s rlk ct_a ct_b _ _ v_a v_b hph_a hph_b hv_a hv_b
      (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec]
  rw [show batchEquiv hm ζ hprim (aeval _ (eqPoly t)) row col =
      (eqPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, eval_eqPoly_sub]

/-- SIMD slotwise BFV selection: when `u_c row col ∈ {0, 1}`, slot `(row, col)` decrypts to
`if u_c row col = 1 then u_x row col else u_y row col`. -/
theorem batchEquiv_decrypt_bfvSelect {m t q b ℓ B_ksk B_s B_c B_x B_y : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext (2 ^ m) q) (u_c u_x u_y : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_c v_x v_y : Negacyclic ℤ (2 ^ m))
    (hph_c : PhaseRel t (castPoly s) ct_c (plainLift ((batchEquiv hm ζ hprim).symm u_c)) v_c)
    (hph_x : PhaseRel t (castPoly s) ct_x (plainLift ((batchEquiv hm ζ hprim).symm u_x)) v_x)
    (hph_y : PhaseRel t (castPoly s) ct_y (plainLift ((batchEquiv hm ζ hprim).symm u_y)) v_y)
    (hv_c : ∀ i : Fin (2 ^ m), |v_c.coeffs i| ≤ B_c)
    (hv_x : ∀ i : Fin (2 ^ m), |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin (2 ^ m), |v_y.coeffs i| ≤ B_y)
    (hdec : 2 * (t * bfvSelectNoise (2 ^ m) t q b ℓ B_ksk B_s B_c B_x B_y + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hc : u_c row col = 1 ∨ u_c row col = 0) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvSelect t b ℓ rlk ct_c ct_x ct_y)) row col =
      if u_c row col = 1 then u_x row col else u_y row col := by
  rw [bfvSelect_decrypt_correct hq s hs rlk e_int hrlk he ct_c ct_x ct_y _ _ _ v_c v_x v_y
      hph_c hph_x hph_y hv_c hv_x hv_y hdec,
    map_add, map_mul, map_sub]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, RingEquiv.apply_symm_apply]
  rcases hc with h1 | h0
  · simp [h1]
  · simp [h0]

/-- SIMD slotwise BFV sign: slot `(row, col)` decrypts to `0` at `0`, `1` on
`1 ≤ val ≤ (t - 1) / 2`, and `-1` on `(t + 1) / 2 ≤ val`. -/
theorem batchEquiv_decrypt_bfvSign {m t q b ℓ B_ksk B_s B : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : PhaseRel t (castPoly s) ct (plainLift ((batchEquiv hm ζ hprim).symm u)) v)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * (t * bfvSignNoise (2 ^ m) t q b ℓ B_ksk B_s B + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvSign t b ℓ rlk ct)) row col =
      if u row col = 0 then 0 else if (u row col).val ≤ (t - 1) / 2 then 1 else -1 := by
  have ht2 : t ≠ 2 := ne_two_of_isPrimitiveRoot hprim
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bfvSign_decrypt_eq_aeval hodd s rlk ct _ v hph hv (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec]
  rw [show batchEquiv hm ζ hprim (aeval _ (signPoly t)) row col =
      (signPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    RingEquiv.apply_symm_apply, eval_signPoly_eq_ite ht2]

/-- SIMD slotwise BFV strict less-than: on half-range slots
`(u_a row col).val, (u_b row col).val ≤ (t - 1) / 2`, slot `(row, col)` decrypts to
`if (u_a row col).val < (u_b row col).val then 1 else 0`. -/
theorem batchEquiv_decrypt_bfvLt {m t q b ℓ B_ksk B_s B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : PhaseRel t (castPoly s) ct_a (plainLift ((batchEquiv hm ζ hprim).symm u_a)) v_a)
    (hph_b : PhaseRel t (castPoly s) ct_b (plainLift ((batchEquiv hm ζ hprim).symm u_b)) v_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * (t * bfvLtNoise (2 ^ m) t q b ℓ B_ksk B_s B_a B_b + (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (ha : (u_a row col).val ≤ (t - 1) / 2) (hb : (u_b row col).val ≤ (t - 1) / 2) :
    batchEquiv hm ζ hprim (decrypt t (castPoly s) (bfvLt t b ℓ rlk ct_a ct_b)) row col =
      if (u_a row col).val < (u_b row col).val then 1 else 0 := by
  have ht2 : t ≠ 2 := ne_two_of_isPrimitiveRoot hprim
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bfvLt_decrypt_eq_aeval hodd s rlk ct_a ct_b _ _ v_a v_b
      hph_a hph_b hv_a hv_b (fun _ => ⟨hq, hs, e_int, hrlk, he⟩) hdec]
  rw [show batchEquiv hm ζ hprim (aeval _ (ltPoly t)) row col =
      (ltPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    map_sub, Pi.sub_apply, Pi.sub_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, eval_ltPoly_sub_eq_ite ha hb]

/-! ### Witnesses -/

private def cmpQ : ℕ := 2 ^ 33

private def cmpKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]

private def cmpMask₀ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 7]
private def cmpMask₁ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![11, 13]
private def cmpMask₂ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![17, 19]
private def cmpMask₃ : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![23, 29]
private def cmpMaskR : Negacyclic (ZMod cmpQ) (2 ^ 1) := Negacyclic.ofCoeffs ![5, 31]

private def cmpNoise₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
private def cmpNoise₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
private def cmpNoise₂ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
private def cmpNoise₃ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]
private def cmpNoiseR : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 0]

private def cmpRlk : KeySwitchKey (2 ^ 1) cmpQ 3 :=
  kskEncrypt 11 (castPoly cmpKey) (castPoly cmpKey ^ 2) (fun _ => cmpMaskR) (fun _ => cmpNoiseR)

private def cmpSlots (r₀ r₁ : ZMod 5) : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 :=
  fun r _ => if r.val = 0 then r₀ else r₁

private theorem cmp_coeff_le_one_key : ∀ i : Fin (2 ^ 1), |cmpKey.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_0 : ∀ i : Fin (2 ^ 1), |cmpNoise₀.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_1 : ∀ i : Fin (2 ^ 1), |cmpNoise₁.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_2 : ∀ i : Fin (2 ^ 1), |cmpNoise₂.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_3 : ∀ i : Fin (2 ^ 1), |cmpNoise₃.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmp_coeff_le_one_noiseR : ∀ i : Fin (2 ^ 1), |cmpNoiseR.coeffs i| ≤ (1 : ℕ) :=
  fun i => by fin_cases i <;> decide

private theorem cmpRlk_isKSK :
    IsKSK 11 (castPoly (q := cmpQ) cmpKey) (castPoly cmpKey ^ 2) cmpRlk (fun _ => cmpNoiseR) :=
  isKSK_kskEncrypt _ _ _ _ _

private theorem cmpQ_le_gadget : cmpQ ≤ 2 ^ (3 * 11) := by decide

private theorem signPolyCoeff_five_0 : signPolyCoeff 5 0 = 2 := by decide
private theorem signPolyCoeff_five_1 : signPolyCoeff 5 1 = 4 := by decide

private theorem cmpQ_mod_five : cmpQ % 5 = 2 := by decide

private theorem inv_two_five : (2 : ZMod 5)⁻¹ = 3 := ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)

private theorem zmod5_lt_check : (3 : ZMod 5) * (1 + 2 ^ (5 - 1)) = 1 := by decide

private theorem bfvPowNoise_three {d t q b ℓ B_ksk B_s B : ℕ} :
    bfvPowNoise d t q b ℓ B_ksk B_s B 3 =
      mulNoise d t q b ℓ B_ksk B_s (mulNoise d t q b ℓ B_ksk B_s B B) B := by
  rw [bfvPowNoise]
  norm_num [bfvPowNoise]

private theorem bfvPowNoise_four {d t q b ℓ B_ksk B_s B : ℕ} :
    bfvPowNoise d t q b ℓ B_ksk B_s B 4 =
      mulNoise d t q b ℓ B_ksk B_s (mulNoise d t q b ℓ B_ksk B_s B B)
        (mulNoise d t q b ℓ B_ksk B_s B B) := by
  rw [bfvPowNoise]
  norm_num [bfvPowNoise]

private theorem cmpMulNoise_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC₁ : C₁ ≤ 10 ^ 6) (hC₂ : C₂ ≤ 10 ^ 6) :
    mulNoise (2 ^ 1) 5 cmpQ 11 3 1 1 B₁ B₂ ≤ 28 * (C₁ + C₂) + 13600 := by
  have hT0 : 0 ≤ tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂ := by
    unfold tensorNoiseBound scaledProdNoiseBound
    positivity
  have hq : tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂ ≤ ((28 * (C₁ + C₂) + 1318 : ℕ) : ℚ) := by
    have hb1 : (B₁ : ℚ) ≤ (C₁ : ℚ) := by exact_mod_cast h1
    have hb2 : (B₂ : ℚ) ≤ (C₂ : ℚ) := by exact_mod_cast h2
    have hc1 : (C₁ : ℚ) ≤ 10 ^ 6 := by exact_mod_cast hC₁
    have hc2 : (C₂ : ℚ) ≤ 10 ^ 6 := by exact_mod_cast hC₂
    have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 10 ^ 12 := by nlinarith
    simp only [tensorNoiseBound, scaledProdNoiseBound, cmpQ]
    cast_linarith
  have hfl : ⌊tensorNoiseBound (2 ^ 1) 5 cmpQ 1 B₁ B₂⌋₊ ≤ 28 * (C₁ + C₂) + 1318 := by
    exact_mod_cast (Nat.floor_le hT0).trans hq
  simp only [mulNoise]
  omega

private theorem cmpPow2_le : mulNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 4 ≤ 13824 :=
  cmpMulNoise_le le_rfl le_rfl (by omega) (by omega)

private theorem cmpPow4_le : bfvPowNoise (2 ^ 1) 5 cmpQ 11 3 1 1 4 4 ≤ 787744 := by
  rw [bfvPowNoise_four]
  exact (cmpMulNoise_le cmpPow2_le cmpPow2_le (by omega) (by omega)).trans (by omega)

private theorem cmpEqNoise_le : bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 ≤ 787746 := by
  simp only [bfvEqNoise, cmpQ_mod_five]
  exact Nat.add_le_add_right cmpPow4_le 2

private theorem cmpEqDec_lt :
    2 * (5 * bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
  have h := cmpEqNoise_le
  simp only [cmpQ] at h ⊢
  omega

private theorem cmpSignNoise_le {B : ℕ} (hB : B ≤ 4) :
    bfvSignNoise (2 ^ 1) 5 cmpQ 11 3 1 1 B ≤ 1603156 := by
  have h2 : mulNoise (2 ^ 1) 5 cmpQ 11 3 1 1 B B ≤ 13824 :=
    cmpMulNoise_le hB hB (by omega) (by omega)
  have h3 : bfvPowNoise (2 ^ 1) 5 cmpQ 11 3 1 1 B 3 ≤ 400784 := by
    rw [bfvPowNoise_three]
    exact (cmpMulNoise_le h2 hB (by omega) (by omega)).trans (by omega)
  have hv2 : (2 : ZMod 5).val = 2 := rfl
  have hv4 : (4 : ZMod 5).val = 4 := rfl
  simp only [bfvSignNoise, bfvOddSumNoise, bfvScalarMulNoise, cmpQ_mod_five, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, signPolyCoeff_five_0, signPolyCoeff_five_1,
    bfvPowNoise.eq_2, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0),
    ↓reduceIte, hv2, hv4] at h3 ⊢
  omega

private theorem cmpLtDec_lt :
    2 * (5 * bfvLtNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
  have hs := cmpSignNoise_le (B := 4) le_rfl
  have h4 := cmpPow4_le
  have hv3 : (3 : ZMod 5).val = 3 := rfl
  simp only [bfvLtNoise, bfvScalarMulNoise, cmpQ_mod_five, inv_two_five, hv3, Nat.reduceSub,
    Nat.reduceAdd]
  simp only [cmpQ] at hs h4 ⊢
  omega

-- W1: SIMD `bfvEq` + `bfvSelect` at `m = 1, d = 2, t = 5, q = 2 ^ 33` (`q % 5 = 2 ≠ 0`),
-- `ζ = 2`, with distinct nonzero masks and noises across `ct_a, ct_b, ct_x, ct_y` and nonzero RLK
-- noise via `kskEncrypt`. Slot `(0, 0)` has `2 = 2` (selects `4`); slot `(1, 0)` has `3 ≠ 1`
-- (selects `2`).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let enc (a : Negacyclic (ZMod cmpQ) (2 ^ 1)) (v : Negacyclic ℤ (2 ^ 1)) (r₀ r₁ : ZMod 5) :=
      encrypt 5 (castPoly cmpKey) a v ((batchEquiv (m := 1) (by decide) 2 hprim).symm
        (cmpSlots r₀ r₁))
    let ct_a := enc cmpMask₀ cmpNoise₀ 2 3
    let ct_b := enc cmpMask₁ cmpNoise₁ 2 1
    let ct_x := enc cmpMask₂ cmpNoise₂ 4 0
    let ct_y := enc cmpMask₃ cmpNoise₃ 1 2
    let ct_eq := bfvEq 5 11 3 cmpRlk ct_a ct_b
    let ct_sel := bfvSelect 5 11 3 cmpRlk ct_eq ct_x ct_y
    let dec (ct : Ciphertext (2 ^ 1) cmpQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 (castPoly cmpKey) ct)
    dec ct_eq 0 ⟨0, by decide⟩ = 1 ∧ dec ct_eq 1 ⟨0, by decide⟩ = 0 ∧
      dec ct_sel 0 ⟨0, by decide⟩ = 4 ∧ dec ct_sel 1 ⟨0, by decide⟩ = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim enc ct_a ct_b ct_x ct_y ct_eq ct_sel dec
  have hdec_eq := cmpEqDec_lt
  have hdec_sel : 2 * (5 * bfvSelectNoise (2 ^ 1) 5 cmpQ 11 3 1 1
      (bfvEqNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 1) 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h4 : 1 + 1 + cmpQ % 5 ≤ 4 := by
      rw [cmpQ_mod_five]
    have h := cmpMulNoise_le cmpEqNoise_le h4 (by omega) (by omega)
    simp only [bfvSelectNoise, cmpQ] at h ⊢
    omega
  have heq := batchEquiv_decrypt_bfvEq (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_a ct_b
    _ _ _ _ (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1 hdec_eq
  obtain ⟨v_eq, hph_eq, hv_eq⟩ := bfvEq_phase_and_noise_le cmpKey cmpRlk ct_a ct_b _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1
    fun _ => ⟨by decide, cmpQ_le_gadget, cmp_coeff_le_one_key, fun _ => cmpNoiseR, cmpRlk_isKSK,
      fun _ => cmp_coeff_le_one_noiseR⟩
  let m_eq := aeval ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 3) -
    (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 1)) (eqPoly 5)
  let u_eq := batchEquiv (m := 1) (by decide) 2 hprim m_eq
  have hsymm : (batchEquiv (m := 1) (by decide) 2 hprim).symm u_eq = m_eq :=
    RingEquiv.symm_apply_apply _ _
  have hueq (r : Fin 2) : u_eq r ⟨0, by decide⟩ =
      if cmpSlots 2 3 r ⟨0, by decide⟩ = cmpSlots 2 1 r ⟨0, by decide⟩ then 1 else 0 := by
    have h := map_aeval_zmod ((Pi.evalRingHom _ (⟨0, by decide⟩ : Fin (2 ^ 1 / 2))).comp
      ((Pi.evalRingHom _ r).comp (batchEquiv (m := 1) (by decide) 2 hprim).toRingHom))
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 3) -
        (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 1)) (eqPoly 5)
    simpa only [u_eq, m_eq, RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.coe_toRingHom,
      map_sub, Pi.sub_apply, RingEquiv.apply_symm_apply, eval_eqPoly_sub] using h
  have hph_eq' : PhaseRel 5 (castPoly cmpKey) ct_eq
      (plainLift ((batchEquiv (m := 1) (by decide) 2 hprim).symm u_eq)) v_eq := by
    rw [hsymm]
    exact hph_eq
  have hsel := batchEquiv_decrypt_bfvSelect (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_eq ct_x ct_y
    u_eq _ _ v_eq _ _ hph_eq' (phase_encrypt ..) (phase_encrypt ..) hv_eq
    cmp_coeff_le_one_2 cmp_coeff_le_one_3 hdec_sel
  have hne31 : (3 : ZMod 5) ≠ 1 := fun h => by
    have := congrArg ZMod.val h
    exact absurd this (by decide)
  have hu0 : u_eq 0 ⟨0, by decide⟩ = 1 := (hueq 0).trans (ite_eq_left rfl)
  have hu1 : u_eq 1 ⟨0, by decide⟩ = 0 := (hueq 1).trans (ite_eq_right hne31)
  refine ⟨(heq 0 ⟨0, by decide⟩).trans (ite_eq_left rfl),
    (heq 1 ⟨0, by decide⟩).trans (ite_eq_right hne31), ?_, ?_⟩
  · have h := hsel 0 ⟨0, by decide⟩ (Or.inl hu0)
    rw [hu0] at h
    exact h
  · have h := hsel 1 ⟨0, by decide⟩ (Or.inr hu1)
    rw [hu1] at h
    exact h

-- W2: SIMD `bfvSign` + `bfvLt` at `m = 1, d = 2, t = 5, q = 2 ^ 33`, `ζ = 2`, on half-range inputs
-- `a = (1, 2)` and `b = (2, 0)` with distinct nonzero masks and noises. Slot `(0, 0)` has `1 < 2`
-- (`sign = 1, lt = 1`); slot `(1, 0)` has `2 > 0` (`sign = -1, lt = 0`).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let ct_a := encrypt 5 (castPoly cmpKey) cmpMask₀ cmpNoise₀
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 2))
    let ct_b := encrypt 5 (castPoly cmpKey) cmpMask₁ cmpNoise₁
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 0))
    let dec (ct : Ciphertext (2 ^ 1) cmpQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 (castPoly cmpKey) ct)
    dec (bfvSign 5 11 3 cmpRlk (ct_b - ct_a)) 0 ⟨0, by decide⟩ = 1 ∧
      dec (bfvSign 5 11 3 cmpRlk (ct_b - ct_a)) 1 ⟨0, by decide⟩ = -1 ∧
      dec (bfvLt 5 11 3 cmpRlk ct_a ct_b) 0 ⟨0, by decide⟩ = 1 ∧
      dec (bfvLt 5 11 3 cmpRlk ct_a ct_b) 1 ⟨0, by decide⟩ = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim ct_a ct_b dec
  have hsgn_le := cmpSignNoise_le (B := 4) le_rfl
  have hdec_s : 2 * (5 * bfvSignNoise (2 ^ 1) 5 cmpQ 11 3 1 1 (1 + 1 + cmpQ % 5) +
      cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h := hsgn_le
    rw [cmpQ_mod_five]
    simp only [cmpQ, Nat.reduceAdd] at h ⊢
    omega
  have hdec_l := cmpLtDec_lt
  obtain ⟨vd, hph_d, hvd⟩ := phase_sub_noise_le (castPoly cmpKey) ct_b ct_a _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_1 cmp_coeff_le_one_0
  have hmd : (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 3) =
      (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 2 0) -
      (batchEquiv (m := 1) (by decide) 2 hprim).symm (cmpSlots 1 2) := by
    rw [← map_sub]
    congr 1
    funext r c
    fin_cases r <;> rfl
  have hsgn := batchEquiv_decrypt_bfvSign (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR)
    (ct_b - ct_a) (cmpSlots 1 3) vd (hmd.symm ▸ hph_d) hvd hdec_s
  have hlt := batchEquiv_decrypt_bfvLt (by decide) 2 hprim cmpQ_le_gadget cmpKey
    cmp_coeff_le_one_key cmpRlk _ cmpRlk_isKSK (fun _ => cmp_coeff_le_one_noiseR) ct_a ct_b _ _ _ _
    (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1 hdec_l
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hsgn 0 ⟨0, by decide⟩).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hsgn 1 ⟨0, by decide⟩).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hlt 0 ⟨0, by decide⟩ (by decide) (by decide)).trans ?_
    simp only [cmpSlots]
    decide
  · refine (hlt 1 ⟨0, by decide⟩ (by decide) (by decide)).trans ?_
    simp only [cmpSlots]
    decide

-- W3: Boundary and range-necessity witness: `bfvPow` at `n = 0, 1` with dummy all-zero `rlk`,
-- exact evaluations and vanishing even coefficients of `signPoly 5`, and half-range necessity
-- (`(ltPoly 5).eval (0 - 3) = 1` despite `¬ (3 < 0)`).
private example (m : Negacyclic (ZMod 5) (2 ^ 1)) :
    let dummy : KeySwitchKey (2 ^ 1) cmpQ 3 := ⟨fun _ => 0⟩
    let ct := encrypt 5 (castPoly cmpKey) cmpMask₀ cmpNoise₀ m
    (∃ v, PhaseRel 5 (castPoly cmpKey) (bfvPow 5 11 3 dummy ct 0)
        (plainLift (1 : Negacyclic (ZMod 5) (2 ^ 1))) v) ∧
      (∃ v', PhaseRel 5 (castPoly cmpKey) (bfvPow 5 11 3 dummy ct 1) (plainLift m) v') ∧
      (signPoly 5).eval 1 = 1 ∧ (signPoly 5).eval 2 = 1 ∧
      (signPoly 5).eval 3 = -1 ∧ (signPoly 5).eval 4 = -1 ∧
      (signPoly 5).coeff 0 = 0 ∧ (signPoly 5).coeff 2 = 0 ∧ (signPoly 5).coeff 4 = 0 ∧
      (ltPoly 5).eval (0 - 3) = 1 ∧ ¬ ((3 : ZMod 5).val < (0 : ZMod 5).val) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  intro dummy ct
  have hpow := bfvPow_phase_and_noise_le (b := 11) (B_ksk := 1) (B_s := 1) cmpKey dummy ct m
    cmpNoise₀ (phase_encrypt ..) cmp_coeff_le_one_0
  refine ⟨?_, ?_, eval_signPoly_pos (by decide) (by decide),
    eval_signPoly_pos (by decide) (by decide),
    eval_signPoly_neg (by decide) (by decide), eval_signPoly_neg (by decide) (by decide),
    coeff_signPoly_even hodd 0, coeff_signPoly_even hodd 1, coeff_signPoly_even hodd 2, ?_,
    by decide⟩
  · obtain ⟨v, hph, -⟩ := hpow 0 (by omega)
    exact ⟨v, by simpa only [pow_zero] using hph⟩
  · obtain ⟨v', hph', -⟩ := hpow 1 (by omega)
    exact ⟨v', by simpa only [pow_one] using hph'⟩
  · have h2 : (0 : ZMod 5) - 3 = 2 := rfl
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    have hge1 : 1 ≤ (2 : ZMod 5).val := by omega
    have hle2 : (2 : ZMod 5).val ≤ (5 - 1) / 2 := by omega
    have hs2 : (signPoly 5).eval 2 = 1 := eval_signPoly_pos hge1 hle2
    simp only [h2, ltPoly, eval_mul, eval_C, eval_add, eval_pow, eval_X, inv_two_five, hs2]
    exact zmod5_lt_check

-- W4: Positive scalar witness instantiating `bfvEq_decrypt_correct`, `bfvSign_decrypt_correct`,
-- and `bfvLt_decrypt_correct` at prime `t = 5` with nonzero key, masks, noises, and RLK.
private example :
    let enc (a : Negacyclic (ZMod cmpQ) (2 ^ 1)) (v : Negacyclic ℤ (2 ^ 1)) (c : ZMod 5) :=
      encrypt 5 (castPoly cmpKey) a v (algebraMap (ZMod 5) (Negacyclic (ZMod 5) (2 ^ 1)) c)
    let ct₁ := enc cmpMask₀ cmpNoise₀ 1
    let ct₂ := enc cmpMask₁ cmpNoise₁ 2
    let ct₃ := enc cmpMask₂ cmpNoise₂ 3
    decrypt 5 (castPoly cmpKey) (bfvEq 5 11 3 cmpRlk ct₁ ct₁) = 1 ∧
      decrypt 5 (castPoly cmpKey) (bfvEq 5 11 3 cmpRlk ct₁ ct₂) = 0 ∧
      decrypt 5 (castPoly cmpKey) (bfvSign 5 11 3 cmpRlk ct₂) = 1 ∧
      decrypt 5 (castPoly cmpKey) (bfvSign 5 11 3 cmpRlk ct₃) = -1 ∧
      decrypt 5 (castPoly cmpKey) (bfvLt 5 11 3 cmpRlk ct₁ ct₂) = 1 ∧
      decrypt 5 (castPoly cmpKey) (bfvLt 5 11 3 cmpRlk ct₂ ct₁) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro enc ct₁ ct₂ ct₃
  have hkey : 3 ≤ 5 → cmpQ ≤ 2 ^ (3 * 11) ∧ (∀ i, |cmpKey.coeffs i| ≤ (1 : ℕ)) ∧
      ∃ e_int : Fin 3 → Negacyclic ℤ (2 ^ 1),
        IsKSK 11 (castPoly cmpKey) (castPoly cmpKey ^ 2) cmpRlk e_int ∧
          ∀ j i, |(e_int j).coeffs i| ≤ (1 : ℕ) :=
    fun _ => ⟨cmpQ_le_gadget, cmp_coeff_le_one_key, fun _ => cmpNoiseR, cmpRlk_isKSK,
      fun _ => cmp_coeff_le_one_noiseR⟩
  have hdec_s : 2 * (5 * bfvSignNoise (2 ^ 1) 5 cmpQ 11 3 1 1 1 + cmpQ % 5 * (5 - 1)) < cmpQ := by
    have h := cmpSignNoise_le (B := 1) (by decide)
    simp only [cmpQ] at h ⊢
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using bfvEq_decrypt_correct cmpKey cmpRlk ct₁ ct₁ (1 : ZMod 5) 1 cmpNoise₀ cmpNoise₀
      (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_0 hkey cmpEqDec_lt
  · have h := bfvEq_decrypt_correct cmpKey cmpRlk ct₁ ct₂ (1 : ZMod 5) 2 cmpNoise₀ cmpNoise₁
      (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0 cmp_coeff_le_one_1 hkey cmpEqDec_lt
    simpa [show (1 : ZMod 5) ≠ 2 by decide] using h
  · have h := bfvSign_decrypt_correct (by decide : (5 : ℕ) ≠ 2) cmpKey cmpRlk ct₂ (2 : ZMod 5)
      cmpNoise₁ (phase_encrypt ..) cmp_coeff_le_one_1 (fun _ => hkey (by decide)) hdec_s
    simpa [show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5).val ≤ (5 - 1) / 2 by decide] using h
  · have h := bfvSign_decrypt_correct (by decide : (5 : ℕ) ≠ 2) cmpKey cmpRlk ct₃ (3 : ZMod 5)
      cmpNoise₂ (phase_encrypt ..) cmp_coeff_le_one_2 (fun _ => hkey (by decide)) hdec_s
    simpa [show (3 : ZMod 5) ≠ 0 by decide,
      show ¬ (3 : ZMod 5).val ≤ (5 - 1) / 2 by decide] using h
  · have h := bfvLt_decrypt_correct (by decide : (5 : ℕ) ≠ 2) cmpKey cmpRlk ct₁ ct₂ (1 : ZMod 5) 2
      cmpNoise₀ cmpNoise₁ (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_0
      cmp_coeff_le_one_1 hkey cmpLtDec_lt (by decide) (by decide)
    simpa [show (1 : ZMod 5).val < (2 : ZMod 5).val by decide] using h
  · have h := bfvLt_decrypt_correct (by decide : (5 : ℕ) ≠ 2) cmpKey cmpRlk ct₂ ct₁ (2 : ZMod 5) 1
      cmpNoise₁ cmpNoise₀ (phase_encrypt ..) (phase_encrypt ..) cmp_coeff_le_one_1
      cmp_coeff_le_one_0 hkey cmpLtDec_lt (by decide) (by decide)
    simpa [show ¬ (2 : ZMod 5).val < (1 : ZMod 5).val by decide] using h

-- W5: Negative/boundary witness showing necessity of both `[Fact t.Prime]` and the scalar /
-- CRT-split domain guard:
-- (1) At composite odd `t = 9` on half-range `0 < 3 ≤ 4`, `eqPoly 9` reports false equality `1`,
--     `signPoly 9` returns `3 ∉ {0, 1, -1}`, and `ltPoly 9` returns `6 ∉ {0, 1}`.
-- (2) Even at odd prime `t = 3`, over unsplit `Negacyclic (ZMod 3) 2` (`X ^ 2 + 1` irreducible,
--     so no primitive 4th root of unity exists in `ZMod 3`), non-scalar `X ≠ 0` gives
--     `aeval X (eqPoly 3) = ![2, 0] ∉ {0, 1}` and `aeval X (ltPoly 3) = ![1, 2] ∉ {0, 1}`.
private example :
    Odd 9 ∧ ¬ Nat.Prime 9 ∧ (0 : ZMod 9) ≠ 3 ∧ (3 : ZMod 9).val ≤ (9 - 1) / 2 ∧
      (eqPoly 9).eval (0 - 3) = 1 ∧ (signPoly 9).eval 3 = 3 ∧ (ltPoly 9).eval (3 - 0) = 6 ∧
      Nat.Prime 3 ∧ (¬ ∃ ζ : ZMod 3, IsPrimitiveRoot ζ (2 * 2 ^ 1)) ∧
      let mX : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![0, 1]
      mX ≠ 0 ∧ aeval (mX - 0) (eqPoly 3) = Negacyclic.ofCoeffs ![2, 0] ∧
        aeval (mX - 0) (ltPoly 3) = Negacyclic.ofCoeffs ![1, 2] := by
  have hsgn9 : (signPoly 9).eval (3 : ZMod 9) = 3 := by
    simp only [signPoly, Nat.reduceSub, Nat.reduceDiv, Finset.sum_Icc_succ_top,
      (by decide : (1 : ℕ) ≤ 2), (by decide : (1 : ℕ) ≤ 3), (by decide : (1 : ℕ) ≤ 4),
      Finset.Icc_self, Finset.sum_singleton, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    decide
  have hinv9 : (2 : ZMod 9)⁻¹ = 5 := ZMod.inv_eq_of_mul_eq_one 9 2 5 rfl
  have hinv3 : (2 : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 2 2 rfl
  refine ⟨⟨4, rfl⟩, by decide, by decide, by decide, ?_, hsgn9, ?_, by decide, ?_, by decide, ?_,
    ?_⟩
  · simp only [eqPoly, eval_sub, eval_one, eval_pow, eval_X]
    decide
  · simp only [ltPoly, sub_zero, eval_mul, eval_C, eval_add, hsgn9, eval_pow, eval_X, hinv9]
    decide
  · rintro ⟨ζ, hζ⟩
    have h4 : ζ ^ 4 = 1 := hζ.pow_eq_one
    have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    fin_cases ζ <;> revert h4 h2 <;> decide
  · simp only [eqPoly, sub_zero, map_sub, map_one, map_pow, aeval_X]
    ext i
    fin_cases i <;> decide
  · simp only [ltPoly, signPoly, sub_zero, Nat.reduceSub, Nat.reduceDiv, Finset.Icc_self,
      Finset.sum_singleton, map_mul, aeval_C, map_add, map_sub, map_pow, aeval_X, hinv3]
    ext i
    fin_cases i <;> decide

end Cslib.Crypto.RLWE.BFV
