/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Foundations.Data.Polynomial.FiniteFieldCompare
public import CslibFrontier.Init

import Mathlib.Tactic.NormNum

/-!
# Exact Homomorphic Equality, Sign, Comparison, and Selection in BGV

Defines and verifies secret-bound-free, computable homomorphic evaluation of the finite-field
comparison polynomials from `CslibFrontier/Foundations/Data/Polynomial/FiniteFieldCompare.lean`
for Brakerski--Gentry--Vaikuntanathan (BGV) ciphertexts over `R_q = ℤ_q[X] / (X^d + 1)`, lifted
componentwise across all `2 ^ m` CRT slots via `SlotBatching.batchEquiv` (background:
[BrakerskiGentryVaikuntanathan2014], [GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Homomorphic BGV comparison operations and noise bounds** (`bgvPow`, `bgvEq`, `bgvSelect`,
   `bgvOddSum`, `bgvSign`, `bgvLt`): all six operations and their `ℕ`-valued worst-case `ℓ_∞` noise
   bounds (`bgvPowNoise`, `bgvEqNoise`, `bgvSelectNoise`, `bgvOddSumNoise`, `bgvSignNoise`,
   `bgvLtNoise`) are computable, `@[expose]`, and independent of any secret-key norm bound `B_s`.
   Scalar multiplications reuse `BGV.bgvScalarMul` with centered representatives `ZMod.valMinAbs`
   (bounding scalar magnitude by `t / 2` for `t ≠ 0`, with zero `q % t` rounding term).
   Relinearization keys and modulus bounds are guarded sharply: `2 ≤ n →` for `bgvPow`, `3 ≤ t →`
   for `bgvEq` and `bgvLt`, `∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0 →` for `bgvOddSum`, and `5 ≤ t →` for
   `bgvSign`.
2. **Decryption correctness and SIMD slotwise lifting** (`bgv{Eq,Select,Sign,Lt}_decrypt_correct`,
   `batchEquiv_decrypt_bgv{Eq,Select,Sign,Lt}`): exact decryption whenever `2 * B_out < q`, guarded
   sharply on `d ≠ 0` (and `2 ≤ t` / `3 ≤ t` / `5 ≤ t` where active, with no separate `[NeZero q]`
   or `q % t` rounding term), and simultaneous slotwise evaluation across all `2 × (2 ^ m / 2)` CRT
   slots.

## Scope

All bounds are deterministic worst-case `ℓ_∞` coefficient noise bounds over single-level BGV
(`CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean`) using unsigned base-`2 ^ b`
relinearization via `RLWE.mulRelin`. Modulus switching, RNS variants, probabilistic/sub-Gaussian
noise tails, and full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvPow`, `Cslib.Crypto.RLWE.BGV.bgvEq`,
  `Cslib.Crypto.RLWE.BGV.bgvSelect`, `Cslib.Crypto.RLWE.BGV.bgvOddSum`,
  `Cslib.Crypto.RLWE.BGV.bgvSign`, `Cslib.Crypto.RLWE.BGV.bgvLt`: computable homomorphic BGV
  exponentiation, equality, selection, odd-polynomial summation, sign, and less-than.
* `Cslib.Crypto.RLWE.BGV.bgvPowNoise`, `Cslib.Crypto.RLWE.BGV.bgvEqNoise`,
  `Cslib.Crypto.RLWE.BGV.bgvSelectNoise`, `Cslib.Crypto.RLWE.BGV.bgvOddSumNoise`,
  `Cslib.Crypto.RLWE.BGV.bgvSignNoise`, `Cslib.Crypto.RLWE.BGV.bgvLtNoise`: matching secret-bound-
  free `ℕ`-valued worst-case `ℓ_∞` noise bounds.
* `Cslib.Crypto.RLWE.BGV.signZMod`: semantic centered sign on `ZMod t` (`0` at `0`, `1` on
  `[1, (t - 1) / 2]`, `-1` on `((t - 1) / 2, t)`).

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvPow_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvEq_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvSelect_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvOddSum_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvSign_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.bgvLt_phase_and_noise_le`: phase invariants and sharp-guarded noise
  bounds.
* `Cslib.Crypto.RLWE.BGV.bgvEq_decrypt_correct`,
  `Cslib.Crypto.RLWE.BGV.bgvSelect_decrypt_correct`,
  `Cslib.Crypto.RLWE.BGV.bgvSign_decrypt_correct`,
  `Cslib.Crypto.RLWE.BGV.bgvLt_decrypt_correct`: exact ring-level decryption correctness.
* `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_bgvEq`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_bgvSelect`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_bgvSign`,
  `Cslib.Crypto.RLWE.BGV.batchEquiv_decrypt_bgvLt`: exact SIMD slotwise decryption correctness.
* `Cslib.Crypto.RLWE.BGV.abs_zsmul_one_coeffs_le`,
  `Cslib.Crypto.RLWE.BGV.algebraMap_sub_shift_eq`,
  `Cslib.Crypto.RLWE.BGV.algebraMap_injective`,
  `Cslib.Crypto.RLWE.BGV.ite_one_zero_ne_of_decide_ne`,
  `Cslib.Crypto.RLWE.BGV.aeval_eqPoly_algebraMap`,
  `Cslib.Crypto.RLWE.BGV.aeval_signPoly_algebraMap`,
  `Cslib.Crypto.RLWE.BGV.aeval_ltPoly_algebraMap`,
  `Cslib.Crypto.RLWE.BGV.bgvLt_two_phase_eq_zero`: reusable scalar-shift, injectivity,
  polynomial-evaluation, and `t = 2` zero-phase helpers.
* `Cslib.Crypto.RLWE.BGV.bgvEq_phase_zero_rlk`,
  `Cslib.Crypto.RLWE.BGV.bgvSign_phase_zero_rlk`,
  `Cslib.Crypto.RLWE.BGV.bgvLt_phase_zero_rlk`: zero-secret, zero-RLK phase and noise bounds
  requiring no `q ≤ 2 ^ (ℓ * b)` decomposition hypothesis.

## References

Background references only:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1--36, 2014 (ITCS 2012).
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open Polynomial

/-! ### 1. Computable Operations and Secret-Bound-Free Noise Bounds -/

/-- Binary square-and-multiply in BGV using `RLWE.mulRelin`, materializing intermediate products
so recursive calls do not stack `Fin d` closures. -/
@[expose] def bgvPow {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => ⟨0, 1⟩
  | 1 => ct
  | n + 2 =>
    let half := bgvPow b ℓ rlk ct ((n + 2) / 2)
    let sq := materializeCiphertext (mulRelin b ℓ rlk half half)
    if (n + 2) % 2 = 0 then sq else materializeCiphertext (mulRelin b ℓ rlk sq ct)

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bgvPow`. -/
@[expose] def bgvPowNoise (d t b ℓ B_ksk B : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => B
  | n + 2 =>
    let hB := bgvPowNoise d t b ℓ B_ksk B ((n + 2) / 2)
    let ks := t * ℓ * d * (2 ^ b - 1) * B_ksk
    let sB := d * hB * hB + ks
    if (n + 2) % 2 = 0 then sB else d * sB * B + ks

/-- Homomorphic equality `1 - (ct_a - ct_b) ^ (t - 1)` in BGV, materializing the difference and
output ciphertexts. -/
@[expose] def bgvEq (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_a - ct_b)
  materializeCiphertext (⟨0, 1⟩ - bgvPow b ℓ rlk diff (t - 1))

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `bgvEq`. -/
@[expose] def bgvEqNoise (d t b ℓ B_ksk B_a B_b : ℕ) : ℕ :=
  1 + bgvPowNoise d t b ℓ B_ksk (B_a + B_b) (t - 1)

/-- Homomorphic selection `ct_y + ct_c * (ct_x - ct_y)` in BGV, materializing the difference and
output ciphertexts. -/
@[expose] def bgvSelect {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_c ct_x ct_y : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_x - ct_y)
  materializeCiphertext (ct_y + mulRelin b ℓ rlk ct_c diff)

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `bgvSelect`. -/
@[expose] def bgvSelectNoise (d t b ℓ B_ksk B_c B_x B_y : ℕ) : ℕ :=
  B_y + (d * B_c * (B_x + B_y) + t * ℓ * d * (2 ^ b - 1) * B_ksk)

/-- Evaluate an odd polynomial `∑ k ∈ range n, c k * X ^ (2 * k + 1)` homomorphically in BGV,
skipping zero coefficients and scaling each nonzero term by its centered representative
`(c k).valMinAbs`. -/
@[expose] def bgvOddSum (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (c : ℕ → ZMod t) (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => 0
  | n + 1 =>
    let acc := bgvOddSum t b ℓ rlk c ct n
    if c n = 0 then acc
    else
      materializeCiphertext
        (acc + bgvScalarMul (c n).valMinAbs (bgvPow b ℓ rlk ct (2 * n + 1)))

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` tracked along `bgvOddSum` (skipping zero
coefficients and using centered scalar magnitudes `(c k).valMinAbs.natAbs ≤ t / 2` for `t ≠ 0`). -/
@[expose] def bgvOddSumNoise (d t b ℓ B_ksk B : ℕ) (c : ℕ → ZMod t) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let acc := bgvOddSumNoise d t b ℓ B_ksk B c n
    if c n = 0 then acc
    else acc + (c n).valMinAbs.natAbs * bgvPowNoise d t b ℓ B_ksk B (2 * n + 1)

/-- Homomorphic evaluation of `signPoly t` in BGV, summing only odd powers. -/
@[expose] def bgvSign (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  bgvOddSum t b ℓ rlk (signPolyCoeff t) ct ((t - 1) / 2)

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `bgvSign`. -/
@[expose] def bgvSignNoise (d t b ℓ B_ksk B : ℕ) : ℕ :=
  bgvOddSumNoise d t b ℓ B_ksk B (signPolyCoeff t) ((t - 1) / 2)

/-- Homomorphic evaluation of `ltPoly t` on `ct_b - ct_a` in BGV, scaling by centered
`((2 : ZMod t)⁻¹).valMinAbs`. -/
@[expose] def bgvLt (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) : Ciphertext d q :=
  let diff := materializeCiphertext (ct_b - ct_a)
  let sum := materializeCiphertext (bgvSign t b ℓ rlk diff + bgvPow b ℓ rlk diff (t - 1))
  bgvScalarMul ((2 : ZMod t)⁻¹).valMinAbs sum

/-- Secret-bound-free worst-case `ℓ_∞` noise bound in `ℕ` for `bgvLt`. -/
@[expose] def bgvLtNoise (d t b ℓ B_ksk B_a B_b : ℕ) : ℕ :=
  let B_d := B_b + B_a
  ((2 : ZMod t)⁻¹).valMinAbs.natAbs *
    (bgvSignNoise d t b ℓ B_ksk B_d + bgvPowNoise d t b ℓ B_ksk B_d (t - 1))

/-- Semantic centered sign on `ZMod t`: `0` at `0`, `1` on positive half-range
`1 ≤ x.val ≤ (t - 1) / 2`, and `-1` on negative half-range `(t - 1) / 2 < x.val`. -/
@[expose] def signZMod {t : ℕ} (x : ZMod t) : ZMod t :=
  if x = 0 then 0 else if x.val ≤ (t - 1) / 2 then 1 else -1

/-- Coefficientwise `ℓ_∞` bound `|(c • 1).coeffs i| ≤ |c|` on scalar integer polynomials. -/
theorem abs_zsmul_one_coeffs_le {d : ℕ} (c : ℤ) (i : Fin d) :
    |(c • (1 : Negacyclic ℤ d)).coeffs i| ≤ |c| := by
  rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  have h1 : |(1 : Negacyclic ℤ d).coeffs i| ≤ 1 := by
    simpa only [Int.cast_one] using Negacyclic.abs_one_coeffs_le i
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- Subtracting `r • castPoly (c • 1)` from a scalar plaintext shifts it to
`x - (c : ZMod t) * r`. -/
theorem algebraMap_sub_shift_eq {d t : ℕ} (x r : ZMod t) (c : ℤ) :
    algebraMap (ZMod t) (Negacyclic (ZMod t) d) x -
      r • castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
    algebraMap (ZMod t) (Negacyclic (ZMod t) d) (x - (c : ZMod t) * r) := by
  have hcast : castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (c : ZMod t) := by
    rw [show castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
        (c : ZMod t) • castPoly (q := t) (1 : Negacyclic ℤ d) by
      simpa only [Int.coe_castRingHom] using mapPoly_smul (Int.castRingHom (ZMod t)) c 1,
      map_one, Algebra.algebraMap_eq_smul_one]
  rw [hcast, Algebra.smul_def, ← map_mul, mul_comm r, ← map_sub]

/-- Injectivity of `algebraMap R (Negacyclic R d)` when `d ≠ 0`. -/
theorem algebraMap_injective {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (algebraMap R (Negacyclic R d)) := fun _ _ heq => by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hc := congrArg (fun p : Negacyclic R d => p.coeffs i₀) heq
  simpa only [Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
    Negacyclic.coeffs_one, i₀, ↓reduceIte, smul_eq_mul, mul_one] using hc

/-- Distinct Boolean decisions map to distinct `0`/`1` elements in `Negacyclic R d` for any
nontrivial ring `R` and `d ≠ 0`. -/
theorem ite_one_zero_ne_of_decide_ne {R : Type*} [Ring R] [Nontrivial R] {d : ℕ} (hd : d ≠ 0)
    {P Q : Prop} [Decidable P] [Decidable Q] (hne : decide P ≠ decide Q) :
    (if P then (1 : Negacyclic R d) else 0) ≠ if Q then 1 else 0 := fun heq => by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hc := congrArg (fun p : Negacyclic R d => p.coeffs i₀) heq
  by_cases hP : P <;> by_cases hQ : Q
  · exact hne (by simp [hP, hQ])
  · simp [hP, hQ, i₀, Negacyclic.coeffs_one] at hc
  · simp [hP, hQ, i₀, Negacyclic.coeffs_one] at hc
  · exact hne (by simp [hP, hQ])

/-- Evaluating `eqPoly t` on the difference of two scalar plaintexts gives `if x_a = x_b then 1
else 0` over prime `ZMod t`. -/
theorem aeval_eqPoly_algebraMap {d t : ℕ} [Fact t.Prime] (x_a x_b : ZMod t) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a -
        algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b) (eqPoly t) =
      if x_a = x_b then 1 else 0 := by
  rw [← map_sub, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, eval_eqPoly_sub,
    apply_ite (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), map_one, map_zero]

/-- Evaluating `signPoly t` on a scalar plaintext gives `algebraMap (ZMod t) _ (signZMod x)`
over odd prime `ZMod t`. -/
theorem aeval_signPoly_algebraMap {d t : ℕ} [Fact t.Prime] (ht : Odd t) (x : ZMod t) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x) (signPoly t) =
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x) := by
  have ht2 : t ≠ 2 := fun h => by
    subst h
    exact absurd ht (by decide)
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, eval_signPoly_eq_ite ht2,
    signZMod]

/-- Evaluating `ltPoly t` on the difference of two half-range scalar plaintexts gives
`if x_a.val < x_b.val then 1 else 0` over prime `ZMod t`. -/
theorem aeval_ltPoly_algebraMap {d t : ℕ} [Fact t.Prime] {x_a x_b : ZMod t}
    (ha : x_a.val ≤ (t - 1) / 2) (hb : x_b.val ≤ (t - 1) / 2) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b -
        algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a) (ltPoly t) =
      if x_a.val < x_b.val then 1 else 0 := by
  rw [← map_sub, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    eval_ltPoly_sub_eq_ite ha hb,
    apply_ite (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), map_one, map_zero]

/-- For `t = 2`, `((2 : ZMod 2)⁻¹).valMinAbs = 0`, so `bgvLt 2` has identically zero phase. -/
theorem bgvLt_two_phase_eq_zero {d q ℓ : ℕ} (b : ℕ) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) :
    (bgvLt 2 b ℓ rlk ct_a ct_b).phase s = 0 := by
  have hz : ((2 : ZMod 2)⁻¹).valMinAbs = 0 := by
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, ZMod.inv_zero, ZMod.valMinAbs_zero]
  rw [bgvLt, hz, bgvScalarMul, materializeCiphertext_eq, Ciphertext.phase_smul, Int.cast_zero,
    zero_smul]

/-! ### 2. Phase and Noise Invariants -/

private theorem sub_phase_and_noise_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    (ct₁ - ct₂).phase s = castPoly (v₁ - v₂) ∧ castPoly (q := t) (v₁ - v₂) = m₁ - m₂ ∧
      ∀ i : Fin d, |(v₁ - v₂).coeffs i| ≤ (B₁ + B₂ : ℕ) :=
  ⟨by rw [Ciphertext.phase_sub, hph₁, hph₂, map_sub], by rw [map_sub, hm₁, hm₂], fun i => by
    simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
      (abs_sub _ _).trans (add_le_add (hv₁ i) (hv₂ i))⟩

/-- Phase invariant and secret-bound-free noise bound for `bgvPow`: the input phase hypothesis is
only required when `n ≠ 0`, and relinearization keys and modulus bounds only when `2 ≤ n`. -/
theorem bgvPow_phase_and_noise_le {d t q : ℕ} (b ℓ B_ksk B : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) :
    ∀ n : ℕ,
      (n ≠ 0 → ∃ v : Negacyclic ℤ d,
        ct.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B) →
      (2 ≤ n → 0 < q) → (2 ≤ n → q ≤ 2 ^ (ℓ * b)) →
      (2 ≤ n → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j) →
      (2 ≤ n → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        (bgvPow b ℓ rlk ct n).phase s = castPoly v' ∧
        castPoly (q := t) v' = m ^ n ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ bgvPowNoise d t b ℓ B_ksk B n
  | 0, _, _, _, _, _ =>
    ⟨1, by simp [bgvPow, Ciphertext.phase], by simp,
      fun i => by simpa [bgvPowNoise] using Negacyclic.abs_one_coeffs_le i⟩
  | 1, hph_in, _, _, _, _ => by
    obtain ⟨v, hph, hm, hv⟩ := hph_in (by omega)
    exact ⟨v, by simpa [bgvPow] using hph, by simpa using hm, by simpa [bgvPowNoise] using hv⟩
  | n + 2, hph_in, hq_pos, hq, hrlk, he => by
    have h2 : 2 ≤ n + 2 := by omega
    have : NeZero q := ⟨(hq_pos h2).ne'⟩
    obtain ⟨v, hph, hm, hv⟩ := hph_in (by omega)
    obtain ⟨vh, hph_h, hm_h, hvh⟩ :=
      bgvPow_phase_and_noise_le b ℓ B_ksk B s rlk e_int ct m ((n + 2) / 2)
        (fun _ => ⟨v, hph, hm, hv⟩) (fun _ => hq_pos h2) (fun _ => hq h2)
        (fun _ => hrlk h2) (fun _ => he h2)
    obtain ⟨hph_s, hm_s, hvs⟩ := mul_phase_and_noise_le b ℓ B_ksk _ _ (hq h2) s rlk e_int
      (hrlk h2) (he h2) _ _ vh vh _ _ hph_h hph_h hm_h hm_h hvh hvh
    rw [bgvPow, bgvPowNoise]
    dsimp only
    simp only [materializeCiphertext_eq]
    split_ifs with heven
    · have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) = m ^ (n + 2) := by
        rw [← pow_add]
        congr 1
        omega
      exact ⟨_, hph_s, hm_s.trans hexp, hvs⟩
    · obtain ⟨hph_p, hm_p, hvp⟩ := mul_phase_and_noise_le b ℓ B_ksk _ _ (hq h2) s rlk e_int
        (hrlk h2) (he h2) _ _ _ v _ _ hph_s hph hm_s hm hvs hv
      have hexp : m ^ ((n + 2) / 2) * m ^ ((n + 2) / 2) * m = m ^ (n + 2) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      exact ⟨_, hph_p, hm_p.trans hexp, hvp⟩

/-- Phase invariant and secret-bound-free noise bound for `bgvEq`: input phases are required only
when `2 ≤ t`, and relinearization keys and modulus bounds only when `3 ≤ t`. -/
theorem bgvEq_phase_and_noise_le {d t q : ℕ} (b ℓ B_ksk B_a B_b : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (hph_a : 2 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧
      ∀ i : Fin d, |v_a.coeffs i| ≤ B_a)
    (hph_b : 2 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧
      ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hq_pos : 3 ≤ t → 0 < q) (hq : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 3 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      (bgvEq t b ℓ rlk ct_a ct_b).phase s = castPoly v ∧
      castPoly (q := t) v = aeval (m_a - m_b) (eqPoly t) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvEqNoise d t b ℓ B_ksk B_a B_b := by
  by_cases ht2 : 2 ≤ t
  · obtain ⟨v_a, ha_ph, ha_m, ha_b⟩ := hph_a ht2
    obtain ⟨v_b, hb_ph, hb_m, hb_b⟩ := hph_b ht2
    obtain ⟨hd_ph, hd_m, hd_b⟩ := sub_phase_and_noise_le s ct_a ct_b v_a v_b m_a m_b
      ha_ph hb_ph ha_m hb_m ha_b hb_b
    obtain ⟨vp, hp_ph, hp_m, hp_b⟩ :=
      bgvPow_phase_and_noise_le b ℓ B_ksk (B_a + B_b) s rlk e_int
        (materializeCiphertext (ct_a - ct_b)) (m_a - m_b) (t - 1)
        (fun _ => ⟨v_a - v_b, by simpa [materializeCiphertext_eq] using hd_ph, hd_m, hd_b⟩)
        (fun h => hq_pos (by omega)) (fun h => hq (by omega))
        (fun h => hrlk (by omega)) (fun h => he (by omega))
    obtain ⟨ho_ph, ho_m, ho_b⟩ := sub_phase_and_noise_le (B₁ := 1) s ⟨0, 1⟩ _ 1 vp 1 _
      (by simp [Ciphertext.phase]) hp_ph (by simp) hp_m Negacyclic.abs_one_coeffs_le hp_b
    exact ⟨1 - vp, by simpa [bgvEq, materializeCiphertext_eq] using ho_ph,
      by simpa [eqPoly, map_sub, map_one, map_pow, aeval_X] using ho_m, ho_b⟩
  · have ht0 : t - 1 = 0 := by omega
    refine ⟨0, ?_, ?_, fun _ => by simp⟩
    · simp [bgvEq, ht0, bgvPow, materializeCiphertext_eq, Ciphertext.phase]
    · simp [eqPoly, ht0]

/-- Phase invariant and secret-bound-free noise bound for `bgvSelect`. -/
theorem bgvSelect_phase_and_noise_le {d t q : ℕ} (b ℓ B_ksk B_c B_x B_y : ℕ)
    (hq_pos : 0 < q) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (v_c v_x v_y : Negacyclic ℤ d)
    (m_c m_x m_y : Negacyclic (ZMod t) d)
    (hph_c : ct_c.phase s = castPoly v_c) (hph_x : ct_x.phase s = castPoly v_x)
    (hph_y : ct_y.phase s = castPoly v_y)
    (hm_c : castPoly (q := t) v_c = m_c) (hm_x : castPoly (q := t) v_x = m_x)
    (hm_y : castPoly (q := t) v_y = m_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y) :
    ∃ v : Negacyclic ℤ d,
      (bgvSelect b ℓ rlk ct_c ct_x ct_y).phase s = castPoly v ∧
      castPoly (q := t) v = m_y + m_c * (m_x - m_y) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvSelectNoise d t b ℓ B_ksk B_c B_x B_y := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  obtain ⟨hd_ph, hd_m, hd_b⟩ := sub_phase_and_noise_le s ct_x ct_y v_x v_y m_x m_y
    hph_x hph_y hm_x hm_y hv_x hv_y
  obtain ⟨hm_ph, hm_mod, hm_bd⟩ := mul_phase_and_noise_le b ℓ B_ksk B_c (B_x + B_y) hq s rlk e_int
    hrlk he ct_c (materializeCiphertext (ct_x - ct_y)) v_c (v_x - v_y) m_c (m_x - m_y)
    hph_c (by simpa [materializeCiphertext_eq] using hd_ph) hm_c hd_m hv_c hd_b
  obtain ⟨ha_ph, ha_m, ha_b⟩ := add_phase_and_noise_le s ct_y _ v_y _ m_y _
    hph_y hm_ph hm_y hm_mod hv_y hm_bd
  exact ⟨_, by simpa [bgvSelect, materializeCiphertext_eq] using ha_ph, ha_m, ha_b⟩

/-- Phase invariant and secret-bound-free noise bound for `bgvOddSum`: input phase is required
only when some coefficient `c k` (`k < n`) is nonzero, and relinearization keys and modulus bounds
only when some `c k` (`1 ≤ k < n`) is nonzero. -/
theorem bgvOddSum_phase_and_noise_le {d t q : ℕ} (b ℓ B_ksk B : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (c : ℕ → ZMod t) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) :
    ∀ n : ℕ,
      ((∃ k, k < n ∧ c k ≠ 0) → ∃ v : Negacyclic ℤ d,
        ct.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B) →
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) → 0 < q) →
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) → q ≤ 2 ^ (ℓ * b)) →
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j) →
      ((∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ 0) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) →
      ∃ v' : Negacyclic ℤ d,
        (bgvOddSum t b ℓ rlk c ct n).phase s = castPoly v' ∧
        castPoly (q := t) v' = ∑ k ∈ Finset.range n, c k • m ^ (2 * k + 1) ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ bgvOddSumNoise d t b ℓ B_ksk B c n
  | 0, _, _, _, _, _ => ⟨0, by simp [bgvOddSum, Ciphertext.phase], by simp, fun _ => by simp⟩
  | n + 1, hph_in, hq_pos, hq, hrlk, he => by
    obtain ⟨va, ha_ph, ha_m, ha_b⟩ :=
      bgvOddSum_phase_and_noise_le b ℓ B_ksk B s rlk e_int c ct m n
        (fun ⟨k, hkn, hck⟩ => hph_in ⟨k, by omega, hck⟩)
        (fun ⟨k, hk1, hkn, hck⟩ => hq_pos ⟨k, hk1, by omega, hck⟩)
        (fun ⟨k, hk1, hkn, hck⟩ => hq ⟨k, hk1, by omega, hck⟩)
        (fun ⟨k, hk1, hkn, hck⟩ => hrlk ⟨k, hk1, by omega, hck⟩)
        (fun ⟨k, hk1, hkn, hck⟩ => he ⟨k, hk1, by omega, hck⟩)
    rw [bgvOddSum, bgvOddSumNoise]
    dsimp only
    by_cases hc : c n = 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨va, ha_ph, by simpa only [Finset.sum_range_succ, hc, zero_smul, add_zero] using ha_m,
        ha_b⟩
    · rw [ite_eq_right hc, ite_eq_right hc, materializeCiphertext_eq]
      obtain ⟨vp, hp_ph, hp_m, hp_b⟩ :=
        bgvPow_phase_and_noise_le b ℓ B_ksk B s rlk e_int ct m (2 * n + 1)
          (fun _ => hph_in ⟨n, Nat.lt_succ_self n, hc⟩)
          (fun h => hq_pos ⟨n, by omega, Nat.lt_succ_self n, hc⟩)
          (fun h => hq ⟨n, by omega, Nat.lt_succ_self n, hc⟩)
          (fun h => hrlk ⟨n, by omega, Nat.lt_succ_self n, hc⟩)
          (fun h => he ⟨n, by omega, Nat.lt_succ_self n, hc⟩)
      obtain ⟨hs_ph, hs_m, hs_b⟩ := bgvScalarMul_phase_and_noise_le s (c n).valMinAbs _ vp _
        hp_ph hp_m hp_b
      rw [ZMod.coe_valMinAbs] at hs_m
      obtain ⟨hadd_ph, hadd_m, hadd_b⟩ := add_phase_and_noise_le s _ _ va _ _ _
        ha_ph hs_ph ha_m hs_m ha_b hs_b
      exact ⟨_, hadd_ph, by simpa only [Finset.sum_range_succ] using hadd_m, hadd_b⟩

/-- Phase invariant and secret-bound-free noise bound for `bgvSign` for odd `t`: input phase is
required only when `3 ≤ t`, and relinearization keys and modulus bounds only when `5 ≤ t`. -/
theorem bgvSign_phase_and_noise_le {d t q : ℕ} (ht : Odd t) (b ℓ B_ksk B : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 3 ≤ t → ∃ v : Negacyclic ℤ d,
      ct.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hq_pos : 5 ≤ t → 0 < q) (hq : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : 5 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 5 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v' : Negacyclic ℤ d,
      (bgvSign t b ℓ rlk ct).phase s = castPoly v' ∧
      castPoly (q := t) v' = aeval m (signPoly t) ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ bgvSignNoise d t b ℓ B_ksk B := by
  rw [aeval_signPoly_eq_sum ht m]
  exact bgvOddSum_phase_and_noise_le b ℓ B_ksk B s rlk e_int (signPolyCoeff t) ct m
    ((t - 1) / 2)
    (fun ⟨_, hkn, _⟩ => hph_in (by omega))
    (fun ⟨_, _, hkn, _⟩ => hq_pos (by omega))
    (fun ⟨_, _, hkn, _⟩ => hq (by omega))
    (fun ⟨_, _, hkn, _⟩ => hrlk (by omega))
    (fun ⟨_, _, hkn, _⟩ => he (by omega))

/-- Phase invariant and secret-bound-free noise bound for `bgvLt` for odd `t`: input phases,
relinearization keys, and modulus bounds are required only when `3 ≤ t`. -/
theorem bgvLt_phase_and_noise_le {d t q : ℕ} (ht : Odd t) (b ℓ B_ksk B_a B_b : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (hph_a : 3 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧
      ∀ i : Fin d, |v_a.coeffs i| ≤ B_a)
    (hph_b : 3 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧
      ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hq_pos : 3 ≤ t → 0 < q) (hq : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : 3 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) :
    ∃ v : Negacyclic ℤ d,
      (bgvLt t b ℓ rlk ct_a ct_b).phase s = castPoly v ∧
      castPoly (q := t) v = aeval (m_b - m_a) (ltPoly t) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvLtNoise d t b ℓ B_ksk B_a B_b := by
  by_cases ht3 : 3 ≤ t
  · obtain ⟨v_a, ha_ph, ha_m, ha_b⟩ := hph_a ht3
    obtain ⟨v_b, hb_ph, hb_m, hb_b⟩ := hph_b ht3
    obtain ⟨hd_ph, hd_m, hd_b⟩ := sub_phase_and_noise_le s ct_b ct_a v_b v_a m_b m_a
      hb_ph ha_ph hb_m ha_m hb_b ha_b
    let diff := materializeCiphertext (ct_b - ct_a)
    have hdiff : ∃ v, diff.phase s = castPoly v ∧ castPoly (q := t) v = m_b - m_a ∧
        ∀ i : Fin d, |v.coeffs i| ≤ B_b + B_a :=
      ⟨v_b - v_a, by simpa [diff, materializeCiphertext_eq] using hd_ph, hd_m, hd_b⟩
    obtain ⟨vs, hs_ph, hs_m, hs_b⟩ :=
      bgvSign_phase_and_noise_le ht b ℓ B_ksk (B_b + B_a) s rlk e_int diff (m_b - m_a)
        (fun _ => hdiff) (fun h => hq_pos (by omega)) (fun h => hq (by omega))
        (fun h => hrlk (by omega)) (fun h => he (by omega))
    obtain ⟨vp, hp_ph, hp_m, hp_b⟩ :=
      bgvPow_phase_and_noise_le b ℓ B_ksk (B_b + B_a) s rlk e_int diff (m_b - m_a) (t - 1)
        (fun _ => hdiff) (fun h => hq_pos (by omega)) (fun h => hq (by omega))
        (fun h => hrlk (by omega)) (fun h => he (by omega))
    obtain ⟨ha_ph', ha_m', ha_b'⟩ := add_phase_and_noise_le s _ _ vs vp _ _
      hs_ph hp_ph hs_m hp_m hs_b hp_b
    obtain ⟨hf_ph, hf_m, hf_b⟩ := bgvScalarMul_phase_and_noise_le s ((2 : ZMod t)⁻¹).valMinAbs _ _
      _ ha_ph' ha_m' ha_b'
    rw [ZMod.coe_valMinAbs] at hf_m
    refine ⟨_, ?_, ?_, hf_b⟩
    · simpa [bgvLt, diff, materializeCiphertext_eq] using hf_ph
    · simpa only [ltPoly, map_mul, aeval_C, map_add, map_pow, aeval_X, Algebra.smul_def] using hf_m
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    refine ⟨0, ?_, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
    have hz : ((2 : ZMod 1)⁻¹).valMinAbs = 0 := by
      rw [Subsingleton.elim (2 : ZMod 1)⁻¹ 0, ZMod.valMinAbs_zero]
    simp [bgvLt, bgvScalarMul, hz, materializeCiphertext_eq, Ciphertext.phase]

private theorem mulRelin_phase_zero_rlk {d q ℓ : ℕ} (b : ℕ) (ct₁ ct₂ : Ciphertext d q) :
    (mulRelin b ℓ ⟨fun _ => ⟨0, 0⟩⟩ ct₁ ct₂).phase 0 = ct₁.phase 0 * ct₂.phase 0 := by
  simp [mulRelin, relin, keySwitch, keySwitchWith, tensorMul, Ciphertext.phase]

private theorem bgvPow_phase_zero_rlk {d t q : ℕ} (b ℓ B : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) :
    ∀ k : ℕ,
      (k ≠ 0 → ∃ v : Negacyclic ℤ d,
        ct.phase 0 = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B) →
      ∃ v' : Negacyclic ℤ d,
        (bgvPow b ℓ ⟨fun _ => ⟨0, 0⟩⟩ ct k).phase 0 = castPoly v' ∧
        castPoly (q := t) v' = m ^ k ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ bgvPowNoise d t b ℓ 0 B k
  | 0, _ => ⟨1, by simp [bgvPow, Ciphertext.phase], by simp,
      fun i => by simpa [bgvPowNoise] using Negacyclic.abs_one_coeffs_le i⟩
  | 1, hph => by
    obtain ⟨v, hp, hm, hb⟩ := hph (by omega)
    exact ⟨v, by simpa [bgvPow] using hp, by simpa using hm, by simpa [bgvPowNoise] using hb⟩
  | k + 2, hph => by
    obtain ⟨v, hp, hm, hb⟩ := hph (by omega)
    obtain ⟨vh, hp_h, hm_h, hb_h⟩ :=
      bgvPow_phase_zero_rlk b ℓ B ct m ((k + 2) / 2) fun _ => ⟨v, hp, hm, hb⟩
    rw [bgvPow, bgvPowNoise]
    dsimp only
    simp only [materializeCiphertext_eq, mul_zero, add_zero]
    split_ifs with heven
    · exact ⟨vh * vh, by rw [mulRelin_phase_zero_rlk, hp_h, map_mul],
        by rw [map_mul, hm_h, ← pow_add]
           congr 1
           omega,
        fun i => by simpa only [Nat.cast_mul] using Negacyclic.abs_mul_coeffs_le hb_h hb_h i⟩
    · exact ⟨vh * vh * v,
        by rw [mulRelin_phase_zero_rlk, mulRelin_phase_zero_rlk, hp_h, hp, map_mul, map_mul],
        by rw [map_mul, map_mul, hm_h, hm, ← pow_add, ← pow_succ]
           congr 1
           omega,
        fun i => by simpa only [Nat.cast_mul] using
          Negacyclic.abs_mul_coeffs_le (Negacyclic.abs_mul_coeffs_le hb_h hb_h) hb i⟩

private theorem bgvOddSum_phase_zero_rlk {d t q : ℕ} (b ℓ B : ℕ)
    (c : ℕ → ZMod t) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) :
    ∀ k : ℕ,
      ((∃ j, j < k ∧ c j ≠ 0) → ∃ v : Negacyclic ℤ d,
        ct.phase 0 = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B) →
      ∃ v' : Negacyclic ℤ d,
        (bgvOddSum t b ℓ ⟨fun _ => ⟨0, 0⟩⟩ c ct k).phase 0 = castPoly v' ∧
        castPoly (q := t) v' = ∑ j ∈ Finset.range k, c j • m ^ (2 * j + 1) ∧
        ∀ i : Fin d, |v'.coeffs i| ≤ bgvOddSumNoise d t b ℓ 0 B c k
  | 0, _ => ⟨0, by simp [bgvOddSum, Ciphertext.phase], by simp, fun _ => by simp⟩
  | k + 1, hph => by
    obtain ⟨va, ha_p, ha_m, ha_b⟩ := bgvOddSum_phase_zero_rlk b ℓ B c ct m k
      fun ⟨j, hj, hc⟩ => hph ⟨j, by omega, hc⟩
    rw [bgvOddSum, bgvOddSumNoise]
    dsimp only
    by_cases hc : c k = 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨va, ha_p, by simpa only [Finset.sum_range_succ, hc, zero_smul, add_zero] using ha_m,
        ha_b⟩
    · rw [ite_eq_right hc, ite_eq_right hc, materializeCiphertext_eq]
      obtain ⟨vp, hp_p, hp_m, hp_b⟩ :=
        bgvPow_phase_zero_rlk b ℓ B ct m (2 * k + 1) fun _ => hph ⟨k, Nat.lt_succ_self k, hc⟩
      obtain ⟨hs_ph, hs_m, hs_b⟩ := bgvScalarMul_phase_and_noise_le (0 : Negacyclic (ZMod q) d)
        (c k).valMinAbs _ vp _ hp_p hp_m hp_b
      rw [ZMod.coe_valMinAbs] at hs_m
      obtain ⟨hadd_ph, hadd_m, hadd_b⟩ := add_phase_and_noise_le 0 _ _ va _ _ _
        ha_p hs_ph ha_m hs_m ha_b hs_b
      exact ⟨_, hadd_ph, by simpa only [Finset.sum_range_succ] using hadd_m, hadd_b⟩

/-- Zero-secret, zero-RLK phase and noise bound for `bgvEq` requiring no `q ≤ 2 ^ (ℓ * b)`
decomposition hypothesis; input phases are required only when `2 ≤ t`. -/
theorem bgvEq_phase_zero_rlk {d t q B_a B_b : ℕ} (b ℓ : ℕ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (ha : 2 ≤ t → ∃ v : Negacyclic ℤ d, ct_a.phase 0 = castPoly v ∧ castPoly (q := t) v = m_a ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B_a)
    (hb : 2 ≤ t → ∃ v : Negacyclic ℤ d, ct_b.phase 0 = castPoly v ∧ castPoly (q := t) v = m_b ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B_b) :
    ∃ v : Negacyclic ℤ d,
      (bgvEq t b ℓ ⟨fun _ => ⟨0, 0⟩⟩ ct_a ct_b).phase 0 = castPoly v ∧
      castPoly (q := t) v = aeval (m_a - m_b) (eqPoly t) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvEqNoise d t b ℓ 0 B_a B_b := by
  by_cases ht2 : 2 ≤ t
  · obtain ⟨v_a, ha_p, ha_m, ha_b⟩ := ha ht2
    obtain ⟨v_b, hb_p, hb_m, hb_b⟩ := hb ht2
    obtain ⟨hd_p, hd_m, hd_b⟩ := sub_phase_and_noise_le 0 ct_a ct_b v_a v_b m_a m_b
      ha_p hb_p ha_m hb_m ha_b hb_b
    obtain ⟨vp, hp_p, hp_m, hp_b⟩ := bgvPow_phase_zero_rlk b ℓ (B_a + B_b)
      (materializeCiphertext (ct_a - ct_b)) (m_a - m_b) (t - 1) fun _ =>
        ⟨v_a - v_b, by simpa only [materializeCiphertext_eq] using hd_p, hd_m, hd_b⟩
    obtain ⟨ho_p, ho_m, ho_b⟩ := sub_phase_and_noise_le (B₁ := 1) 0 ⟨0, 1⟩ _ 1 vp 1 _
      (by simp [Ciphertext.phase]) hp_p (by simp) hp_m Negacyclic.abs_one_coeffs_le hp_b
    exact ⟨1 - vp, by simpa [bgvEq, materializeCiphertext_eq] using ho_p,
      by simpa [eqPoly, map_sub, map_one, map_pow, aeval_X] using ho_m, ho_b⟩
  · have ht0 : t - 1 = 0 := by omega
    refine ⟨0, ?_, ?_, fun _ => by simp⟩
    · simp [bgvEq, ht0, bgvPow, materializeCiphertext_eq, Ciphertext.phase]
    · simp [eqPoly, ht0]

/-- Zero-secret, zero-RLK phase and noise bound for `bgvSign` for odd `t`, requiring no
`q ≤ 2 ^ (ℓ * b)` decomposition hypothesis; input phase is required only when `3 ≤ t`. -/
theorem bgvSign_phase_zero_rlk {d t q B : ℕ} (ht : Odd t) (b ℓ : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph : 3 ≤ t → ∃ v : Negacyclic ℤ d, ct.phase 0 = castPoly v ∧ castPoly (q := t) v = m ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v : Negacyclic ℤ d,
      (bgvSign t b ℓ ⟨fun _ => ⟨0, 0⟩⟩ ct).phase 0 = castPoly v ∧
      castPoly (q := t) v = aeval m (signPoly t) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvSignNoise d t b ℓ 0 B := by
  rw [aeval_signPoly_eq_sum ht m]
  exact bgvOddSum_phase_zero_rlk b ℓ B (signPolyCoeff t) ct m ((t - 1) / 2)
    fun ⟨_, hkn, _⟩ => hph (by omega)

/-- Zero-secret, zero-RLK phase and noise bound for `bgvLt` for odd `t`, requiring no
`q ≤ 2 ^ (ℓ * b)` decomposition hypothesis; input phases are required only when `3 ≤ t`. -/
theorem bgvLt_phase_zero_rlk {d t q B_a B_b : ℕ} (ht : Odd t) (b ℓ : ℕ)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (ha : 3 ≤ t → ∃ v : Negacyclic ℤ d, ct_a.phase 0 = castPoly v ∧ castPoly (q := t) v = m_a ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B_a)
    (hb : 3 ≤ t → ∃ v : Negacyclic ℤ d, ct_b.phase 0 = castPoly v ∧ castPoly (q := t) v = m_b ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B_b) :
    ∃ v : Negacyclic ℤ d,
      (bgvLt t b ℓ ⟨fun _ => ⟨0, 0⟩⟩ ct_a ct_b).phase 0 = castPoly v ∧
      castPoly (q := t) v = aeval (m_b - m_a) (ltPoly t) ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bgvLtNoise d t b ℓ 0 B_a B_b := by
  by_cases ht3 : 3 ≤ t
  · obtain ⟨v_a, ha_p, ha_m, ha_b⟩ := ha ht3
    obtain ⟨v_b, hb_p, hb_m, hb_b⟩ := hb ht3
    obtain ⟨hd_p, hd_m, hd_b⟩ := sub_phase_and_noise_le 0 ct_b ct_a v_b v_a m_b m_a
      hb_p ha_p hb_m ha_m hb_b ha_b
    let diff := materializeCiphertext (ct_b - ct_a)
    have hd : ∃ vd, diff.phase 0 = castPoly vd ∧ castPoly (q := t) vd = m_b - m_a ∧
        ∀ i : Fin d, |vd.coeffs i| ≤ B_b + B_a :=
      ⟨v_b - v_a, by simpa only [diff, materializeCiphertext_eq] using hd_p, hd_m, hd_b⟩
    obtain ⟨vs, hs_p, hs_m, hs_b⟩ := bgvSign_phase_zero_rlk ht b ℓ diff (m_b - m_a) (fun _ => hd)
    obtain ⟨vp, hp_p, hp_m, hp_b⟩ := bgvPow_phase_zero_rlk b ℓ (B_b + B_a) diff (m_b - m_a) (t - 1)
      fun _ => hd
    obtain ⟨ha_p', ha_m', ha_b'⟩ := add_phase_and_noise_le 0 _ _ vs vp _ _
      hs_p hp_p hs_m hp_m hs_b hp_b
    obtain ⟨hf_p, hf_m, hf_b⟩ := bgvScalarMul_phase_and_noise_le 0 ((2 : ZMod t)⁻¹).valMinAbs _ _
      _ ha_p' ha_m' ha_b'
    rw [ZMod.coe_valMinAbs] at hf_m
    refine ⟨_, by simpa [bgvLt, diff, materializeCiphertext_eq] using hf_p, ?_, hf_b⟩
    simpa only [ltPoly, map_mul, aeval_C, map_add, map_pow, aeval_X, Algebra.smul_def] using hf_m
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    refine ⟨0, ?_, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
    have hz : ((2 : ZMod 1)⁻¹).valMinAbs = 0 := by
      rw [Subsingleton.elim (2 : ZMod 1)⁻¹ 0, ZMod.valMinAbs_zero]
    simp [bgvLt, bgvScalarMul, hz, materializeCiphertext_eq, Ciphertext.phase]

/-! ### 3. Decryption Correctness and SIMD Slotwise Theorems -/

/-- Exact BGV homomorphic equality decryption correctness: input phases and `hdec` are guarded on
`d ≠ 0 → 2 ≤ t →`, and relinearization keys and modulus bounds on `d ≠ 0 → 3 ≤ t →`. -/
theorem bgvEq_decrypt_correct {d t q : ℕ} (b ℓ B_ksk B_a B_b : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (hph_a : d ≠ 0 → 2 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧
      ∀ i : Fin d, |v_a.coeffs i| ≤ B_a)
    (hph_b : d ≠ 0 → 2 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧
      ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : d ≠ 0 → 2 ≤ t → 2 * bgvEqNoise d t b ℓ B_ksk B_a B_b < q) :
    decrypt t s (bgvEq t b ℓ rlk ct_a ct_b) = aeval (m_a - m_b) (eqPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => Fin.elim0 i)
  by_cases ht2 : 2 ≤ t
  · have hd := hdec hd0 ht2
    obtain ⟨v, hph, hmod, hv⟩ := bgvEq_phase_and_noise_le b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact decrypt_of_phase s _ v _ hph hmod fun i => by
      have hi := hv i
      omega
  · have ht0 : t - 1 = 0 := by omega
    have hc : centerLiftPoly (0 : Negacyclic (ZMod q) d) = 0 := by
      ext i
      simp [centerLiftPoly]
    have hd : decrypt t s (bgvEq t b ℓ rlk ct_a ct_b) =
        castPoly (centerLiftPoly (0 : Negacyclic (ZMod q) d)) := by
      simp [bgvEq, bgvPow, ht0, materializeCiphertext_eq, decrypt, Ciphertext.phase]
    rw [hd, hc, map_zero]
    simp [eqPoly, ht0]

/-- Exact BGV homomorphic selection decryption correctness: active key, modulus, and `hdec`
premises are guarded on `d ≠ 0 →`. -/
theorem bgvSelect_decrypt_correct {d t q : ℕ} (b ℓ B_ksk B_c B_x B_y : ℕ)
    (hq : d ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : d ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext d q) (v_c v_x v_y : Negacyclic ℤ d)
    (m_c m_x m_y : Negacyclic (ZMod t) d)
    (hph_c : ct_c.phase s = castPoly v_c) (hph_x : ct_x.phase s = castPoly v_x)
    (hph_y : ct_y.phase s = castPoly v_y)
    (hm_c : castPoly (q := t) v_c = m_c) (hm_x : castPoly (q := t) v_x = m_x)
    (hm_y : castPoly (q := t) v_y = m_y)
    (hv_c : ∀ i : Fin d, |v_c.coeffs i| ≤ B_c) (hv_x : ∀ i : Fin d, |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin d, |v_y.coeffs i| ≤ B_y)
    (hdec : d ≠ 0 → 2 * bgvSelectNoise d t b ℓ B_ksk B_c B_x B_y < q) :
    decrypt t s (bgvSelect b ℓ rlk ct_c ct_x ct_y) = m_y + m_c * (m_x - m_y) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => Fin.elim0 i)
  have hd := hdec hd0
  obtain ⟨v, hph, hmod, hv⟩ := bgvSelect_phase_and_noise_le b ℓ B_ksk B_c B_x B_y (by omega)
    (hq hd0) s rlk e_int (hrlk hd0) (he hd0) ct_c ct_x ct_y v_c v_x v_y m_c m_x m_y
    hph_c hph_x hph_y hm_c hm_x hm_y hv_c hv_x hv_y
  exact decrypt_of_phase s _ v _ hph hmod fun i => by
    have hi := hv i
    omega

/-- Exact BGV homomorphic sign decryption correctness for odd `t`: `hph_in` and `hdec` are guarded
on `d ≠ 0 → 3 ≤ t →`, and relinearization keys and modulus bounds on `d ≠ 0 → 5 ≤ t →`. -/
theorem bgvSign_decrypt_correct {d t q : ℕ} (ht : Odd t) (b ℓ B_ksk B : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : d ≠ 0 → 3 ≤ t → ∃ v : Negacyclic ℤ d,
      ct.phase s = castPoly v ∧ castPoly (q := t) v = m ∧ ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hq : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 5 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 5 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : d ≠ 0 → 3 ≤ t → 2 * bgvSignNoise d t b ℓ B_ksk B < q) :
    decrypt t s (bgvSign t b ℓ rlk ct) = aeval m (signPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => Fin.elim0 i)
  by_cases ht3 : 3 ≤ t
  · have hd := hdec hd0 ht3
    obtain ⟨v, hph, hmod, hv⟩ := bgvSign_phase_and_noise_le ht b ℓ B_ksk B s rlk e_int ct m
      (hph_in hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact decrypt_of_phase s _ v _ hph hmod fun i => by
      have hi := hv i
      omega
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- Exact BGV homomorphic less-than decryption correctness for odd `t`: input phases,
relinearization keys, modulus bounds, and `hdec` are guarded on `d ≠ 0 → 3 ≤ t →`. -/
theorem bgvLt_decrypt_correct {d t q : ℕ} (ht : Odd t) (b ℓ B_ksk B_a B_b : ℕ)
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (ct_a ct_b : Ciphertext d q) (m_a m_b : Negacyclic (ZMod t) d)
    (hph_a : d ≠ 0 → 3 ≤ t → ∃ v_a : Negacyclic ℤ d,
      ct_a.phase s = castPoly v_a ∧ castPoly (q := t) v_a = m_a ∧
      ∀ i : Fin d, |v_a.coeffs i| ≤ B_a)
    (hph_b : d ≠ 0 → 3 ≤ t → ∃ v_b : Negacyclic ℤ d,
      ct_b.phase s = castPoly v_b ∧ castPoly (q := t) v_b = m_b ∧
      ∀ i : Fin d, |v_b.coeffs i| ≤ B_b)
    (hq : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hrlk : d ≠ 0 → 3 ≤ t → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : d ≠ 0 → 3 ≤ t → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (hdec : d ≠ 0 → 3 ≤ t → 2 * bgvLtNoise d t b ℓ B_ksk B_a B_b < q) :
    decrypt t s (bgvLt t b ℓ rlk ct_a ct_b) = aeval (m_b - m_a) (ltPoly t) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => Fin.elim0 i)
  by_cases ht3 : 3 ≤ t
  · have hd := hdec hd0 ht3
    obtain ⟨v, hph, hmod, hv⟩ := bgvLt_phase_and_noise_le ht b ℓ B_ksk B_a B_b s rlk e_int
      ct_a ct_b m_a m_b (hph_a hd0) (hph_b hd0) (fun _ => by omega) (hq hd0) (hrlk hd0) (he hd0)
    exact decrypt_of_phase s _ v _ hph hmod fun i => by
      have hi := hv i
      omega
  · have ht1 : t = 1 := by
      obtain ⟨k, rfl⟩ := ht
      omega
    subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

/-- SIMD slotwise BGV equality: slot `(row, col)` decrypts to `1` if `u_a row col = u_b row col`
and `0` otherwise. -/
theorem batchEquiv_decrypt_bgvEq {m t q b ℓ B_ksk B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : ct_a.phase s = castPoly v_a) (hph_b : ct_b.phase s = castPoly v_b)
    (hm_a : castPoly (q := t) v_a = (batchEquiv hm ζ hprim).symm u_a)
    (hm_b : castPoly (q := t) v_b = (batchEquiv hm ζ hprim).symm u_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * bgvEqNoise (2 ^ m) t b ℓ B_ksk B_a B_b < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t s (bgvEq t b ℓ rlk ct_a ct_b)) row col =
      if u_a row col = u_b row col then 1 else 0 := by
  rw [bgvEq_decrypt_correct b ℓ B_ksk B_a B_b s rlk e_int ct_a ct_b _ _
      (fun _ _ => ⟨v_a, hph_a, hm_a, hv_a⟩) (fun _ _ => ⟨v_b, hph_b, hm_b, hv_b⟩)
      (fun _ _ => hq) (fun _ _ => hrlk) (fun _ _ => he) (fun _ _ => hdec)]
  rw [show batchEquiv hm ζ hprim (aeval _ (eqPoly t)) row col =
      (eqPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    map_sub, Pi.sub_apply, Pi.sub_apply,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, eval_eqPoly_sub]

/-- SIMD slotwise BGV selection: when `u_c row col ∈ {0, 1}`, slot `(row, col)` decrypts to
`if u_c row col = 1 then u_x row col else u_y row col`. -/
theorem batchEquiv_decrypt_bgvSelect {m t q b ℓ B_ksk B_c B_x B_y : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_c ct_x ct_y : Ciphertext (2 ^ m) q) (u_c u_x u_y : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_c v_x v_y : Negacyclic ℤ (2 ^ m))
    (hph_c : ct_c.phase s = castPoly v_c) (hph_x : ct_x.phase s = castPoly v_x)
    (hph_y : ct_y.phase s = castPoly v_y)
    (hm_c : castPoly (q := t) v_c = (batchEquiv hm ζ hprim).symm u_c)
    (hm_x : castPoly (q := t) v_x = (batchEquiv hm ζ hprim).symm u_x)
    (hm_y : castPoly (q := t) v_y = (batchEquiv hm ζ hprim).symm u_y)
    (hv_c : ∀ i : Fin (2 ^ m), |v_c.coeffs i| ≤ B_c)
    (hv_x : ∀ i : Fin (2 ^ m), |v_x.coeffs i| ≤ B_x)
    (hv_y : ∀ i : Fin (2 ^ m), |v_y.coeffs i| ≤ B_y)
    (hdec : 2 * bgvSelectNoise (2 ^ m) t b ℓ B_ksk B_c B_x B_y < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hc : u_c row col = 1 ∨ u_c row col = 0) :
    batchEquiv hm ζ hprim (decrypt t s (bgvSelect b ℓ rlk ct_c ct_x ct_y)) row col =
      if u_c row col = 1 then u_x row col else u_y row col := by
  rw [bgvSelect_decrypt_correct b ℓ B_ksk B_c B_x B_y (fun _ => hq) s rlk e_int
      (fun _ => hrlk) (fun _ => he) ct_c ct_x ct_y v_c v_x v_y _ _ _
      hph_c hph_x hph_y hm_c hm_x hm_y hv_c hv_x hv_y (fun _ => hdec),
    map_add, map_mul, map_sub]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, RingEquiv.apply_symm_apply]
  rcases hc with h1 | h0
  · simp [h1]
  · simp [h0]

/-- SIMD slotwise BGV sign: slot `(row, col)` decrypts to `0` at `0`, `1` on
`1 ≤ val ≤ (t - 1) / 2`, and `-1` on `(t + 1) / 2 ≤ val`. -/
theorem batchEquiv_decrypt_bgvSign {m t q b ℓ B_ksk B : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hm_u : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B)
    (hdec : 2 * bgvSignNoise (2 ^ m) t b ℓ B_ksk B < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (decrypt t s (bgvSign t b ℓ rlk ct)) row col =
      if u row col = 0 then 0 else if (u row col).val ≤ (t - 1) / 2 then 1 else -1 := by
  have ht2 : t ≠ 2 := ne_two_of_isPrimitiveRoot hprim
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bgvSign_decrypt_correct hodd b ℓ B_ksk B s rlk e_int ct _
      (fun _ _ => ⟨v, hph, hm_u, hv⟩) (fun _ _ => hq) (fun _ _ => hrlk) (fun _ _ => he)
      (fun _ _ => hdec)]
  rw [show batchEquiv hm ζ hprim (aeval _ (signPoly t)) row col =
      (signPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    RingEquiv.apply_symm_apply, eval_signPoly_eq_ite ht2]

/-- SIMD slotwise BGV strict less-than: on half-range slots
`(u_a row col).val, (u_b row col).val ≤ (t - 1) / 2`, slot `(row, col)` decrypts to
`if (u_a row col).val < (u_b row col).val then 1 else 0`. -/
theorem batchEquiv_decrypt_bgvLt {m t q b ℓ B_ksk B_a B_b : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct_a ct_b : Ciphertext (2 ^ m) q) (u_a u_b : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v_a v_b : Negacyclic ℤ (2 ^ m))
    (hph_a : ct_a.phase s = castPoly v_a) (hph_b : ct_b.phase s = castPoly v_b)
    (hm_a : castPoly (q := t) v_a = (batchEquiv hm ζ hprim).symm u_a)
    (hm_b : castPoly (q := t) v_b = (batchEquiv hm ζ hprim).symm u_b)
    (hv_a : ∀ i : Fin (2 ^ m), |v_a.coeffs i| ≤ B_a)
    (hv_b : ∀ i : Fin (2 ^ m), |v_b.coeffs i| ≤ B_b)
    (hdec : 2 * bgvLtNoise (2 ^ m) t b ℓ B_ksk B_a B_b < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (ha : (u_a row col).val ≤ (t - 1) / 2) (hb : (u_b row col).val ≤ (t - 1) / 2) :
    batchEquiv hm ζ hprim (decrypt t s (bgvLt t b ℓ rlk ct_a ct_b)) row col =
      if (u_a row col).val < (u_b row col).val then 1 else 0 := by
  have ht2 : t ≠ 2 := ne_two_of_isPrimitiveRoot hprim
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  rw [bgvLt_decrypt_correct hodd b ℓ B_ksk B_a B_b s rlk e_int ct_a ct_b _ _
      (fun _ _ => ⟨v_a, hph_a, hm_a, hv_a⟩) (fun _ _ => ⟨v_b, hph_b, hm_b, hv_b⟩)
      (fun _ _ => hq) (fun _ _ => hrlk) (fun _ _ => he) (fun _ _ => hdec)]
  rw [show batchEquiv hm ζ hprim (aeval _ (ltPoly t)) row col =
      (ltPoly t).eval (batchEquiv hm ζ hprim _ row col) from
    map_aeval_zmod ((Pi.evalRingHom _ col).comp ((Pi.evalRingHom _ row).comp
      (batchEquiv hm ζ hprim).toRingHom)) _ _,
    map_sub, Pi.sub_apply, Pi.sub_apply,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, eval_ltPoly_sub_eq_ite ha hb]

/-! ### 4. Concrete Witnesses -/

private def witQ : ℕ := 2 ^ 27

private def witS : Negacyclic (ZMod witQ) (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
private def witM₀ : Negacyclic (ZMod witQ) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 7]
private def witM₁ : Negacyclic (ZMod witQ) (2 ^ 1) := Negacyclic.ofCoeffs ![11, 13]
private def witM₂ : Negacyclic (ZMod witQ) (2 ^ 1) := Negacyclic.ofCoeffs ![17, 19]
private def witM₃ : Negacyclic (ZMod witQ) (2 ^ 1) := Negacyclic.ofCoeffs ![23, 29]

private def witE₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
private def witE₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
private def witE₂ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
private def witE₃ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]
private def witER : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 0]

private def witRlk : KeySwitchKey (2 ^ 1) witQ 27 :=
  kskEncrypt 1 witS (witS ^ 2) (fun _ => Negacyclic.ofCoeffs ![5, 31])
    (fun _ => (5 : ℤ) • witER)

private def witSlots (r₀ r₁ : ZMod 5) : Fin 2 → Fin (2 ^ 1 / 2) → ZMod 5 :=
  fun r _ => if r.val = 0 then r₀ else r₁

private theorem witEnc_spec (a : Negacyclic (ZMod witQ) (2 ^ 1)) (e : Negacyclic ℤ (2 ^ 1))
    (m : Negacyclic (ZMod 5) (2 ^ 1)) (he : ∀ i : Fin (2 ^ 1), |e.coeffs i| ≤ (1 : ℕ)) :
    ∃ v : Negacyclic ℤ (2 ^ 1),
      (encrypt 5 witS a e m).phase witS = castPoly v ∧
      castPoly (q := 5) v = m ∧ ∀ i : Fin (2 ^ 1), |v.coeffs i| ≤ (7 : ℕ) :=
  ⟨centerLiftPoly m + (5 : ℤ) • e, phase_encrypt 5 witS a e m,
    by rw [map_add, castPoly_centerLiftPoly,
      show castPoly (q := 5) ((5 : ℤ) • e) = 0 from castPoly_smul_self e, add_zero],
    fun i => (abs_encrypt_phase_le (B_e := 1) m he i).trans (by norm_num)⟩

private theorem witPowNoise_four : bgvPowNoise (2 ^ 1) 5 1 27 1 14 4 = 876758 := by
  have h2 : bgvPowNoise (2 ^ 1) 5 1 27 1 14 2 = 662 := by
    rw [bgvPowNoise]
    norm_num [bgvPowNoise]
  rw [bgvPowNoise]
  norm_num [bgvPowNoise, h2]

private theorem witSignNoise_eq : bgvSignNoise (2 ^ 1) 5 1 27 1 (7 + 7) = 18834 := by
  have h3 : bgvPowNoise (2 ^ 1) 5 1 27 1 14 3 = 18806 := by
    rw [bgvPowNoise]
    norm_num [bgvPowNoise]
  have hc0 : signPolyCoeff 5 0 = 2 := by decide
  have hc1 : signPolyCoeff 5 1 = 4 := by decide
  have hv2 : (2 : ZMod 5).valMinAbs = 2 := by decide
  have hv4 : (4 : ZMod 5).valMinAbs = -1 := by decide
  simp only [bgvSignNoise, bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, hc0, hc1, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0),
    ↓reduceIte, hv2, hv4, bgvPowNoise.eq_2, h3]
  norm_num

private theorem witSignNoise_lt : 2 * bgvSignNoise (2 ^ 1) 5 1 27 1 (7 + 7) < witQ := by
  rw [witSignNoise_eq]
  norm_num [witQ]

private theorem witRlk_isKSK : IsKSK 1 witS (witS ^ 2) witRlk fun _ => (5 : ℤ) • witER :=
  isKSK_kskEncrypt 1 witS (witS ^ 2) _ _

private theorem witER_le : ∀ (_ : Fin 27) (i : Fin (2 ^ 1)), |witER.coeffs i| ≤ (1 : ℕ) :=
  fun _ i => by fin_cases i <;> decide

-- W1a: Active-RLK packed SIMD `bgvEq` and `bgvSelect` at `m = 1, d = 2, t = 5, ζ = 2, q = 2 ^ 27,
-- b = 1, ℓ = 27`, verifying `witS ^ 2 ≠ witS` and chained slotwise selection.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let enc (a : Negacyclic (ZMod witQ) (2 ^ 1)) (e : Negacyclic ℤ (2 ^ 1)) (r₀ r₁ : ZMod 5) :=
      encrypt 5 witS a e ((batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots r₀ r₁))
    let ct_a := enc witM₀ witE₀ 1 2
    let ct_b := enc witM₁ witE₁ 2 2
    let ct_eq := bgvEq 5 1 27 witRlk ct_a ct_b
    let ct_sel := bgvSelect 1 27 witRlk ct_eq (enc witM₂ witE₂ 4 0) (enc witM₃ witE₃ 1 3)
    let dec (ct : Ciphertext (2 ^ 1) witQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 witS ct)
    witS ^ 2 ≠ witS ∧
    dec ct_eq 0 ⟨0, by decide⟩ = 0 ∧ dec ct_eq 1 ⟨0, by decide⟩ = 1 ∧
    dec ct_sel 0 ⟨0, by decide⟩ = 1 ∧ dec ct_sel 1 ⟨0, by decide⟩ = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim enc ct_a ct_b ct_eq ct_sel dec
  have hs_ne : witS ^ 2 ≠ witS := fun h =>
    absurd (by simpa only [sq, witS, Negacyclic.coeffs_mul] using congrArg (·.coeffs 0) h)
      (by decide)
  have hq : witQ ≤ 2 ^ (27 * 1) := by decide
  obtain ⟨va, ha_ph, ha_m, ha_b⟩ := witEnc_spec witM₀ witE₀ _ (fun i => by fin_cases i <;> decide)
  obtain ⟨vb, hb_ph, hb_m, hb_b⟩ := witEnc_spec witM₁ witE₁ _ (fun i => by fin_cases i <;> decide)
  obtain ⟨vx, hx_ph, hx_m, hx_b⟩ := witEnc_spec witM₂ witE₂ _ (fun i => by fin_cases i <;> decide)
  obtain ⟨vy, hy_ph, hy_m, hy_b⟩ := witEnc_spec witM₃ witE₃ _ (fun i => by fin_cases i <;> decide)
  have hdec_eq : 2 * bgvEqNoise (2 ^ 1) 5 1 27 1 7 7 < witQ := by
    rw [bgvEqNoise, show (5 - 1 : ℕ) = 4 from rfl, show (7 + 7 : ℕ) = 14 from rfl, witPowNoise_four]
    norm_num [witQ]
  have hdec_sel :
      2 * bgvSelectNoise (2 ^ 1) 5 1 27 1 (bgvEqNoise (2 ^ 1) 5 1 27 1 7 7) 7 7 < witQ := by
    rw [bgvSelectNoise, bgvEqNoise, show (5 - 1 : ℕ) = 4 from rfl,
      show (7 + 7 : ℕ) = 14 from rfl, witPowNoise_four]
    norm_num [witQ]
  have heq := batchEquiv_decrypt_bgvEq (by decide) 2 hprim hq witS witRlk _ witRlk_isKSK witER_le
    ct_a ct_b _ _ va vb ha_ph hb_ph ha_m hb_m ha_b hb_b hdec_eq
  obtain ⟨veq, heq_ph, heq_m, heq_b⟩ := bgvEq_phase_and_noise_le 1 27 1 7 7 witS witRlk _
    ct_a ct_b _ _ (fun _ => ⟨va, ha_ph, ha_m, ha_b⟩) (fun _ => ⟨vb, hb_ph, hb_m, hb_b⟩)
    (fun _ => by decide) (fun _ => hq) (fun _ => witRlk_isKSK) (fun _ => witER_le)
  let u_eq := batchEquiv (m := 1) (by decide) 2 hprim
    (aeval ((batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots 1 2) -
      (batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots 2 2)) (eqPoly 5))
  have hsel := batchEquiv_decrypt_bgvSelect (by decide) 2 hprim hq witS witRlk _ witRlk_isKSK
    witER_le ct_eq (enc witM₂ witE₂ 4 0) (enc witM₃ witE₃ 1 3) u_eq (witSlots 4 0) (witSlots 1 3)
    veq vx vy heq_ph hx_ph hy_ph
    (by simpa [u_eq] using heq_m) hx_m hy_m heq_b hx_b hy_b hdec_sel
  have hu_at (r : Fin 2) : u_eq r ⟨0, by decide⟩ =
      if witSlots 1 2 r ⟨0, by decide⟩ = witSlots 2 2 r ⟨0, by decide⟩ then 1 else 0 := by
    have h := map_aeval_zmod ((Pi.evalRingHom _ (⟨0, by decide⟩ : Fin (2 ^ 1 / 2))).comp
      ((Pi.evalRingHom _ r).comp (batchEquiv (m := 1) (by decide) 2 hprim).toRingHom))
      ((batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots 1 2) -
        (batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots 2 2)) (eqPoly 5)
    simpa only [u_eq, RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.coe_toRingHom,
      map_sub, Pi.sub_apply, RingEquiv.apply_symm_apply, eval_eqPoly_sub] using h
  have hu0 : u_eq 0 ⟨0, by decide⟩ = 0 := by
    rw [hu_at]
    simp only [witSlots]
    decide
  have hu1 : u_eq 1 ⟨0, by decide⟩ = 1 := by
    rw [hu_at]
    simp [witSlots]
  refine ⟨hs_ne, (heq 0 ⟨0, by decide⟩).trans (by
      simp only [witSlots]
      decide),
    (heq 1 ⟨0, by decide⟩).trans (by simp [witSlots]), ?_, ?_⟩
  · have h := hsel 0 ⟨0, by decide⟩ (Or.inr hu0)
    rw [hu0] at h
    exact h.trans (by simp [witSlots])
  · have h := hsel 1 ⟨0, by decide⟩ (Or.inl hu1)
    rw [hu1] at h
    exact h.trans (by simp [witSlots])

-- W1b: Active-RLK packed SIMD `bgvSign` and `bgvLt` at `m = 1, d = 2, t = 5, ζ = 2, q = 2 ^ 27,
-- b = 1, ℓ = 27`, verifying `sign = ±1` and `lt = 1, 0`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let enc (a : Negacyclic (ZMod witQ) (2 ^ 1)) (e : Negacyclic ℤ (2 ^ 1)) (r₀ r₁ : ZMod 5) :=
      encrypt 5 witS a e ((batchEquiv (m := 1) (by decide) 2 hprim).symm (witSlots r₀ r₁))
    let ct_a := enc witM₀ witE₀ 1 2
    let ct_b := enc witM₁ witE₁ 2 2
    let dec (ct : Ciphertext (2 ^ 1) witQ) :=
      batchEquiv (m := 1) (by decide) 2 hprim (decrypt 5 witS ct)
    dec (bgvSign 5 1 27 witRlk (ct_b - ct_a)) 0 ⟨0, by decide⟩ = 1 ∧
    dec (bgvSign 5 1 27 witRlk (ct_a - ct_b)) 0 ⟨0, by decide⟩ = -1 ∧
    dec (bgvLt 5 1 27 witRlk ct_a ct_b) 0 ⟨0, by decide⟩ = 1 ∧
    dec (bgvLt 5 1 27 witRlk ct_a ct_b) 1 ⟨0, by decide⟩ = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hprim enc ct_a ct_b dec
  have hq : witQ ≤ 2 ^ (27 * 1) := by decide
  obtain ⟨va, ha_ph, ha_m, ha_b⟩ := witEnc_spec witM₀ witE₀ _ (fun i => by fin_cases i <;> decide)
  obtain ⟨vb, hb_ph, hb_m, hb_b⟩ := witEnc_spec witM₁ witE₁ _ (fun i => by fin_cases i <;> decide)
  have hdec_lt : 2 * bgvLtNoise (2 ^ 1) 5 1 27 1 7 7 < witQ := by
    have hv3 : ((2 : ZMod 5)⁻¹).valMinAbs = -2 := by
      rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
      decide
    rw [bgvLtNoise]
    dsimp only
    rw [hv3, show (5 - 1 : ℕ) = 4 from rfl, witSignNoise_eq, show (7 + 7 : ℕ) = 14 from rfl,
      witPowNoise_four]
    have : ((-2 : ℤ).natAbs) = 2 := rfl
    rw [this]
    have : witQ = 134217728 := rfl
    omega
  obtain ⟨hba_ph, hba_m, hba_b⟩ := sub_phase_and_noise_le witS ct_b ct_a vb va _ _
    hb_ph ha_ph hb_m ha_m hb_b ha_b
  obtain ⟨hab_ph, hab_m, hab_b⟩ := sub_phase_and_noise_le witS ct_a ct_b va vb _ _
    ha_ph hb_ph ha_m hb_m ha_b hb_b
  have hsgn_ba := batchEquiv_decrypt_bgvSign (by decide) 2 hprim hq witS witRlk _ witRlk_isKSK
    witER_le (ct_b - ct_a) (witSlots 1 0) (vb - va) hba_ph
    (by
      rw [hba_m, ← map_sub]
      congr 1
      funext r _
      fin_cases r <;> rfl) hba_b witSignNoise_lt
  have hsgn_ab := batchEquiv_decrypt_bgvSign (by decide) 2 hprim hq witS witRlk _ witRlk_isKSK
    witER_le (ct_a - ct_b) (witSlots 4 0) (va - vb) hab_ph
    (by
      rw [hab_m, ← map_sub]
      congr 1
      funext r _
      fin_cases r <;> rfl) hab_b witSignNoise_lt
  have hlt := batchEquiv_decrypt_bgvLt (by decide) 2 hprim hq witS witRlk _ witRlk_isKSK witER_le
    ct_a ct_b _ _ va vb ha_ph hb_ph ha_m hb_m ha_b hb_b hdec_lt
  exact ⟨(hsgn_ba 0 ⟨0, by decide⟩).trans (by
      simp only [witSlots]
      decide),
    (hsgn_ab 0 ⟨0, by decide⟩).trans (by
      simp only [witSlots]
      decide),
    (hlt 0 ⟨0, by decide⟩ (by decide) (by decide)).trans (by
      simp only [witSlots]
      decide),
    (hlt 1 ⟨0, by decide⟩ (by decide) (by decide)).trans (by simp [witSlots])⟩

-- W2a: Mult-free boundaries: `bgvSign` at `t = 3, b = ℓ = 0` and `bgvEq` at `t = 2, b = ℓ = 0`.
private example (rlk₃ : KeySwitchKey 2 17 0) (rlk₂ : KeySwitchKey 2 11 0) :
    let s₃ : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![0, 1]
    let s₂ : Negacyclic (ZMod 11) 2 := Negacyclic.ofCoeffs ![0, 1]
    let a₃ : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![2, 3]
    let a₂ : Negacyclic (ZMod 11) 2 := Negacyclic.ofCoeffs ![2, 3]
    decrypt 3 s₃ (bgvSign 3 0 0 rlk₃ (encrypt 3 s₃ a₃ 0 (Negacyclic.ofCoeffs ![1, 2]))) =
      Negacyclic.ofCoeffs ![1, 2] ∧
    decrypt 2 s₂ (bgvEq 2 0 0 rlk₂ (encrypt 2 s₂ a₂ 0 (Negacyclic.ofCoeffs ![0, 1]))
        (encrypt 2 s₂ a₂ 0 (Negacyclic.ofCoeffs ![0, 0]))) =
      Negacyclic.ofCoeffs ![1, 1] := by
  intro s₃ s₂ a₃ a₂
  have hdec₃ : 2 * bgvSignNoise 2 3 0 0 0 1 < 17 := by
    have hc0 : signPolyCoeff 3 0 = 1 := by decide
    have hv : (1 : ZMod 3).valMinAbs = 1 := by decide
    simp only [bgvSignNoise, bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, hc0,
      (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte, hv, Nat.reduceMul, Nat.reduceAdd,
      bgvPowNoise.eq_2]
    norm_num
  have hdec₂ : 2 * bgvEqNoise 2 2 0 0 0 1 1 < 11 := by
    simp only [bgvEqNoise, Nat.reduceSub, bgvPowNoise.eq_2]
    norm_num
  have hs3 : decrypt 3 s₃ (bgvSign 3 0 0 rlk₃ (encrypt 3 s₃ a₃ 0 (Negacyclic.ofCoeffs ![1, 2]))) =
      aeval (Negacyclic.ofCoeffs (![1, 2] : Fin 2 → ZMod 3)) (signPoly 3) :=
    bgvSign_decrypt_correct ⟨1, rfl⟩ 0 0 0 1 s₃ rlk₃ Fin.elim0 _ _
      (fun _ _ => ⟨centerLiftPoly (Negacyclic.ofCoeffs ![1, 2]),
        by simp, castPoly_centerLiftPoly _, fun i => (abs_centerLiftPoly_le _ i).trans (by decide)⟩)
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ _ => hdec₃)
  have he2 : decrypt 2 s₂ (bgvEq 2 0 0 rlk₂ (encrypt 2 s₂ a₂ 0 (Negacyclic.ofCoeffs ![0, 1]))
        (encrypt 2 s₂ a₂ 0 (Negacyclic.ofCoeffs ![0, 0]))) =
      aeval (Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ZMod 2) - Negacyclic.ofCoeffs ![0, 0])
        (eqPoly 2) :=
    bgvEq_decrypt_correct 0 0 0 1 1 s₂ rlk₂ Fin.elim0 _ _ _ _
      (fun _ _ => ⟨centerLiftPoly (Negacyclic.ofCoeffs ![0, 1]),
        by simp, castPoly_centerLiftPoly _, fun i => (abs_centerLiftPoly_le _ i).trans (by decide)⟩)
      (fun _ _ => ⟨centerLiftPoly (Negacyclic.ofCoeffs ![0, 0]),
        by simp, castPoly_centerLiftPoly _, fun i => (abs_centerLiftPoly_le _ i).trans (by decide)⟩)
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ _ => hdec₂)
  refine ⟨hs3.trans ?_, he2.trans ?_⟩
  · have hc0 : signPolyCoeff 3 0 = 1 := by decide
    have hsum := aeval_signPoly_eq_sum (t := 3) ⟨1, rfl⟩
      (Negacyclic.ofCoeffs (![1, 2] : Fin 2 → ZMod 3))
    rw [hsum]
    simp only [Nat.reduceSub, Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, hc0,
      mul_zero, zero_add, pow_one, one_smul]
  · ext i
    simp only [eqPoly, map_sub, map_one, aeval_X, Nat.reduceSub, pow_one]
    fin_cases i <;> decide

-- W2b: Degenerate boundaries at `q = 0`: `bgvPow` at `n = 1, d = 0` and `n = 0, d = 2`, plus
-- `bgv{Eq,Select,Sign,Lt}_decrypt_correct` at `t = 0`, `d = 0`, and `t = 1`.
private example (rlk₀ : KeySwitchKey 0 0 0) (ct₀ : Ciphertext 0 0)
    (rlk_z : KeySwitchKey 2 0 0) (ct_z : Ciphertext 2 0) :
    let s₀ : Negacyclic (ZMod 0) 0 := 0
    let s_z : Negacyclic (ZMod 0) 2 := 0
    (∃ v₁ : Negacyclic ℤ 0,
      (bgvPow 0 0 rlk₀ ct₀ 1).phase s₀ = castPoly v₁ ∧ ∀ i : Fin 0, |v₁.coeffs i| ≤ 0) ∧
    (∃ v₀ : Negacyclic ℤ 2,
      (bgvPow 0 0 rlk_z ct_z 0).phase s_z = castPoly v₀ ∧
      castPoly (q := 3) v₀ = 1 ∧ ∀ i : Fin 2, |v₀.coeffs i| ≤ 1) ∧
    decrypt 0 s_z (bgvEq 0 0 0 rlk_z ct_z ct_z) = 0 ∧
    decrypt 3 s₀ (bgvSelect 0 0 rlk₀ ct₀ ct₀ ct₀) = 0 ∧
    decrypt 1 s_z (bgvSign 1 0 0 rlk_z ct_z) = 0 ∧
    decrypt 1 s_z (bgvLt 1 0 0 rlk_z ct_z ct_z) = 0 := by
  intro s₀ s_z
  obtain ⟨v₁, hp1, -, -⟩ := bgvPow_phase_and_noise_le (d := 0) (t := 3) (q := 0) 0 0 0 0
    s₀ rlk₀ Fin.elim0 ct₀ (0 : Negacyclic (ZMod 3) 0) 1
    (fun _ => ⟨0, Negacyclic.ext (funext fun i => Fin.elim0 i),
      Negacyclic.ext (funext fun i => Fin.elim0 i), fun i => Fin.elim0 i⟩)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  obtain ⟨v₀, hp0, hm0, hb0⟩ := bgvPow_phase_and_noise_le (d := 2) (t := 3) (q := 0) 0 0 0 0
    s_z rlk_z Fin.elim0 ct_z (0 : Negacyclic (ZMod 3) 2) 0
    (fun h => absurd rfl h) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  refine ⟨⟨v₁, hp1, fun i => Fin.elim0 i⟩,
    ⟨v₀, hp0, by simpa using hm0, by simpa [bgvPowNoise] using hb0⟩, ?_, ?_, ?_, ?_⟩
  · simpa [eqPoly] using bgvEq_decrypt_correct (t := 0) 0 0 0 0 0 s_z rlk_z Fin.elim0
      ct_z ct_z 0 0 (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
  · simpa using bgvSelect_decrypt_correct (d := 0) (t := 3) (q := 0) 0 0 0 0 0 0
      (fun h => absurd rfl h) s₀ rlk₀ Fin.elim0 (fun h => absurd rfl h) (fun h => absurd rfl h)
      ct₀ ct₀ ct₀ 0 0 0 0 0 0 (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (Negacyclic.ext (funext fun i => Fin.elim0 i))
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun h => absurd rfl h)
  · have h0 : aeval (0 : Negacyclic (ZMod 1) 2) (signPoly 1) = 0 := by
      ext i
      exact Subsingleton.elim _ _
    rw [← h0]
    exact bgvSign_decrypt_correct ⟨0, rfl⟩ 0 0 0 0 s_z rlk_z Fin.elim0 ct_z 0
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
  · have h0 : aeval (0 : Negacyclic (ZMod 1) 2) (ltPoly 1) = 0 := by
      ext i
      exact Subsingleton.elim _ _
    rw [← h0]
    exact bgvLt_decrypt_correct ⟨0, rfl⟩ 0 0 0 0 0 s_z rlk_z Fin.elim0 ct_z ct_z 0 0
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))

end Cslib.Crypto.RLWE.BGV
